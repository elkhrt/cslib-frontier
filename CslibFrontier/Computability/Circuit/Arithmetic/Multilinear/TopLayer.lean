module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Multilinear.BalancingPlans
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Top-Layer Balanced Expansion and Monomial Sparsity

Proves the monomial support sparsity bound (`card_support_le_two_pow_varWeight`), consecutive-sum
flattening (`addLinComb`), and Lyapunov-potential top-layer expansion (`balanced_top_layer_decomp`)
for balanced unbounded fan-in arithmetic circuits.

## Main definitions

* `CslibFrontier.Circuits.Arithmetic.Multilinear.TopLayerDecomp`: A sum-of-products top-layer
  decomposition of a wire polynomial in a balanced `SPCircuit` into reachable wires of weight at
  most `t`.

## Main results

* `CslibFrontier.Circuits.Arithmetic.Multilinear.card_support_le_two_pow_varWeight`: Monomial
  sparsity bound `f.support.card ≤ 2 ^ varWeight d` whenever `degreeOf i f ≤ d i`.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.balanced_top_layer_decomp`: Lyapunov-potential
  expansion of any wire in a balanced `SPCircuit` into a sum of at most
  `(max 1 R.card) ^ (16 * W / t)` products of reachable wires of weight at most `t`.
-/

public section

namespace CslibFrontier.Circuits.Arithmetic.Multilinear

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

private theorem wire_lastCases_last {n g : ℕ} {motive : Wire n (g + 1) → Sort*}
    (last : motive (.gate (Fin.last g))) (castSucc : ∀ w : Wire n g, motive w.castSucc) :
    Wire.lastCases last castSucc (.gate (Fin.last g)) = last := by
  simp only [Wire.lastCases]
  exact Fin.lastCases_last

private theorem wire_lastCases_castSucc {n g : ℕ} {motive : Wire n (g + 1) → Sort*}
    (last : motive (.gate (Fin.last g))) (castSucc : ∀ w : Wire n g, motive w.castSucc)
    (w : Wire n g) :
    Wire.lastCases last castSucc w.castSucc = castSucc w := by
  cases w with
  | input _ => rfl
  | gate j =>
    simp only [Wire.lastCases, Wire.castSucc]
    exact Fin.lastCases_castSucc j

/-! ### Reachability, degree bounds, and monomial sparsity for `SPCircuit`s -/

/-- For any wire `u` reachable from `w` in a `ΣΠ` program `p`, `spVarVec p u ≤ spVarVec p w`
coordinatewise. -/
theorem spVarVec_le_of_mem_reachableWires {K : Type*} {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) {u w : Wire n g}
    (hu : u ∈ reachableWires p w) : spVarVec p u ≤ spVarVec p w := by
  induction p with
  | empty =>
    rw [reachableWires_empty, Finset.mem_singleton] at hu
    subst hu
    exact le_rfl
  | @gate g q line ih =>
    induction w using Wire.lastCases with
    | last =>
      rw [reachableWires_gate_last] at hu
      rcases Finset.mem_insert.mp hu with rfl | hmem
      · exact le_rfl
      · rcases Finset.mem_biUnion.mp hmem with ⟨a, -, ha⟩
        rcases Finset.mem_image.mp ha with ⟨u₀, hu₀, rfl⟩
        have hih := ih hu₀
        intro i
        rw [spVarVec_gate_castSucc, spVarVec_gate_last]
        rcases line with ⟨op, wires⟩
        cases op with
        | const _ => exact a.elim0
        | add m c =>
          rw [varOpSP_add]
          exact le_trans (hih i) (Finset.le_sup (f := fun b : Fin m ↦ spVarVec q (wires b) i)
            (Finset.mem_univ a))
        | mul m =>
          rw [varOpSP_mul]
          exact le_trans (hih i) (Finset.single_le_sum
            (f := fun b : Fin m ↦ spVarVec q (wires b) i) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ a))
    | castSucc w' =>
      rw [reachableWires_gate_castSucc] at hu
      rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩
      rw [spVarVec_gate_castSucc, spVarVec_gate_castSucc]
      exact ih hu₀

private theorem degreeOf_prod_le {K : Type*} [CommSemiring K] {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) K) (i : Fin n) :
    MvPolynomial.degreeOf i (∏ a ∈ s, f a) ≤ ∑ a ∈ s, MvPolynomial.degreeOf i (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.degreeOf_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.degreeOf_mul_le i _ _) (Nat.add_le_add_left ih _)

private theorem degreeOf_sum_C_mul_le {K : Type*} [CommSemiring K] {n : ℕ} {ι : Type*}
    (s : Finset ι) (c : ι → K) (f : ι → MvPolynomial (Fin n) K) (i : Fin n) :
    MvPolynomial.degreeOf i (∑ a ∈ s, MvPolynomial.C (c a) * f a) ≤
      s.sup fun a ↦ MvPolynomial.degreeOf i (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.degreeOf_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    have hCa : MvPolynomial.degreeOf i (MvPolynomial.C (c a) * f a) ≤
        MvPolynomial.degreeOf i (f a) := by
      have h1 := MvPolynomial.degreeOf_mul_le i (MvPolynomial.C (c a)) (f a)
      rwa [MvPolynomial.degreeOf_C, zero_add] at h1
    exact le_trans (MvPolynomial.degreeOf_add_le i _ _) (max_le_max hCa ih)

/-- The formal degree of `spPoly p w` in variable `i` is bounded by `spVarVec p w i`. -/
theorem degreeOf_spPoly_le {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) (w : Wire n g) (i : Fin n) :
    MvPolynomial.degreeOf i (spPoly p w) ≤ spVarVec p w i := by
  induction p with
  | empty =>
    cases w with
    | input j =>
      rw [spPoly_input, spVarVec_input, MvPolynomial.degreeOf_le_iff]
      intro s hs
      have hsub := MvPolynomial.support_monomial_subset hs
      rw [Finset.mem_singleton] at hsub
      subst hsub
      simp [Finsupp.single_apply]
    | gate k => exact k.elim0
  | @gate g q line ih =>
    induction w using Wire.lastCases with
    | last =>
      rw [spPoly_gate_last, spVarVec_gate_last]
      rcases line with ⟨op, wires⟩
      cases op with
      | const a =>
        rw [sigmaPiInterpretationWith_const, MvPolynomial.degreeOf_C]
        exact Nat.zero_le _
      | add m c =>
        rw [sigmaPiInterpretationWith_add, varOpSP_add]
        refine le_trans (degreeOf_sum_C_mul_le Finset.univ c (fun a ↦ spPoly q (wires a)) i) ?_
        exact Finset.sup_le fun a _ ↦ le_trans (ih (wires a))
          (Finset.le_sup (f := fun b ↦ spVarVec q (wires b) i) (Finset.mem_univ a))
      | mul m =>
        rw [sigmaPiInterpretationWith_mul, varOpSP_mul]
        exact le_trans (degreeOf_prod_le Finset.univ (fun a ↦ spPoly q (wires a)) i)
          (Finset.sum_le_sum fun a _ ↦ ih (wires a))
    | castSucc w' =>
      rw [spPoly_gate_castSucc, spVarVec_gate_castSucc]
      exact ih w'

/-- Elementary inequality `a + 1 ≤ 2 ^ a` for all `a : ℕ`. -/
theorem nat_add_one_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.pow_succ]
    omega

/-- Monomial sparsity bound: any multivariate polynomial `f` whose individual
variable degrees satisfy `degreeOf i f ≤ d i` has at most `2 ^ varWeight d` nonzero monomials. -/
theorem card_support_le_two_pow_varWeight {K : Type*} [CommSemiring K] {n : ℕ}
    {f : MvPolynomial (Fin n) K} {d : Fin n → ℕ}
    (hdeg : ∀ i : Fin n, MvPolynomial.degreeOf i f ≤ d i) :
    f.support.card ≤ 2 ^ varWeight d := by
  let φ : f.support → ∀ i : Fin n, Fin (d i + 1) :=
    fun s i ↦ ⟨s.1 i, Nat.lt_succ_of_le (le_trans ((MvPolynomial.degreeOf_le_iff.mp le_rfl) s.1 s.2)
      (hdeg i))⟩
  have hinj : Function.Injective φ := by
    intro a b hab
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun hab i)
  have hcard : f.support.card ≤ Fintype.card (∀ i : Fin n, Fin (d i + 1)) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective φ hinj
  calc
    f.support.card ≤ Fintype.card (∀ i : Fin n, Fin (d i + 1)) := hcard
    _ = ∏ i : Fin n, (d i + 1) := by simp [Fintype.card_pi]
    _ ≤ ∏ i : Fin n, 2 ^ (d i) :=
      Finset.prod_le_prod fun i _ ↦ nat_add_one_le_two_pow (d i)
    _ = 2 ^ ∑ i : Fin n, d i := Finset.prod_pow_eq_pow_sum _ _ _
    _ = 2 ^ varWeight d := by rw [varWeight_eq_sum]

/-- Expand a monomial exponent vector `e : Fin n →₀ ℕ` into a list of variable indices whose
product is `monomial e 1`. -/
noncomputable def monomialList {n : ℕ} (e : Fin n →₀ ℕ) : List (Fin n) :=
  vecToList Finset.univ (fun i ↦ e i)

/-- The `listVec` of `monomialList e` is `fun i ↦ e i`. -/
theorem listVec_monomialList {n : ℕ} (e : Fin n →₀ ℕ) :
    listVec (monomialList e) = fun i ↦ e i :=
  listVec_vecToList fun i _ ↦ Finset.mem_univ i

/-- The length of `monomialList e` equals `∑ i, e i`. -/
theorem length_monomialList {n : ℕ} (e : Fin n →₀ ℕ) :
    (monomialList e).length = ∑ i : Fin n, e i := by
  rw [← varWeight_listVec, listVec_monomialList, varWeight_eq_sum]

private theorem list_map_X_prod {K : Type*} [CommSemiring K] {n : ℕ} (L : List (Fin n)) :
    (L.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)).prod =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (listVec L)) (1 : K) := by
  induction L with
  | nil =>
    have h0 : Finsupp.equivFunOnFinite.symm (listVec ([] : List (Fin n))) = 0 := by
      ext i; simp [listVec_nil]
    rw [h0]; simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      one_mul]
    refine congrArg (fun e ↦ MvPolynomial.monomial e (1 : K)) ?_
    ext i
    have hcons : a :: L = [a] ++ L := rfl
    rw [hcons, listVec_append, Finsupp.add_apply, Finsupp.single_apply]
    by_cases h : a = i
    · subst h; simp [listVec_singleton]
    · simp [h, listVec_singleton]

/-- Reindex a product over `Fin L.length` as `(L.map f).prod`. -/
theorem prod_univ_get_eq_list_prod {α M : Type*} [CommMonoid M] (L : List α) (f : α → M) :
    (∏ j : Fin L.length, f (L.get j)) = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons]
    have h := Fin.prod_univ_succ (f := fun j : Fin (L.length + 1) ↦ f ((a :: L).get j))
    exact h.trans (congrArg (f a * ·) ih)

/-- Reindex a sum over `Fin L.length` as `(L.map f).sum`. -/
theorem sum_univ_get_eq_list_sum {α M : Type*} [AddCommMonoid M] (L : List α) (f : α → M) :
    (∑ j : Fin L.length, f (L.get j)) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons]
    have h := Fin.sum_univ_succ (f := fun j : Fin (L.length + 1) ↦ f ((a :: L).get j))
    exact h.trans (congrArg (f a + ·) ih)

/-- Product of `X ((monomialList e).get j)` equals `MvPolynomial.monomial e 1`. -/
theorem prod_monomialList_X {K : Type*} [CommSemiring K] {n : ℕ} (e : Fin n →₀ ℕ) :
    (∏ j : Fin (monomialList e).length,
      (MvPolynomial.X ((monomialList e).get j) : MvPolynomial (Fin n) K)) =
      MvPolynomial.monomial e 1 := by
  rw [prod_univ_get_eq_list_prod, list_map_X_prod, listVec_monomialList]
  congr 1
  ext i
  simp

private theorem sum_ind_eq_listVec {n : ℕ} (L : List (Fin n)) (i : Fin n) :
    (L.map fun a ↦ if a = i then 1 else 0).sum = listVec L i := by
  induction L with
  | nil => simp [listVec_nil]
  | cons a L ih =>
    have hcons : a :: L = [a] ++ L := rfl
    rw [List.map_cons, List.sum_cons, ih, hcons, listVec_append, Pi.add_apply, listVec_singleton]

/-- Sum of indicator vectors along `monomialList e` equals `e i`. -/
theorem sum_monomialList_ind {n : ℕ} (e : Fin n →₀ ℕ) (i : Fin n) :
    (∑ j : Fin (monomialList e).length, if (monomialList e).get j = i then 1 else 0) = e i := by
  rw [sum_univ_get_eq_list_sum (f := fun a ↦ if a = i then 1 else 0), sum_ind_eq_listVec,
    listVec_monomialList]

/-! ### Flattening consecutive addition gates (`addLinComb`) -/

/-- Whether a wire `w` is an addition gate in a `ΣΠ` program `p`. -/
def isAddGate {K : Type*} {n g : ℕ} (p : Program (sigmaPiSignature K) n g) : Wire n g → Bool
  | .input _ => false
  | .gate k =>
    match (p.lines k).op with
    | .const _ => false
    | .add _ _ => true
    | .mul _ => false

/-- Linear combination coefficient of a non-addition wire `u` in the flattened expansion of wire
`w` across consecutive addition gates of `p`. -/
noncomputable def addLinComb {K : Type*} [CommSemiring K] {n : ℕ} :
    {g : ℕ} → Program (sigmaPiSignature K) n g → Wire n g → Wire n g → K
  | 0, .empty, w, u =>
    @ite _ (u = w) (Classical.propDecidable _) 1 0
  | g + 1, .gate p line, w, u =>
    Wire.lastCases
      (match line with
       | ⟨.const _, _⟩ =>
         @ite _ (u = .gate (Fin.last g)) (Classical.propDecidable _) 1 0
       | ⟨.mul _, _⟩ =>
         @ite _ (u = .gate (Fin.last g)) (Classical.propDecidable _) 1 0
       | ⟨.add _ c, wires⟩ =>
         Wire.lastCases 0 (fun u' ↦ ∑ a, c a * addLinComb p (wires a) u') u)
      (fun w' ↦ Wire.lastCases 0 (fun u' ↦ addLinComb p w' u') u)
      w

private theorem addLinComb_gate_castSucc {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) (line : Line (sigmaPiSignature K) n g)
    (w' : Wire n g) (u : Wire n (g + 1)) :
    addLinComb (p.gate line) w'.castSucc u =
      Wire.lastCases 0 (fun u' ↦ addLinComb p w' u') u := by
  rcases line with ⟨op, wires⟩
  cases op <;> simp only [addLinComb, wire_lastCases_castSucc]

private theorem isAddGate_gate_castSucc {K : Type*} {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) (line : Line (sigmaPiSignature K) n g)
    (w : Wire n g) : isAddGate (p.gate line) w.castSucc = isAddGate p w := by
  cases w with
  | input i => rfl
  | gate k => simp [isAddGate, Program.lines_gate_castSucc]

private theorem isAddGate_gate_last {K : Type*} {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) (line : Line (sigmaPiSignature K) n g) :
    isAddGate (p.gate line) (.gate (Fin.last g)) =
      match line.op with | .const _ => false | .add _ _ => true | .mul _ => false := by
  simp [isAddGate, Program.lines_gate_last]

/-- Every wire `u` with nonzero `addLinComb p w u` is reachable from `w` and is not an addition
gate. -/
theorem addLinComb_ne_zero_spec {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) {w u : Wire n g}
    (h : addLinComb p w u ≠ 0) :
    u ∈ reachableWires p w ∧ isAddGate p u = false := by
  classical
  induction p with
  | empty =>
    simp only [addLinComb] at h
    split_ifs at h with heq
    · subst heq
      refine ⟨self_mem_reachableWires .empty u, ?_⟩
      cases u with
      | input _ => rfl
      | gate k => exact k.elim0
    · exact absurd rfl h
  | @gate g q line ih =>
    induction w using Wire.lastCases with
    | last =>
      rcases line with ⟨op, wires⟩
      cases op with
      | const a =>
        simp only [addLinComb, wire_lastCases_last] at h
        split_ifs at h with heq
        · subst heq
          exact ⟨self_mem_reachableWires _ _, by rw [isAddGate_gate_last]⟩
        · exact absurd rfl h
      | mul m =>
        simp only [addLinComb, wire_lastCases_last] at h
        split_ifs at h with heq
        · subst heq
          exact ⟨self_mem_reachableWires _ _, by rw [isAddGate_gate_last]⟩
        · exact absurd rfl h
      | add m c =>
        induction u using Wire.lastCases with
        | last =>
          simp only [addLinComb, wire_lastCases_last] at h
          exact absurd rfl h
        | castSucc u' =>
          simp only [addLinComb, wire_lastCases_last, wire_lastCases_castSucc] at h
          have hex : ∃ a : Fin m, c a * addLinComb q (wires a) u' ≠ 0 := by
            by_contra hall
            push Not at hall
            exact h (Finset.sum_eq_zero fun a _ ↦ hall a)
          rcases hex with ⟨a, ha⟩
          have hnz : addLinComb q (wires a) u' ≠ 0 := fun h0 ↦ ha (by rw [h0, mul_zero])
          rcases ih hnz with ⟨hreach, hnotAdd⟩
          refine ⟨?_, by rw [isAddGate_gate_castSucc]; exact hnotAdd⟩
          rw [reachableWires_gate_last]
          apply Finset.mem_insert_of_mem
          exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_image_of_mem _ hreach⟩
    | castSucc w' =>
      induction u using Wire.lastCases with
      | last =>
        simp only [addLinComb_gate_castSucc, wire_lastCases_last] at h
        exact absurd rfl h
      | castSucc u' =>
        simp only [addLinComb_gate_castSucc, wire_lastCases_castSucc] at h
        rcases ih h with ⟨hreach, hnotAdd⟩
        refine ⟨?_, by rw [isAddGate_gate_castSucc]; exact hnotAdd⟩
        rw [reachableWires_gate_castSucc]
        exact Finset.mem_image_of_mem _ hreach

/-- Flattening identity across consecutive addition gates: `spPoly p w` equals the linear
combination over all reachable non-addition wires `u` weighted by `addLinComb p w u`. -/
theorem spPoly_eq_sum_addLinComb {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) (w : Wire n g) :
    spPoly p w =
      ∑ u ∈ (reachableWires p w).filter (fun u ↦ !isAddGate p u),
        MvPolynomial.C (addLinComb p w u) * spPoly p u := by
  classical
  have hsumUniv : ∀ (g' : ℕ) (p' : Program (sigmaPiSignature K) n g') (w' : Wire n g'),
      (∑ u ∈ (reachableWires p' w').filter (fun u ↦ !isAddGate p' u),
        MvPolynomial.C (addLinComb p' w' u) * spPoly p' u) =
      ∑ u : Wire n g', MvPolynomial.C (addLinComb p' w' u) * spPoly p' u := by
    intro g' p' w'
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
    have h0 : addLinComb p' w' u = 0 := by
      by_contra hne
      rcases addLinComb_ne_zero_spec p' hne with ⟨hr, hna⟩
      exact hu (Finset.mem_filter.mpr ⟨hr, by simp [hna]⟩)
    simp [h0]
  rw [hsumUniv]
  induction p with
  | empty =>
    rw [Finset.sum_eq_single w]
    · simp [addLinComb]
    · intro u _ hne
      simp [addLinComb, hne]
    · intro h; exact absurd (Finset.mem_univ w) h
  | @gate g q line ih =>
    have hsplit : ∀ f : Wire n (g + 1) → MvPolynomial (Fin n) K,
        (∑ u : Wire n (g + 1), f u) = f (.gate (Fin.last g)) + ∑ u' : Wire n g, f u'.castSucc := by
      intro f
      let e : Option (Wire n g) ≃ Wire n (g + 1) :=
        { toFun := fun o ↦ o.elim (.gate (Fin.last g)) Wire.castSucc
          invFun := Wire.lastCases none some
          left_inv := fun o ↦ by cases o <;> simp [wire_lastCases_last, wire_lastCases_castSucc]
          right_inv := fun u ↦ by
            induction u using Wire.lastCases with
            | last => simp [wire_lastCases_last]
            | castSucc u' => simp [wire_lastCases_castSucc] }
      rw [← Equiv.sum_comp e]
      simp [Fintype.sum_option, e]
    have hneLast : ∀ u' : Wire n g, u'.castSucc ≠ Wire.gate (Fin.last g) := fun u' ↦ by
      cases u' with
      | input _ => simp [Wire.castSucc]
      | gate j =>
        intro h
        exact Fin.castSucc_ne_last j (Wire.gate.inj h)
    induction w using Wire.lastCases with
    | last =>
      rcases line with ⟨op, wires⟩
      cases op with
      | const a =>
        rw [hsplit]
        have hrest : (∑ u' : Wire n g,
            MvPolynomial.C
              (addLinComb (q.gate ⟨.const a, wires⟩) (.gate (Fin.last g)) u'.castSucc) *
              spPoly (q.gate ⟨.const a, wires⟩) u'.castSucc) = 0 :=
          Finset.sum_eq_zero fun u' _ ↦ by
            simp [addLinComb, wire_lastCases_last, hneLast u']
        rw [hrest, add_zero]
        simp [addLinComb, wire_lastCases_last]
      | mul m =>
        rw [hsplit]
        have hrest : (∑ u' : Wire n g,
            MvPolynomial.C (addLinComb (q.gate ⟨.mul m, wires⟩) (.gate (Fin.last g)) u'.castSucc) *
              spPoly (q.gate ⟨.mul m, wires⟩) u'.castSucc) = 0 :=
          Finset.sum_eq_zero fun u' _ ↦ by
            simp [addLinComb, wire_lastCases_last, hneLast u']
        rw [hrest, add_zero]
        simp [addLinComb, wire_lastCases_last]
      | add m c =>
        rw [hsplit, spPoly_gate_last, sigmaPiInterpretationWith_add]
        simp only [addLinComb, wire_lastCases_last, wire_lastCases_castSucc, map_zero, zero_mul,
          zero_add, spPoly_gate_castSucc, map_sum, map_mul, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.mul_sum, ← ih (wires a)]
    | castSucc w' =>
      rw [hsplit, spPoly_gate_castSucc, ih w']
      simp [addLinComb_gate_castSucc, wire_lastCases_castSucc, wire_lastCases_last,
        spPoly_gate_castSucc]

/-! ### Single-step balanced expansion and Lyapunov-potential top-layer decomposition -/

/-- Expand a single wire `w` of a balanced `SPCircuit` into a linear combination of products of at
most `5` reachable wires using `addLinComb`. -/
private noncomputable def expandOneWire {K : Type*} [CommSemiring K] {n : ℕ}
    (circ : SPCircuit K n) (w : Wire n circ.size) : List (K × List (Wire n circ.size)) :=
  let S := ((reachableWires circ.program w).filter (fun u ↦ !isAddGate circ.program u)).toList
  S.map fun u ↦
    match u with
    | .input i => (addLinComb circ.program w (.input i), [.input i])
    | .gate k =>
      match circ.program.lines k with
      | ⟨.const a, _⟩ => (addLinComb circ.program w (.gate k) * a, [])
      | ⟨.mul _, wires⟩ => (addLinComb circ.program w (.gate k), List.ofFn wires)
      | ⟨.add _ _, _⟩ => (0, [])

private theorem expandOneWire_length_le {K : Type*} [CommSemiring K] {n : ℕ}
    (circ : SPCircuit K n) (w : Wire n circ.size) :
    (expandOneWire circ w).length ≤ (reachableWires circ.program w).card := by
  simp only [expandOneWire, List.length_map, Finset.length_toList]
  exact Finset.card_filter_le _ _

private theorem expandOneWire_poly {K : Type*} [CommSemiring K] {n : ℕ}
    (circ : SPCircuit K n) (w : Wire n circ.size) :
    ((expandOneWire circ w).map
      fun p ↦ MvPolynomial.C p.1 * (p.2.map (spPoly circ.program)).prod).sum =
      spPoly circ.program w := by
  rw [spPoly_eq_sum_addLinComb circ.program w, finset_sum_eq_toList_map_sum]
  simp only [expandOneWire, List.map_map]
  congr 1
  refine List.map_congr_left fun u hu ↦ ?_
  have huf := Finset.mem_filter.mp (Finset.mem_toList.mp hu)
  cases u with
  | input i => simp [Function.comp_apply]
  | gate k =>
    simp only [Function.comp_apply]
    rcases hline : circ.program.lines k with ⟨op, wires⟩
    cases op with
    | const a =>
      have hpoly : spPoly circ.program (.gate k) = MvPolynomial.C a := by
        rw [spPoly_gate, hline]
        dsimp only
        exact sigmaPiInterpretationWith_const (MvPolynomial.C (R := K) (σ := Fin n)) a _
      simp [hpoly, map_mul]
    | add m c =>
      have hadd : isAddGate circ.program (.gate k) = true := by simp [isAddGate, hline]
      simp [hadd] at huf
    | mul m =>
      have hpoly : spPoly circ.program (.gate k) = ∏ a : Fin m, spPoly circ.program (wires a) := by
        rw [spPoly_gate, hline]
        dsimp only
        exact sigmaPiInterpretationWith_mul (MvPolynomial.C (R := K) (σ := Fin n)) m _
      rw [hpoly]
      congr 1
      rw [← prod_univ_get_eq_list_prod]
      have hlen : (List.ofFn wires).length = m := List.length_ofFn
      refine Fintype.prod_equiv (finCongr hlen) _ _ fun a ↦ ?_
      simp [List.get_eq_getElem]
      rfl

private theorem expandOneWire_spec {K : Type*} [CommSemiring K] {n : ℕ}
    (circ : SPCircuit K n) (hbal : IsBalancedSP circ) (w : Wire n circ.size)
    {c : K} {F : List (Wire n circ.size)} (hmem : (c, F) ∈ expandOneWire circ w) :
    F.length ≤ 5 ∧
      (∀ h ∈ F, h ∈ reachableWires circ.program w) ∧
      (∀ i, (F.map fun h ↦ spVarVec circ.program h i).sum ≤ spVarVec circ.program w i) ∧
      ((F.length = 1 ∧ (F.map fun h ↦ varWeight (spVarVec circ.program h)).sum = 1) ∨
        ∀ h ∈ F, 2 * varWeight (spVarVec circ.program h) ≤
          (F.map fun h' ↦ varWeight (spVarVec circ.program h')).sum) := by
  simp only [expandOneWire, List.mem_map, Finset.mem_toList] at hmem
  rcases hmem with ⟨u, hu, heq⟩
  have huf := Finset.mem_filter.mp hu
  have huVar : spVarVec circ.program u ≤ spVarVec circ.program w :=
    spVarVec_le_of_mem_reachableWires circ.program huf.1
  cases u with
  | input i =>
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨_, rfl⟩
    refine ⟨by simp, fun h hh ↦ ?_, fun j ↦ ?_, Or.inl ⟨rfl, ?_⟩⟩
    · rw [List.mem_singleton.mp hh]; exact huf.1
    · simpa using huVar j
    · simp [spVarVec_input, varWeight_single]
  | gate k =>
    dsimp only at heq
    rcases hline : circ.program.lines k with ⟨op, wires⟩
    rw [hline] at heq
    cases op with
    | const a =>
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨_, rfl⟩
      exact ⟨by simp, fun _ h ↦ False.elim (List.not_mem_nil h), fun _ ↦ by simp,
        Or.inr fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    | add m c' =>
      have hadd : isAddGate circ.program (.gate k) = true := by simp [isAddGate, hline]
      simp [hadd] at huf
    | mul m =>
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨_, rfl⟩
      have hbk := (isBalancedSP_iff circ).mp hbal k m (by rw [hline])
      have hsumVec : ∀ i, ((List.ofFn wires).map fun h ↦ spVarVec circ.program h i).sum =
          spVarVec circ.program (.gate k) i := fun i ↦ by
        rw [← sum_univ_get_eq_list_sum]
        have hlen : (List.ofFn wires).length = m := List.length_ofFn
        have hreidx : (∑ j : Fin (List.ofFn wires).length,
            spVarVec circ.program ((List.ofFn wires).get j) i) =
            ∑ a : Fin m, spVarVec circ.program (wires a) i :=
          Fintype.sum_equiv (finCongr hlen) _ _ fun j ↦ by simp [List.get_eq_getElem]; rfl
        rw [hreidx]
        have hgv : spVarVec circ.program (.gate k) i =
            varOpSP K n (.mul m) (fun a ↦ spVarVec circ.program (wires a)) i := by
          simp only [spVarVec_eq_trace, Program.trace_gate]
          revert hline
          generalize circ.program.lines k = line
          rintro rfl
          rfl
        rw [hgv, varOpSP_mul]
      have hsumWt : ((List.ofFn wires).map fun h ↦ varWeight (spVarVec circ.program h)).sum =
          varWeight (spVarVec circ.program (.gate k)) := by
        rw [varWeight_eq_sum]
        have h1 : ∀ a, varWeight (spVarVec circ.program a) =
            ∑ i : Fin n, spVarVec circ.program a i := fun a ↦ varWeight_eq_sum _
        simp_rw [h1]
        rw [← sum_univ_get_eq_list_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sum_univ_get_eq_list_sum (L := List.ofFn wires)
          (f := fun a ↦ spVarVec circ.program a i), hsumVec i]
      have hline_wires : ∀ a : Fin m,
          ∃ b : Fin ((sigmaPiSignature K).Arity (circ.program.lines k).op),
            (circ.program.lines k).wires b = wires a := fun a ↦ by
        refine ⟨cast (by rw [hline]) a, ?_⟩
        revert hline
        generalize circ.program.lines k = line
        rintro rfl
        rfl
      refine ⟨by simpa [List.length_ofFn] using hbk.1, fun h hh ↦ ?_, fun i ↦ ?_,
        Or.inr fun h hh ↦ ?_⟩
      · rcases List.mem_ofFn.mp hh with ⟨a, rfl⟩
        rcases hline_wires a with ⟨b, hb⟩
        rw [← hb]
        exact child_mem_reachableWires circ.program huf.1 b
      · rw [hsumVec i]; exact huVar i
      · rcases List.mem_ofFn.mp hh with ⟨a, rfl⟩
        rcases hline_wires a with ⟨b, hb⟩
        rw [hsumWt, ← hb]
        exact hbk.2 b

/-- Sum of `varWeight (spVarVec p w)` over a list `L` of wires. -/
private def listWeight {K : Type*} {n g : ℕ} (p : Program (sigmaPiSignature K) n g)
    (L : List (Wire n g)) : ℕ :=
  (L.map fun w ↦ varWeight (spVarVec p w)).sum

/-- Count of wires `w ∈ L` with `16 * |Var(w)| ≥ t`. -/
private def listBigCount {K : Type*} {n g : ℕ} (p : Program (sigmaPiSignature K) n g)
    (t : ℕ) (L : List (Wire n g)) : ℕ :=
  (L.filter fun w ↦ decide (t ≤ 16 * varWeight (spVarVec p w))).length

/-- Nonnegative Lyapunov potential `Ψ(L) = 16 * W(L) - t * N_big(L)` governing balanced
top-layer expansion. -/
private def lyapunov {K : Type*} {n g : ℕ} (p : Program (sigmaPiSignature K) n g)
    (t : ℕ) (L : List (Wire n g)) : ℕ :=
  16 * listWeight p L - t * listBigCount p t L

private theorem mul_listBigCount_le {K : Type*} {n g : ℕ} (p : Program (sigmaPiSignature K) n g)
    (t : ℕ) (L : List (Wire n g)) :
    t * listBigCount p t L ≤ 16 * listWeight p L := by
  induction L with
  | nil => simp [listBigCount, listWeight]
  | cons w ws ih =>
    simp only [listBigCount, listWeight, List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
    by_cases h : t ≤ 16 * varWeight (spVarVec p w)
    · simp only [decide_eq_true h, ↓reduceIte, List.length_cons, Nat.mul_succ, Nat.mul_add]
      omega
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, Nat.mul_add]
      omega

private theorem list_sum_le_length_mul_of_le (ws : List ℕ) (M : ℕ) (h : ∀ x ∈ ws, x ≤ M) :
    ws.sum ≤ ws.length * M := by
  induction ws with
  | nil => simp
  | cons a ws ih =>
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := h a (by simp)
    have hws := ih fun x hx ↦ h x (by simp [hx])
    omega

private theorem two_big_of_balanced_list (ws : List ℕ) (t : ℕ)
    (ht : 1 ≤ t) (hlen : ws.length ≤ 5) (hsum : 3 * (t + 1) ≤ 4 * ws.sum)
    (hbal : ∀ x ∈ ws, 2 * x ≤ ws.sum) :
    2 ≤ (ws.filter fun x ↦ decide (t ≤ 16 * x)).length := by
  by_contra hlt
  have hle1 : (ws.filter fun x ↦ decide (t ≤ 16 * x)).length ≤ 1 := by omega
  rcases hfil : ws.filter (fun x ↦ decide (t ≤ 16 * x)) with _ | ⟨x₀, rest⟩
  · have hall : ∀ x ∈ ws, 16 * x ≤ t := fun x hx ↦ by
      by_contra hgt
      have hmem : x ∈ ws.filter (fun x ↦ decide (t ≤ 16 * x)) :=
        List.mem_filter.mpr ⟨hx, decide_eq_true (by omega)⟩
      rw [hfil] at hmem; cases hmem
    have h16 := list_sum_le_length_mul_of_le (ws.map (16 * ·)) t fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hall x hx
    have hmap : (ws.map (16 * ·)).sum = 16 * ws.sum := by
      clear hall h16 hfil hle1 hlt hbal hsum hlen
      induction ws with
      | nil => simp
      | cons a l ih => simp [List.map_cons, List.sum_cons, ih, Nat.mul_add]
    rw [hmap, List.length_map] at h16
    have hmul : ws.length * t ≤ 5 * t := Nat.mul_le_mul_right t hlen
    omega
  · have hrest : rest = [] := by
      rw [hfil, List.length_cons] at hle1
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hrest
    have hx₀f : x₀ ∈ ws.filter (fun x ↦ decide (t ≤ 16 * x)) := by
      rw [hfil]; exact List.mem_singleton_self x₀
    have hx₀mem : x₀ ∈ ws := (List.mem_filter.mp hx₀f).1
    have hx₀big : decide (t ≤ 16 * x₀) = true := (List.mem_filter.mp hx₀f).2
    rcases List.append_of_mem hx₀mem with ⟨L₁, L₂, rfl⟩
    have hfilSplit : (L₁ ++ x₀ :: L₂).filter (fun x ↦ decide (t ≤ 16 * x)) =
        L₁.filter (fun x ↦ decide (t ≤ 16 * x)) ++
          x₀ :: L₂.filter (fun x ↦ decide (t ≤ 16 * x)) := by
      simp [List.filter_append, hx₀big]
    rw [hfilSplit] at hfil
    have hlen12 : (L₁.filter fun x ↦ decide (t ≤ 16 * x)).length +
        (L₂.filter fun x ↦ decide (t ≤ 16 * x)).length = 0 := by
      have hlenEq := congrArg List.length hfil
      simp only [List.length_append, List.length_cons, List.length_nil] at hlenEq
      omega
    have hallOther : ∀ y ∈ L₁ ++ L₂, 16 * y ≤ t := fun y hy ↦ by
      by_contra hgt
      have hdec : decide (t ≤ 16 * y) = true := decide_eq_true (by omega)
      rcases List.mem_append.mp hy with hy1 | hy2
      · have : 0 < (L₁.filter fun x ↦ decide (t ≤ 16 * x)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hy1, hdec⟩)
        omega
      · have : 0 < (L₂.filter fun x ↦ decide (t ≤ 16 * x)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hy2, hdec⟩)
        omega
    have h16other := list_sum_le_length_mul_of_le ((L₁ ++ L₂).map (16 * ·)) t fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hallOther x hx
    have hmap : ((L₁ ++ L₂).map (16 * ·)).sum = 16 * (L₁ ++ L₂).sum := by
      clear hallOther h16other hlen12 hfil hfilSplit hx₀f hx₀mem hx₀big hle1 hlt hbal hsum hlen
      induction (L₁ ++ L₂) with
      | nil => simp
      | cons a l ih => simp [List.map_cons, List.sum_cons, ih, Nat.mul_add]
    rw [hmap, List.length_map] at h16other
    have hlenOther : (L₁ ++ L₂).length ≤ 4 := by
      simp only [List.length_append, List.length_cons] at hlen ⊢
      omega
    have hmul4 : (L₁ ++ L₂).length * t ≤ 4 * t := Nat.mul_le_mul_right t hlenOther
    have hbal0 : 2 * x₀ ≤ (L₁ ++ x₀ :: L₂).sum := hbal x₀ (by simp)
    have hsumSplit : (L₁ ++ x₀ :: L₂).sum = x₀ + (L₁ ++ L₂).sum := by
      simp [List.sum_append, List.sum_cons]; omega
    omega

/-- One step of replacing a wire `w` with `|Var(w)| > t` by a valid balanced expansion `F`
decreases `lyapunov p t L` by at least `t`. -/
private theorem lyapunov_step_le {K : Type*} {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) {t : ℕ} (ht : 1 ≤ t)
    (L₁ L₂ F : List (Wire n g)) (w : Wire n g)
    (hwgt : t < varWeight (spVarVec p w))
    (hFlen : F.length ≤ 5) (hFwt : listWeight p F ≤ varWeight (spVarVec p w))
    (hFbal : (F.length = 1 ∧ listWeight p F = 1) ∨
      ∀ h ∈ F, 2 * varWeight (spVarVec p h) ≤ listWeight p F) :
    lyapunov p t (L₁ ++ F ++ L₂) + t ≤ lyapunov p t (L₁ ++ w :: L₂) := by
  have h1 := mul_listBigCount_le p t (L₁ ++ F ++ L₂)
  have h2 := mul_listBigCount_le p t (L₁ ++ w :: L₂)
  have hW1 : listWeight p (L₁ ++ F ++ L₂) = listWeight p L₁ + listWeight p F + listWeight p L₂ := by
    simp only [listWeight, List.map_append, List.sum_append]
  have hW2 : listWeight p (L₁ ++ w :: L₂) =
      listWeight p L₁ + varWeight (spVarVec p w) + listWeight p L₂ := by
    simp only [listWeight, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      add_assoc]
  have hwBig : decide (t ≤ 16 * varWeight (spVarVec p w)) = true := decide_eq_true (by omega)
  have hN1 : listBigCount p t (L₁ ++ F ++ L₂) =
      listBigCount p t L₁ + listBigCount p t F + listBigCount p t L₂ := by
    simp only [listBigCount, List.filter_append, List.length_append]
  have hN2 : listBigCount p t (L₁ ++ w :: L₂) =
      listBigCount p t L₁ + 1 + listBigCount p t L₂ := by
    simp only [listBigCount, List.filter_append, List.filter_cons, hwBig, ↓reduceIte,
      List.length_append, List.length_cons]
    omega
  have hcore : 16 * listWeight p F + 2 * t ≤
      16 * varWeight (spVarVec p w) + t * listBigCount p t F := by
    rcases hFbal with ⟨h1len, h1wt⟩ | hbalF
    · by_cases ht16 : t ≤ 16
      · rcases F with _ | ⟨x, rest⟩
        · simp at h1len
        · have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by
            simp only [List.length_cons] at h1len; omega)
          subst hrest
          have hx1 : varWeight (spVarVec p x) = 1 := by simpa [listWeight] using h1wt
          have hNF : listBigCount p t [x] = 1 := by
            simp [listBigCount, hx1, decide_eq_true ht16]
          rw [h1wt, hNF]
          omega
      · rw [h1wt]
        omega
    · by_cases h34 : 4 * listWeight p F < 3 * varWeight (spVarVec p w)
      · omega
      · have h2big : 2 ≤ listBigCount p t F := by
          let ws := F.map fun h ↦ varWeight (spVarVec p h)
          have hfilEq : (ws.filter fun x ↦ decide (t ≤ 16 * x)).length = listBigCount p t F := by
            simp [ws, listBigCount, List.filter_map, Function.comp_def]
          rw [← hfilEq]
          exact two_big_of_balanced_list ws t ht (by simp [ws, hFlen])
            (by dsimp only [ws]; dsimp only [listWeight] at h34; omega)
            (fun x hx ↦ by
              rcases List.mem_map.mp hx with ⟨h, hh, rfl⟩
              exact hbalF h hh)
        have hmul2 : 2 * t ≤ t * listBigCount p t F := by
          calc 2 * t = t * 2 := Nat.mul_comm _ _
            _ ≤ t * listBigCount p t F := Nat.mul_le_mul_left t h2big
        omega
  dsimp only [lyapunov] at h1 h2 ⊢
  rw [hW1, hN1] at h1
  rw [hW2, hN2] at h2
  rw [hW1, hW2, hN1, hN2]
  have hmul1 : t * (listBigCount p t L₁ + listBigCount p t F + listBigCount p t L₂) =
      t * listBigCount p t L₁ + t * listBigCount p t F + t * listBigCount p t L₂ := by ring
  have hmul2 : t * (listBigCount p t L₁ + 1 + listBigCount p t L₂) =
      t * listBigCount p t L₁ + t + t * listBigCount p t L₂ := by ring
  rw [hmul1] at h1 ⊢
  rw [hmul2] at h2 ⊢
  set A1 := 16 * (listWeight p L₁ + listWeight p F + listWeight p L₂)
  set B1 := t * listBigCount p t L₁ + t * listBigCount p t F + t * listBigCount p t L₂
  set A2 := 16 * (listWeight p L₁ + varWeight (spVarVec p w) + listWeight p L₂)
  set B2 := t * listBigCount p t L₁ + t + t * listBigCount p t L₂
  have hsub1 : A1 - B1 + B1 = A1 := Nat.sub_add_cancel h1
  have hsub2 : A2 - B2 + B2 = A2 := Nat.sub_add_cancel h2
  have hdiff : A1 + B2 + t ≤ A2 + B1 := by
    dsimp only [A1, B1, A2, B2]
    omega
  omega

/-- Split a list at the first element failing a decidable predicate `P`. -/
private def splitFirst {α : Type*} (P : α → Bool) : List α → Option (List α × α × List α)
  | [] => none
  | a :: rest =>
    if P a then
      match splitFirst P rest with
      | none => none
      | some (L₁, b, L₂) => some (a :: L₁, b, L₂)
    else
      some ([], a, rest)

private theorem splitFirst_eq_none {α : Type*} (P : α → Bool) (L : List α)
    (h : splitFirst P L = none) : ∀ a ∈ L, P a = true := by
  induction L with
  | nil => intro _ hm; cases hm
  | cons a rest ih =>
    simp only [splitFirst] at h
    cases hPa : P a
    · simp [hPa] at h
    · simp only [hPa, ↓reduceIte] at h
      cases hsp : splitFirst P rest with
      | none =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hPa
        · exact ih hsp x hx'
      | some r => simp [hsp] at h

private theorem splitFirst_eq_some {α : Type*} (P : α → Bool) (L L₁ L₂ : List α) (b : α)
    (h : splitFirst P L = some (L₁, b, L₂)) : L = L₁ ++ b :: L₂ ∧ P b = false := by
  induction L generalizing L₁ with
  | nil => simp [splitFirst] at h
  | cons a rest ih =>
    simp only [splitFirst] at h
    cases hPa : P a
    · simp only [hPa, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, hPa⟩
    · simp only [hPa, ↓reduceIte] at h
      cases hsp : splitFirst P rest with
      | none => simp [hsp] at h
      | some r =>
        rcases r with ⟨r1, rb, r2⟩
        simp only [hsp, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        rcases ih r1 hsp with ⟨heq, hPb⟩
        exact ⟨by simp [heq], hPb⟩

private theorem list_sum_flatMap {α M : Type*} [AddCommMonoid M]
    (l : List α) (f : α → List M) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Recursive top-layer expansion controlled by `fuel ≥ lyapunov p t L / t`. -/
private noncomputable def expandListAux {K : Type*} [CommSemiring K] {n : ℕ}
    (circ : SPCircuit K n) (hbal : IsBalancedSP circ) (R : Finset (Wire n circ.size))
    (hRclosed : ∀ w ∈ R, reachableWires circ.program w ⊆ R)
    (t : ℕ) (ht : 1 ≤ t) :
    (fuel : ℕ) → (L : List (Wire n circ.size)) →
    (∀ w ∈ L, w ∈ R) → lyapunov circ.program t L / t ≤ fuel →
    { terms : List (K × List (Wire n circ.size)) //
      (terms.map fun p ↦ MvPolynomial.C p.1 * (p.2.map (spPoly circ.program)).prod).sum =
        (L.map (spPoly circ.program)).prod ∧
      terms.length ≤ (max 1 R.card) ^ fuel ∧
      ∀ p ∈ terms,
        p.2.length ≤ L.length + 4 * fuel ∧
        (∀ w ∈ p.2, w ∈ R) ∧
        (∀ w ∈ p.2, varWeight (spVarVec circ.program w) ≤ t) ∧
        (∀ i, (p.2.map fun w ↦ spVarVec circ.program w i).sum ≤
          (L.map fun w ↦ spVarVec circ.program w i).sum) }
  | 0, L, hLR, hfuel => by
    have hall : ∀ w ∈ L, varWeight (spVarVec circ.program w) ≤ t := by
      intro w hw
      by_contra hgt
      have hlt : t < varWeight (spVarVec circ.program w) := Nat.lt_of_not_le hgt
      rcases List.append_of_mem hw with ⟨L₁, L₂, rfl⟩
      have hstep := lyapunov_step_le circ.program ht L₁ L₂ [] w hlt (by simp) (by simp [listWeight])
        (Or.inr fun _ h ↦ False.elim (List.not_mem_nil h))
      have hdiv : 1 ≤ lyapunov circ.program t (L₁ ++ w :: L₂) / t :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
    exact ⟨[(1, L)], by simp, by simp, fun p hp ↦ by
      rw [List.mem_singleton.mp hp]
      exact ⟨by simp, hLR, hall, fun _ ↦ le_rfl⟩⟩
  | fuel + 1, L, hLR, hfuel => by
    classical
    rcases hspF : splitFirst (fun w ↦ decide (varWeight (spVarVec circ.program w) ≤ t)) L with
      _ | ⟨L₁, w, L₂⟩
    · have hall := splitFirst_eq_none _ L hspF
      exact ⟨[(1, L)], by simp,
        by
          simp only [List.length_singleton]
          exact Nat.one_le_pow _ _ (le_max_left 1 _),
        fun p hp ↦ by
          rw [List.mem_singleton.mp hp]
          exact ⟨by dsimp only; omega, hLR, fun w hw ↦ of_decide_eq_true (hall w hw),
            fun _ ↦ le_rfl⟩⟩
    · rcases splitFirst_eq_some _ L L₁ L₂ w hspF with ⟨hLeq, hwBig⟩
      have hwgt : t < varWeight (spVarVec circ.program w) := by
        have := of_decide_eq_false hwBig; omega
      have hwR : w ∈ R := hLR w (by rw [hLeq]; simp)
      let exp := expandOneWire circ w
      let B := max 1 R.card
      have hexpLen : exp.length ≤ B := by
        have h1 := expandOneWire_length_le circ w
        have h2 := Finset.card_le_card (hRclosed w hwR)
        exact le_trans (le_trans h1 h2) (le_max_right 1 _)
      have hqSub : ∀ q ∈ exp,
          (∀ u ∈ L₁ ++ q.2 ++ L₂, u ∈ R) ∧
          lyapunov circ.program t (L₁ ++ q.2 ++ L₂) / t ≤ fuel := by
        intro q hq
        have hsp := expandOneWire_spec circ hbal w hq
        have hFwt : listWeight circ.program q.2 ≤ varWeight (spVarVec circ.program w) := by
          rw [varWeight_eq_sum]
          have h1 : ∀ a, varWeight (spVarVec circ.program a) =
              ∑ i : Fin n, spVarVec circ.program a i := fun a ↦ varWeight_eq_sum _
          simp only [listWeight, h1]
          rw [← sum_univ_get_eq_list_sum, Finset.sum_comm]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [sum_univ_get_eq_list_sum (L := q.2) (f := fun a ↦ spVarVec circ.program a i)]
          exact hsp.2.2.1 i
        refine ⟨fun u hu ↦ ?_, ?_⟩
        · simp only [List.mem_append] at hu
          rcases hu with (h1 | h2) | h3
          · exact hLR u (by rw [hLeq]; simp [h1])
          · exact hRclosed w hwR (hsp.2.1 u h2)
          · exact hLR u (by rw [hLeq]; simp [h3])
        · have hstep := lyapunov_step_le circ.program ht L₁ L₂ q.2 w hwgt hsp.1 hFwt hsp.2.2.2
          rw [← hLeq] at hstep
          have hdiv : lyapunov circ.program t (L₁ ++ q.2 ++ L₂) / t + 1 ≤
              lyapunov circ.program t L / t := by
            rw [← Nat.add_div_right _ (by omega : 0 < t)]
            exact Nat.div_le_div_right hstep
          omega
      let branch : K × List (Wire n circ.size) → List (K × List (Wire n circ.size)) := fun q ↦
        if hq : q ∈ exp then
          let sub := expandListAux circ hbal R hRclosed t ht fuel (L₁ ++ q.2 ++ L₂)
            (hqSub q hq).1 (hqSub q hq).2
          sub.1.map fun r ↦ (q.1 * r.1, r.2)
        else []
      let terms := exp.flatMap branch
      have hscale : ∀ (a : K) (ls : List (K × List (Wire n circ.size))),
          (ls.map fun r ↦ MvPolynomial.C (a * r.1) * (r.2.map (spPoly circ.program)).prod).sum =
            MvPolynomial.C a *
              (ls.map fun r ↦ MvPolynomial.C r.1 * (r.2.map (spPoly circ.program)).prod).sum := by
        intro a ls
        induction ls with
        | nil => simp
        | cons r rs ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, map_mul, mul_assoc,
            mul_add]
      have hbranchPoly : ∀ q ∈ exp,
          ((branch q).map fun p ↦
            MvPolynomial.C p.1 * (p.2.map (spPoly circ.program)).prod).sum =
            (L₁.map (spPoly circ.program)).prod *
              (MvPolynomial.C q.1 * (q.2.map (spPoly circ.program)).prod) *
              (L₂.map (spPoly circ.program)).prod := by
        intro q hq
        simp only [branch, hq, ↓reduceDIte, List.map_map]
        let sub := expandListAux circ hbal R hRclosed t ht fuel (L₁ ++ q.2 ++ L₂)
          (hqSub q hq).1 (hqSub q hq).2
        change (sub.1.map fun r ↦
            MvPolynomial.C (q.1 * r.1) * (r.2.map (spPoly circ.program)).prod).sum = _
        rw [hscale, sub.2.1, List.map_append, List.map_append, List.prod_append, List.prod_append]
        ring
      have hbranchLen : ∀ q ∈ exp, (branch q).length ≤ B ^ fuel := by
        intro q hq
        simp only [branch, hq, ↓reduceDIte, List.length_map]
        exact (expandListAux circ hbal R hRclosed t ht fuel (L₁ ++ q.2 ++ L₂)
          (hqSub q hq).1 (hqSub q hq).2).2.2.1
      have hlistMul : ∀ (A D : MvPolynomial (Fin n) K) (xs : List (MvPolynomial (Fin n) K)),
          (xs.map fun x ↦ A * x * D).sum = A * xs.sum * D := by
        intro A D xs
        induction xs with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      refine ⟨terms, ?_, ?_, ?_⟩
      · have hLprod : (L.map (spPoly circ.program)).prod =
            (L₁.map (spPoly circ.program)).prod * spPoly circ.program w *
              (L₂.map (spPoly circ.program)).prod := by
          rw [hLeq, List.map_append, List.prod_append, List.map_cons, List.prod_cons, mul_assoc]
        rw [hLprod, ← expandOneWire_poly circ w]
        simp only [terms, List.map_flatMap]
        rw [list_sum_flatMap]
        have hcongr : (exp.map fun q ↦
            ((branch q).map fun p ↦
              MvPolynomial.C p.1 * (p.2.map (spPoly circ.program)).prod).sum) =
            exp.map fun q ↦ (L₁.map (spPoly circ.program)).prod *
              (MvPolynomial.C q.1 * (q.2.map (spPoly circ.program)).prod) *
              (L₂.map (spPoly circ.program)).prod :=
          List.map_congr_left hbranchPoly
        rw [hcongr]
        have hfact := hlistMul (L₁.map (spPoly circ.program)).prod
          (L₂.map (spPoly circ.program)).prod
          (exp.map fun q ↦ MvPolynomial.C q.1 * (q.2.map (spPoly circ.program)).prod)
        rw [List.map_map] at hfact
        exact hfact
      · simp only [terms, List.length_flatMap]
        have hle1 := list_sum_le_length_mul_of_le (exp.map fun q ↦ (branch q).length) (B ^ fuel)
          fun y hy ↦ by
            rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
            exact hbranchLen q hq
        rw [List.length_map] at hle1
        calc
          (exp.map fun q ↦ (branch q).length).sum ≤ exp.length * B ^ fuel := hle1
          _ ≤ B * B ^ fuel := Nat.mul_le_mul_right _ hexpLen
          _ = B ^ (fuel + 1) := by rw [Nat.pow_succ']
      · intro p hp
        rcases List.mem_flatMap.mp hp with ⟨q, hq, hmem⟩
        simp only [branch, hq, ↓reduceDIte, List.mem_map] at hmem
        rcases hmem with ⟨r, hr, rfl⟩
        have hsp := expandOneWire_spec circ hbal w hq
        have hrSpec := (expandListAux circ hbal R hRclosed t ht fuel (L₁ ++ q.2 ++ L₂)
          (hqSub q hq).1 (hqSub q hq).2).2.2.2 r hr
        refine ⟨?_, hrSpec.2.1, hrSpec.2.2.1, fun i ↦ ?_⟩
        · have h1 := hrSpec.1
          have h2 := hsp.1
          have hLlen : L.length = L₁.length + 1 + L₂.length := by
            rw [hLeq, List.length_append, List.length_cons]; omega
          simp only [List.length_append] at h1
          dsimp only
          omega
        · have h1 := hrSpec.2.2.2 i
          have h2 := hsp.2.2.1 i
          rw [hLeq]
          simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at h1 ⊢
          omega

/-- Sum-of-products top-layer decomposition of a wire `g₀` in a balanced `SPCircuit` into
reachable wires of weight at most `t`. -/
structure TopLayerDecomp {K : Type*} [CommSemiring K] {n : ℕ}
    (circ : SPCircuit K n) (g₀ : Wire n circ.size) (t : ℕ) where
  /-- List of `(coefficient, factor list)` summands. -/
  terms : List (K × List (Wire n circ.size))
  /-- Exact polynomial identity. -/
  poly_eq : (terms.map fun p ↦
    MvPolynomial.C p.1 * (p.2.map (spPoly circ.program)).prod).sum = spPoly circ.program g₀
  /-- Top fan-in upper bound. -/
  length_le : terms.length ≤
    (max 1 (reachableWires circ.program g₀).card) ^
      (16 * varWeight (spVarVec circ.program g₀) / t)
  /-- Product fan-in upper bound on every summand. -/
  prod_len_le : ∀ p ∈ terms,
    p.2.length ≤ 1 + 4 * (16 * varWeight (spVarVec circ.program g₀) / t)
  /-- Every bottom factor is reachable from `g₀`. -/
  mem_reachable : ∀ p ∈ terms, ∀ w ∈ p.2, w ∈ reachableWires circ.program g₀
  /-- Every bottom factor has weight at most `t`. -/
  weight_le : ∀ p ∈ terms, ∀ w ∈ p.2, varWeight (spVarVec circ.program w) ≤ t
  /-- Coordinatewise variable-degree sum of every product is bounded by `spVarVec` of `g₀`. -/
  varSum_le : ∀ p ∈ terms, ∀ i,
    (p.2.map fun w ↦ spVarVec circ.program w i).sum ≤ spVarVec circ.program g₀ i

/-- Balanced top-layer expansion: any wire `g₀` of a balanced `SPCircuit`
expands as a sum of at most `(max 1 |R|) ^ (16 * |Var(g₀)| / t)` products of reachable wires of
weight at most `t`, with each product having at most `1 + 4 * (16 * |Var(g₀)| / t)` factors. -/
noncomputable def balanced_top_layer_decomp {K : Type*} [CommSemiring K] {n : ℕ}
    (circ : SPCircuit K n) (hbal : IsBalancedSP circ) (g₀ : Wire n circ.size)
    {t : ℕ} (ht : 1 ≤ t) :
    TopLayerDecomp circ g₀ t :=
  let R := reachableWires circ.program g₀
  have hRclosed : ∀ w ∈ R, reachableWires circ.program w ⊆ R :=
    fun _ hw ↦ reachableWires_subset_of_mem circ.program hw
  let fuel := 16 * varWeight (spVarVec circ.program g₀) / t
  have hlyap : lyapunov circ.program t [g₀] / t ≤ fuel := by
    refine Nat.div_le_div_right ?_
    simp only [lyapunov, listWeight, List.map_singleton, List.sum_singleton]
    exact Nat.sub_le _ _
  let res := expandListAux circ hbal R hRclosed t ht fuel [g₀]
    (fun w hw ↦ by rw [List.mem_singleton.mp hw]; exact self_mem_reachableWires circ.program g₀)
    hlyap
  { terms := res.1
    poly_eq := by simpa using res.2.1
    length_le := res.2.2.1
    prod_len_le := fun p hp ↦ (res.2.2.2 p hp).1
    mem_reachable := fun p hp ↦ (res.2.2.2 p hp).2.1
    weight_le := fun p hp ↦ (res.2.2.2 p hp).2.2.1
    varSum_le := fun p hp i ↦ by simpa using (res.2.2.2 p hp).2.2.2 i }

end CslibFrontier.Circuits.Arithmetic.Multilinear
