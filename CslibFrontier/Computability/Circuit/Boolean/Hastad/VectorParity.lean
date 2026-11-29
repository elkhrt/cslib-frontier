module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Hastad
public import CslibFrontier.Computability.Circuit.Boolean.Parity
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Output Vector-Parity Lower Bounds via Håstad's Switching Lemma

This module provides monadic decision-tree composition (`dtBind`, `combineTrees`), an exact
`2 ^ (-q)` counting bound for shallow decision trees approximating `q` disjoint-block parities
under a partial assignment (`card_dt_eq_parityOn_mul_two_pow`), and a switching-lemma union bound
showing that no small family of constant-depth unbounded-fan-in circuits can cover the `k`-bit
vector of row parities of a `k × k` Boolean matrix (`not_exists_covering_circuits`).

## Main definitions

* `CslibFrontier.Circuits.Boolean.Hastad.dtBind`: monadic composition of Boolean decision trees.
* `CslibFrontier.Circuits.Boolean.Hastad.combineTrees`: combine `q` Boolean decision trees into a
  single `Fin q → Bool`-valued tree.
* `CslibFrontier.Circuits.Boolean.Hastad.rowBlock`: coordinate block of a row in a `k × k` grid.

## Main results

* `CslibFrontier.Circuits.Boolean.Hastad.card_parityOn_eq_mul_two_pow`: base-case exact `2 ^ (-q)`
  distribution of `q` disjoint-block parities with at least one free variable per block.
* `CslibFrontier.Circuits.Boolean.Hastad.card_dt_eq_parityOn_mul_two_pow`: any decision tree of
  depth `d` agrees with `q` disjoint-block parities (each having `≥ d + 1` free variables) on
  exactly a `2 ^ (-q)` fraction of assignments.
* `CslibFrontier.Circuits.Boolean.Hastad.exists_good_rows`: pigeonhole extraction of `s` rows each
  retaining at least `s ^ 2 + 1` free variables.
* `CslibFrontier.Circuits.Boolean.Hastad.not_exists_covering_circuits`: no small family of
  constant-depth unbounded-fan-in circuits can cover all `k` row parities of a `k × k` matrix.
-/

public section

namespace CslibFrontier.Circuits.Boolean.Hastad

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Finset

/-- Monadic composition of decision trees. -/
@[expose] def dtBind {ι β γ : Type*} :
    DecisionTree ι β → (β → DecisionTree ι γ) → DecisionTree ι γ
  | .leaf b, f => f b
  | .node i t₀ t₁, f => .node i (dtBind t₀ f) (dtBind t₁ f)

/-- Evaluating `dtBind t f` feeds `t.eval x` into `f`. -/
theorem eval_dtBind {ι β γ : Type*} (t : DecisionTree ι β) (f : β → DecisionTree ι γ)
    (x : ι → Bool) : (dtBind t f).eval x = (f (t.eval x)).eval x := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [dtBind, DecisionTree.eval_node]
    cases x i <;> simp [ih₀, ih₁]

/-- Depth bound for `dtBind`. -/
theorem depth_dtBind_le {ι β γ : Type*} (t : DecisionTree ι β) (f : β → DecisionTree ι γ)
    {d : ℕ} (hd : ∀ b, (f b).depth ≤ d) : (dtBind t f).depth ≤ t.depth + d := by
  induction t with
  | leaf b => simpa [dtBind] using hd b
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [dtBind, DecisionTree.depth_node]
    omega

/-- Combine `q` Boolean decision trees into a single vector-valued decision tree. -/
@[expose] def combineTrees {ι : Type*} :
    ∀ {q : ℕ}, (Fin q → DecisionTree ι Bool) → DecisionTree ι (Fin q → Bool)
  | 0, _ => .leaf Fin.elim0
  | q + 1, ts =>
    dtBind (ts (Fin.last q)) fun b =>
      (combineTrees fun a : Fin q => ts a.castSucc).map fun v => Fin.snoc v b

/-- Evaluation of `combineTrees` matches each component tree. -/
theorem eval_combineTrees {ι : Type*} :
    ∀ {q : ℕ} (ts : Fin q → DecisionTree ι Bool) (x : ι → Bool) (a : Fin q),
      (combineTrees ts).eval x a = (ts a).eval x
  | 0, _, _, a => Fin.elim0 a
  | q + 1, ts, x, a => by
    simp only [combineTrees, eval_dtBind, DecisionTree.eval_map]
    refine Fin.lastCases ?_ (fun i => ?_) a
    · simp
    · simp [eval_combineTrees]

/-- Depth bound for `combineTrees`. -/
theorem depth_combineTrees_le {ι : Type*} :
    ∀ {q : ℕ} (ts : Fin q → DecisionTree ι Bool) {s : ℕ},
      (∀ a, (ts a).depth ≤ s) → (combineTrees ts).depth ≤ q * s
  | 0, _, _, _ => by simp [combineTrees]
  | q + 1, ts, s, hs => by
    simp only [combineTrees]
    refine (depth_dtBind_le (d := q * s) (ts (Fin.last q)) _ fun b => ?_).trans ?_
    · rw [DecisionTree.depth_map]
      exact depth_combineTrees_le (fun a : Fin q => ts a.castSucc) (fun a => hs a.castSucc)
    · have h1 := hs (Fin.last q)
      rw [Nat.succ_mul]; omega

/-- Base case (`depth = 0`): for `q` pairwise disjoint coordinate blocks each containing a free
bit of `ρ`, every target parity vector `v : Fin q → Bool` is hit by exactly `2 ^ n / 2 ^ q`
assignments. -/
theorem card_parityOn_eq_mul_two_pow {n : ℕ} :
    ∀ {q : ℕ} (rows : Fin q → Finset (Fin n)),
      (Pairwise fun a b => Disjoint (rows a) (rows b)) →
      ∀ (ρ : PartialAssignment (Fin n)) (v : Fin q → Bool),
        (∀ a : Fin q, 1 ≤ #(rows a ∩ ρ.free)) →
        #{x : BitString n | (fun a => parityOn (rows a) (ρ.fill x)) = v} * 2 ^ q = 2 ^ n
  | 0, rows, _, ρ, v, _ => by
    have hEq : ({x : BitString n | (fun a : Fin 0 => parityOn (rows a) (ρ.fill x)) = v} :
        Finset (BitString n)) = univ := by
      ext x; simp [funext_iff]
    rw [hEq, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; simp
  | q + 1, rows, hdisj, ρ, v, hfree => by
    have hne : (rows (Fin.last q) ∩ ρ.free).Nonempty :=
      Finset.card_pos.mp (by have := hfree (Fin.last q); omega)
    obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨hi₀Row, hi₀Free⟩ := Finset.mem_inter.mp hi₀
    have hρi₀ : ρ i₀ = none := PartialAssignment.mem_free.mp hi₀Free
    let flip : BitString n → BitString n := fun x => Function.update x i₀ (!x i₀)
    have hflip_inv : ∀ x, flip (flip x) = x := fun x => by
      funext j; by_cases hj : j = i₀ <;> simp [flip, hj]
    have hflip_fill : ∀ x, ρ.fill (flip x) = Function.update (ρ.fill x) i₀ (!(ρ.fill x i₀)) := by
      intro x
      rw [show flip x = Function.update x i₀ (!x i₀) from rfl,
        PartialAssignment.fill_update_of_eq_none hρi₀,
        PartialAssignment.fill_of_eq_none hρi₀]
    have hflip_other : ∀ (a : Fin q) (x : BitString n),
        parityOn (rows a.castSucc) (ρ.fill (flip x)) = parityOn (rows a.castSucc) (ρ.fill x) := by
      intro a x
      rw [hflip_fill]
      have hnot : i₀ ∉ rows a.castSucc :=
        Finset.disjoint_left.mp (hdisj (Fin.castSucc_ne_last a).symm) hi₀Row
      exact parityOn_update_of_notMem hnot _ _
    have hflip_last : ∀ x : BitString n,
        parityOn (rows (Fin.last q)) (ρ.fill (flip x)) =
          !(parityOn (rows (Fin.last q)) (ρ.fill x)) := fun x => by
      rw [hflip_fill, parityOn_update_not hi₀Row]
    let A : Finset (BitString n) :=
      {x : BitString n | (fun a => parityOn (rows a) (ρ.fill x)) = v}
    let B : Finset (BitString n) :=
      {x : BitString n | (∀ a : Fin q, parityOn (rows a.castSucc) (ρ.fill x) = v a.castSucc) ∧
        parityOn (rows (Fin.last q)) (ρ.fill x) = !(v (Fin.last q))}
    let C : Finset (BitString n) :=
      {x : BitString n | (fun a : Fin q => parityOn (rows a.castSucc) (ρ.fill x)) =
        fun a => v a.castSucc}
    have hAB_card : #A = #B := by
      refine Finset.card_bij (fun x _ => flip x) (fun x hx => ?_) (fun x₁ _ x₂ _ h => ?_)
        (fun y hy => ?_)
      · simp only [A, B, mem_filter, mem_univ, true_and] at hx ⊢
        refine ⟨fun a => by rw [hflip_other, congrFun hx a.castSucc], ?_⟩
        rw [hflip_last, congrFun hx (Fin.last q)]
      · have := congrArg flip h; simpa [hflip_inv] using this
      · refine ⟨flip y, ?_, hflip_inv y⟩
        simp only [A, B, mem_filter, mem_univ, true_and] at hy ⊢
        funext a
        refine Fin.lastCases ?_ (fun j => ?_) a
        · rw [hflip_last, hy.2, Bool.not_not]
        · rw [hflip_other, hy.1]
    have hDisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [A, B, mem_filter, mem_univ, true_and] at hxA hxB
      have h1 : parityOn (rows (Fin.last q)) (ρ.fill x) = v (Fin.last q) :=
        congrFun hxA (Fin.last q)
      rw [h1] at hxB
      cases v (Fin.last q) <;> simp at hxB
    have hUnionAB : A ∪ B = C := by
      ext x
      simp only [A, B, C, mem_union, mem_filter, mem_univ, true_and, funext_iff]
      constructor
      · rintro (h | ⟨h, _⟩) a
        · exact h a.castSucc
        · exact h a
      · intro h
        by_cases hlast : parityOn (rows (Fin.last q)) (ρ.fill x) = v (Fin.last q)
        · left; intro a; refine Fin.lastCases hlast h a
        · right; refine ⟨h, ?_⟩
          cases h1 : parityOn (rows (Fin.last q)) (ρ.fill x) <;> cases h2 : v (Fin.last q) <;>
            simp_all
    have hIH := card_parityOn_eq_mul_two_pow (fun a : Fin q => rows a.castSucc)
      (fun a b hab => hdisj (Fin.castSucc_injective q |>.ne hab)) ρ (fun a => v a.castSucc)
      (fun a => hfree a.castSucc)
    have hC : #C = #A + #B := by rw [← hUnionAB, Finset.card_union_of_disjoint hDisjAB]
    change #A * 2 ^ (q + 1) = 2 ^ n
    rw [pow_succ, ← mul_assoc]
    have h2A : #A * 2 = #C := by omega
    rw [show #A * 2 ^ q * 2 = (#A * 2) * 2 ^ q by ring, h2A]
    exact hIH

/-- **Decision-tree vector-parity counting lemma**: if `q` pairwise disjoint coordinate blocks each
have at least `t.depth + 1` free bits under `ρ`, then `t` agrees with the `q`-bit vector of row
parities of `ρ.fill x` on exactly a `2 ^ (-q)` fraction of assignments `x`. -/
theorem card_dt_eq_parityOn_mul_two_pow {n q : ℕ}
    (rows : Fin q → Finset (Fin n)) (hdisj : Pairwise fun a b => Disjoint (rows a) (rows b)) :
    ∀ (d : ℕ) (ρ : PartialAssignment (Fin n)) (t : DecisionTree (Fin n) (Fin q → Bool)),
      t.depth ≤ d → (∀ a : Fin q, t.depth + 1 ≤ #(rows a ∩ ρ.free)) →
      #{x : BitString n | t.eval x = fun a => parityOn (rows a) (ρ.fill x)} * 2 ^ q = 2 ^ n := by
  intro d
  induction d with
  | zero =>
    intro ρ t hd hfree
    cases t with
    | leaf v =>
      have hcomm : ({x : BitString n | (DecisionTree.leaf v).eval x =
            fun a => parityOn (rows a) (ρ.fill x)} : Finset (BitString n)) =
          ({x : BitString n | (fun a => parityOn (rows a) (ρ.fill x)) = v} :
            Finset (BitString n)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact eq_comm
      rw [hcomm]; exact card_parityOn_eq_mul_two_pow rows hdisj ρ v hfree
    | node _ _ _ => simp at hd
  | succ d ih =>
    intro ρ t hd hfree
    cases t with
    | leaf v =>
      have hcomm : ({x : BitString n | (DecisionTree.leaf v).eval x =
            fun a => parityOn (rows a) (ρ.fill x)} : Finset (BitString n)) =
          ({x : BitString n | (fun a => parityOn (rows a) (ρ.fill x)) = v} :
            Finset (BitString n)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact eq_comm
      rw [hcomm]; exact card_parityOn_eq_mul_two_pow rows hdisj ρ v hfree
    | node i t₀ t₁ =>
      have hd0 : t₀.depth ≤ d := by simp at hd; omega
      have hd1 : t₁.depth ≤ d := by simp at hd; omega
      have hlt0 : t₀.depth < (DecisionTree.node i t₀ t₁).depth := by
        simp only [DecisionTree.depth_node]; omega
      have hlt1 : t₁.depth < (DecisionTree.node i t₀ t₁).depth := by
        simp only [DecisionTree.depth_node]; omega
      have hhalf : ∀ (b : Bool) (tb : DecisionTree (Fin n) (Fin q → Bool)),
          tb.depth ≤ d → tb.depth < (DecisionTree.node i t₀ t₁).depth →
          #{x : BitString n | x i = b ∧ tb.eval x = fun a => parityOn (rows a) (ρ.fill x)} * 2 *
            2 ^ q = 2 ^ n := by
        intro b tb htb htbLt
        let ρb : PartialAssignment (Fin n) :=
          if ρ i = none then Function.update ρ i (some b) else ρ
        let tb' : DecisionTree (Fin n) (Fin q → Bool) :=
          tb.restrict (Function.update PartialAssignment.empty i (some b))
        have hρbFill : ∀ x : BitString n, ρb.fill x = ρ.fill (Function.update x i b) := by
          intro x
          dsimp only [ρb]
          by_cases hi : ρ i = none
          · rw [ite_eq_left hi, PartialAssignment.fill_update,
              PartialAssignment.fill_update_of_eq_none hi]
          · rw [ite_eq_right hi, PartialAssignment.fill_update_of_ne_none hi]
        have htb'Eval : ∀ x : BitString n, tb'.eval x = tb.eval (Function.update x i b) := by
          intro x; simp [tb', DecisionTree.eval_restrict]
        have htb'D : tb'.depth ≤ d := (DecisionTree.depth_restrict_le _ _).trans htb
        have hfreeB : ∀ a : Fin q, tb'.depth + 1 ≤ #(rows a ∩ ρb.free) := by
          intro a
          have hsub : (rows a ∩ ρ.free).erase i ⊆ rows a ∩ ρb.free := by
            intro j hj
            obtain ⟨hne, hjMem⟩ := Finset.mem_erase.mp hj
            obtain ⟨hjR, hjF⟩ := Finset.mem_inter.mp hjMem
            refine Finset.mem_inter.mpr ⟨hjR, ?_⟩
            dsimp only [ρb]
            by_cases hi : ρ i = none
            · rw [ite_eq_left hi, PartialAssignment.free_update]
              exact Finset.mem_erase.mpr ⟨hne, hjF⟩
            · rw [ite_eq_right hi]; exact hjF
          have hcard := (Finset.pred_card_le_card_erase (s := rows a ∩ ρ.free) (a := i)).trans
            (Finset.card_le_card hsub)
          have hfa := hfree a
          have htd : tb'.depth < (DecisionTree.node i t₀ t₁).depth :=
            (DecisionTree.depth_restrict_le _ _).trans_lt htbLt
          omega
        have hIH := ih ρb tb' htb'D hfreeB
        let S : Finset (BitString n) :=
          {x : BitString n | x i = b ∧ tb.eval x = fun a => parityOn (rows a) (ρ.fill x)}
        let T : Finset (BitString n) :=
          {x : BitString n | tb'.eval x = fun a => parityOn (rows a) (ρb.fill x)}
        let T' : Finset (BitString n) :=
          {x : BitString n | x i = !b ∧ tb'.eval x = fun a => parityOn (rows a) (ρb.fill x)}
        have hST_eq : S = ({x : BitString n | x i = b ∧
            tb'.eval x = fun a => parityOn (rows a) (ρb.fill x)} : Finset (BitString n)) := by
          ext x
          dsimp only [S]
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨hxi, hev⟩
            refine ⟨hxi, ?_⟩
            rw [htb'Eval, hρbFill, show Function.update x i b = x by
              funext j; by_cases hj : j = i <;> simp [hj, hxi]]
            exact hev
          · rintro ⟨hxi, hev⟩
            refine ⟨hxi, ?_⟩
            rw [htb'Eval, hρbFill, show Function.update x i b = x by
              funext j; by_cases hj : j = i <;> simp [hj, hxi]] at hev
            exact hev
        let flip : BitString n → BitString n := fun x => Function.update x i (!x i)
        have hflip_inv : ∀ x, flip (flip x) = x := fun x => by
          funext j; by_cases hj : j = i <;> simp [flip, hj]
        have hflip_upd : ∀ x, Function.update (flip x) i b = Function.update x i b := fun x => by
          funext j; by_cases hj : j = i <;> simp [flip, hj]
        have hCardEq : #S = #T' := by
          rw [hST_eq]
          refine Finset.card_bij (fun x _ => flip x) (fun x hx => ?_) (fun x₁ _ x₂ _ h => ?_)
            (fun y hy => ?_)
          · simp only [T', mem_filter, mem_univ, true_and] at hx ⊢
            refine ⟨by simp [flip, hx.1], ?_⟩
            rw [htb'Eval, hρbFill, hflip_upd]
            simpa only [htb'Eval, hρbFill] using hx.2
          · have := congrArg flip h; simpa [hflip_inv] using this
          · refine ⟨flip y, ?_, hflip_inv y⟩
            simp only [T', mem_filter, mem_univ, true_and] at hy ⊢
            refine ⟨by simp [flip, hy.1], ?_⟩
            rw [htb'Eval, hρbFill, hflip_upd]
            simpa only [htb'Eval, hρbFill] using hy.2
        have hDisj : Disjoint S T' := by
          rw [Finset.disjoint_left]; intro x hxS hxT'
          simp only [S, T', mem_filter, mem_univ, true_and] at hxS hxT'
          rw [hxS.1] at hxT'; cases b <;> simp at hxT'
        have hUnion : S ∪ T' = T := by
          rw [hST_eq]; ext x
          simp only [T, T', mem_union, mem_filter, mem_univ, true_and]
          cases hxi : x i <;> cases b <;> simp
        have hTcard : #T = #S * 2 := by
          rw [← hUnion, Finset.card_union_of_disjoint hDisj, ← hCardEq]; omega
        rw [← hTcard]; exact hIH
      have h0 := hhalf false t₀ hd0 hlt0
      have h1 := hhalf true t₁ hd1 hlt1
      let S0 : Finset (BitString n) :=
        {x : BitString n | x i = false ∧ t₀.eval x = fun a => parityOn (rows a) (ρ.fill x)}
      let S1 : Finset (BitString n) :=
        {x : BitString n | x i = true ∧ t₁.eval x = fun a => parityOn (rows a) (ρ.fill x)}
      let SAll : Finset (BitString n) :=
        {x : BitString n | (DecisionTree.node i t₀ t₁).eval x =
          fun a => parityOn (rows a) (ρ.fill x)}
      have hDisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro x hx0 hx1
        simp only [S0, S1, mem_filter, mem_univ, true_and] at hx0 hx1
        rw [hx0.1] at hx1; exact Bool.noConfusion hx1.1
      have hUnion : S0 ∪ S1 = SAll := by
        ext x
        simp only [S0, S1, SAll, mem_union, mem_filter, mem_univ, true_and, DecisionTree.eval_node]
        cases hxi : x i <;> simp [hxi]
      have hCard : #SAll = #S0 + #S1 := by
        rw [← hUnion, Finset.card_union_of_disjoint hDisj]
      change #SAll * 2 ^ q = 2 ^ n
      have h2 : #SAll * 2 ^ q * 2 = 2 ^ n * 2 := by
        have hA : #S0 * 2 * 2 ^ q = 2 ^ n := h0
        have hB : #S1 * 2 * 2 ^ q = 2 ^ n := h1
        rw [hCard]; linarith
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2) h2

/-- Multi-output `shallow_output`: if every gate of depth `≤ C.depth` is `s`-shallow under `ρ`,
then every output wire `r` of `C` is `s`-shallow under `ρ`. -/
theorem shallow_output_at {n m s : ℕ} {ρ : PartialAssignment (Fin n)}
    {C : Circuit Unbounded.signature n m} (hs : 2 ≤ s)
    (hρ : ∀ k, C.program.depths k ≤ C.depth →
      Shallow s ρ fun x => C.program.eval Unbounded.interpretation x k) (r : Fin m) :
    Shallow s ρ fun x => C.eval Unbounded.interpretation x r := by
  change Shallow s ρ fun x => C.program.trace Unbounded.interpretation x (C.outputs r)
  cases hw : C.outputs r with
  | input i => exact shallow_proj hs ρ i
  | gate k =>
    exact hρ k (by simpa only [Circuit.outputDepths, Function.comp_apply, hw,
      Program.wireDepths_gateWire] using C.outputDepths_le_depth r)

/-- Row coordinate block for row `r : Fin k` in a `k × k` Boolean matrix. -/
@[expose] def rowBlock (k : ℕ) (r : Fin k) : Finset (Fin (k * k)) :=
  Finset.univ.filter fun idx : Fin (k * k) => idx.val / k = r.val

/-- Each `rowBlock k r` has cardinality at most `k`. -/
theorem card_rowBlock_le (k : ℕ) (r : Fin k) : #(rowBlock k r) ≤ k := by
  have hkPos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 r)
  have hsub : rowBlock k r ⊆
      Finset.univ.image (fun c : Fin k => (⟨r.val * k + c.val, by
        have h1 : (r.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt r.isLt)
        rw [Nat.succ_mul] at h1; omega⟩ : Fin (k * k))) := by
    intro idx hidx
    rw [rowBlock, mem_filter] at hidx
    refine Finset.mem_image.mpr ⟨⟨idx.val % k, Nat.mod_lt idx.val hkPos⟩, mem_univ _, ?_⟩
    ext; dsimp only
    have := Nat.div_add_mod idx.val k
    rw [hidx.2] at this; nlinarith
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Distinct rows of a `k × k` grid are pairwise disjoint. -/
theorem rowBlock_pairwise_disjoint (k : ℕ) :
    Pairwise fun a b : Fin k => Disjoint (rowBlock k a) (rowBlock k b) := by
  intro a b hab
  rw [Finset.disjoint_left]
  intro idx ha hb
  rw [rowBlock, mem_filter] at ha hb
  exact hab (Fin.ext (ha.2.symm.trans hb.2))

/-- **Pigeonhole on rows**: if `ρ` leaves more than `k * (s ^ 2 + s)` bits free in a `k × k` grid,
then at least `s` rows each contain at least `s ^ 2 + 1` free bits of `ρ`. -/
theorem exists_good_rows {k s : ℕ} {ρ : PartialAssignment (Fin (k * k))}
    (hfree : k * (s * s + s) < #ρ.free) :
    ∃ f : Fin s ↪ Fin k, ∀ a : Fin s, s * s + 1 ≤ #(rowBlock k (f a) ∩ ρ.free) := by
  let good : Finset (Fin k) :=
    Finset.univ.filter fun r : Fin k => s * s + 1 ≤ #(rowBlock k r ∩ ρ.free)
  have hcard : s ≤ #good := by
    by_contra hlt
    have hkPos : 0 < k := by
      by_contra h0; have hk0 : k = 0 := by omega
      subst hk0
      have hle : #ρ.free ≤ 0 := (Finset.card_le_univ ρ.free).trans (by simp)
      omega
    have hPart : ρ.free = Finset.univ.biUnion fun r : Fin k => rowBlock k r ∩ ρ.free := by
      ext idx
      simp only [Finset.mem_biUnion, mem_univ, true_and, mem_inter, rowBlock, mem_filter]
      constructor
      · intro h; exact ⟨⟨idx.val / k, Nat.div_lt_of_lt_mul idx.isLt⟩, rfl, h⟩
      · rintro ⟨_, _, h⟩; exact h
    have hSum : #ρ.free ≤ ∑ r : Fin k, #(rowBlock k r ∩ ρ.free) := by
      conv_lhs => rw [hPart]
      exact Finset.card_biUnion_le
    have hSplit : ∑ r : Fin k, #(rowBlock k r ∩ ρ.free) =
        (∑ r ∈ good, #(rowBlock k r ∩ ρ.free)) +
          (∑ r ∈ goodᶜ, #(rowBlock k r ∩ ρ.free)) :=
      (Finset.sum_add_sum_compl good _).symm
    have hGoodBound : ∑ r ∈ good, #(rowBlock k r ∩ ρ.free) ≤ #good * k := by
      calc ∑ r ∈ good, #(rowBlock k r ∩ ρ.free)
          ≤ ∑ _r ∈ good, k := Finset.sum_le_sum fun r _ =>
              (Finset.card_le_card Finset.inter_subset_left).trans (card_rowBlock_le k r)
        _ = #good * k := by rw [Finset.sum_const, smul_eq_mul]
    have hBadBound : ∑ r ∈ goodᶜ, #(rowBlock k r ∩ ρ.free) ≤ k * (s * s) := by
      calc ∑ r ∈ goodᶜ, #(rowBlock k r ∩ ρ.free)
          ≤ ∑ _r ∈ goodᶜ, (s * s) := Finset.sum_le_sum fun r hr => by
              rw [Finset.mem_compl, mem_filter] at hr
              push Not at hr; have := hr (mem_univ r); omega
        _ = #goodᶜ * (s * s) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ k * (s * s) := Nat.mul_le_mul_right _
              ((Finset.card_le_univ _).trans (by simp))
    have hgoodLe : #good * k ≤ s * k := Nat.mul_le_mul_right k (by omega)
    nlinarith
  obtain ⟨sub, hsubGood, hsubCard⟩ := Finset.exists_subset_card_eq hcard
  have hequiv : Fin s ≃ sub := Fintype.equivOfCardEq (by simp [hsubCard])
  refine ⟨⟨fun a => (hequiv a).val, fun a b h => hequiv.injective (Subtype.ext h)⟩, fun a => ?_⟩
  have hmem := hsubGood (hequiv a).property
  exact (mem_filter.mp hmem).2

/-- **No small family of constant-depth circuits can cover all `k` row parities**:
given `T` unbounded-fan-in circuits of depth `≤ d` and size `≤ S` with `s ≥ 2`,
`s * (16 * s + 1) ^ d ≤ k ^ 2`, `k * (s ^ 2 + s) < k ^ 2 / (16 * s + 1) ^ d`,
`T * S < 2 ^ s`, and `T < 2 ^ s`, there is an input on which none of the `T` circuits matches
all `k` row parities simultaneously. -/
theorem not_exists_covering_circuits {k d s T S : ℕ}
    (hs : 2 ≤ s) (hn : s * (16 * s + 1) ^ d ≤ k * k)
    (hFreeEnough : k * (s * s + s) < (k * k) / (16 * s + 1) ^ d)
    (hTS : T * S < 2 ^ s) (hT : T < 2 ^ s)
    (cands : Fin T → Circuit Unbounded.signature (k * k) k)
    (hDepth : ∀ t, (cands t).depth ≤ d) (hSize : ∀ t, (cands t).size ≤ S)
    (hCover : ∀ x : BitString (k * k), ∃ t : Fin T,
      ∀ r : Fin k, (cands t).eval Unbounded.interpretation x r = parityOn (rowBlock k r) x) :
    False := by
  classical
  let ℓ := (k * k) / (16 * s + 1) ^ d
  let W := PartialAssignment.withFree (Fin (k * k)) ℓ
  have hWpos : 0 < #W := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    exact Nat.mul_pos (Nat.choose_pos (Nat.div_le_self _ _)) (by positivity)
  let bad (t : Fin T) : Finset (PartialAssignment (Fin (k * k))) :=
    {ρ ∈ W | ∃ g, (cands t).program.depths g ≤ d ∧
      ¬ Shallow s ρ fun x => (cands t).program.eval Unbounded.interpretation x g}
  have hBadEach : ∀ t : Fin T, 2 ^ s * #(bad t) ≤ S * #W := fun t => by
    have h := Unbounded.two_pow_mul_card_filter_exists_not_shallow_le
      (p := (cands t).program) hs hn d le_rfl
    have hG : #{g | (cands t).program.depths g ≤ d} ≤ S :=
      ((Finset.card_filter_le _ _).trans (by simp)).trans (hSize t)
    exact h.trans (Nat.mul_le_mul_right _ hG)
  let badAll := Finset.univ.biUnion bad
  have hBadAll : 2 ^ s * #badAll ≤ T * S * #W := by
    calc 2 ^ s * #badAll
        ≤ 2 ^ s * ∑ t : Fin T, #(bad t) := Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ t : Fin T, 2 ^ s * #(bad t) := Finset.mul_sum _ _ _
      _ ≤ ∑ _t : Fin T, S * #W := Finset.sum_le_sum fun t _ => hBadEach t
      _ = T * S * #W := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_assoc]
  have hBadLt : #badAll < #W :=
    Nat.lt_of_mul_lt_mul_left (a := 2 ^ s)
      (hBadAll.trans_lt (Nat.mul_lt_mul_of_pos_right hTS hWpos))
  obtain ⟨ρ, hρW, hρGood⟩ := Finset.exists_mem_notMem_of_card_lt_card hBadLt
  have hρFree : #ρ.free = ℓ := PartialAssignment.mem_withFree.mp hρW
  obtain ⟨rowIdx, hRows⟩ := exists_good_rows (by rw [hρFree]; exact hFreeEnough)
  have hTree : ∀ t : Fin T, ∃ tree : DecisionTree (Fin (k * k)) (Fin s → Bool),
      tree.depth ≤ s * s ∧
      ∀ x : BitString (k * k),
        tree.eval x = fun a : Fin s =>
          (cands t).eval Unbounded.interpretation (ρ.fill x) (rowIdx a) := by
    intro t
    have hGates : ∀ g, (cands t).program.depths g ≤ (cands t).depth →
        Shallow s ρ fun x => (cands t).program.eval Unbounded.interpretation x g := by
      intro g hg
      by_contra hdeep
      exact hρGood (Finset.mem_biUnion.mpr
        ⟨t, mem_univ t, mem_filter.mpr ⟨hρW, g, hg.trans (hDepth t), hdeep⟩⟩)
    have hEach : ∀ a : Fin s, ∃ tr : DecisionTree (Fin (k * k)) Bool,
        (∀ x, tr.eval x = (cands t).eval Unbounded.interpretation (ρ.fill x) (rowIdx a)) ∧
          tr.depth < s :=
      fun a => (shallow_output_at hs hGates (rowIdx a)).exists_tree
    choose ts htsEval htsDepth using hEach
    refine ⟨combineTrees ts,
      depth_combineTrees_le ts (fun a => (htsDepth a).le),
      fun x => funext fun a => by rw [eval_combineTrees, htsEval]⟩
  choose trees hTreeDepth hTreeEval using hTree
  let rows : Fin s → Finset (Fin (k * k)) := fun a => rowBlock k (rowIdx a)
  have hDisj : Pairwise fun a b => Disjoint (rows a) (rows b) :=
    fun a b hab => rowBlock_pairwise_disjoint k (rowIdx.injective.ne hab)
  have hAgreeEach : ∀ t : Fin T,
      #{x : BitString (k * k) | (trees t).eval x = fun a => parityOn (rows a) (ρ.fill x)} *
        2 ^ s = 2 ^ (k * k) := fun t =>
    card_dt_eq_parityOn_mul_two_pow rows hDisj (s * s) ρ (trees t) (hTreeDepth t)
      (fun a => by
        have h1 := hTreeDepth t
        have h2 : s * s + 1 ≤ #(rows a ∩ ρ.free) := hRows a
        omega)
  have hAllCovered : (Finset.univ : Finset (BitString (k * k))) ⊆ Finset.univ.biUnion
      fun t : Fin T =>
        {x : BitString (k * k) | (trees t).eval x = fun a => parityOn (rows a) (ρ.fill x)} := by
    intro x _
    obtain ⟨t, ht⟩ := hCover (ρ.fill x)
    refine Finset.mem_biUnion.mpr ⟨t, mem_univ t, mem_filter.mpr ⟨mem_univ x, ?_⟩⟩
    rw [hTreeEval t x]
    funext a
    exact ht (rowIdx a)
  have hCount : 2 ^ (k * k) * 2 ^ s ≤ T * 2 ^ (k * k) := by
    calc 2 ^ (k * k) * 2 ^ s
        = #(Finset.univ : Finset (BitString (k * k))) * 2 ^ s := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      _ ≤ (∑ t : Fin T,
            #{x : BitString (k * k) | (trees t).eval x = fun a => parityOn (rows a) (ρ.fill x)}) *
            2 ^ s :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hAllCovered).trans Finset.card_biUnion_le)
      _ = ∑ t : Fin T,
            #{x : BitString (k * k) | (trees t).eval x = fun a => parityOn (rows a) (ρ.fill x)} *
              2 ^ s := Finset.sum_mul _ _ _
      _ = ∑ _t : Fin T, 2 ^ (k * k) := Finset.sum_congr rfl fun t _ => hAgreeEach t
      _ = T * 2 ^ (k * k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h2sLeT : 2 ^ s ≤ T := by
    have hpos : 0 < 2 ^ (k * k) := Nat.two_pow_pos (k * k)
    rw [mul_comm T (2 ^ (k * k))] at hCount
    exact Nat.le_of_mul_le_mul_left hCount hpos
  omega

end CslibFrontier.Circuits.Boolean.Hastad

end
