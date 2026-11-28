module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.MonotoneReal.Clique
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import CslibFrontier.Logics.Propositional.Resolution.CliqueColoring
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feasible Monotone Real Interpolation and Cutting Planes Lower Bounds

Every Cutting Planes refutation of the clique-coloring formula `CNF.cliqueColoring n k r` of size
`s` yields a monotone real circuit of size at most `s` separating `k`-cliques from `r`-colorable
graphs. Combined with the exponential monotone real circuit lower bound, this establishes an
unconditional exponential lower bound on unrestricted Cutting Planes proof size.

## Main results

* `CslibFrontier.Logic.PL.CuttingPlanes.pudlak_monotoneReal_interpolation`: any unrestricted
  Cutting Planes refutation of `CNF.cliqueColoring n k r` of size `s` yields a monotone real
  circuit of size at most `s` separating `k`-cliques from `r`-colorable graphs.
* `CslibFrontier.Logic.PL.CuttingPlanes.cuttingPlanes_cliqueColoring_lb`: every unrestricted
  Cutting Planes refutation of `CNF.cliqueColoring n (4 * l ^ 2 + 1) (4 * l ^ 2)` has size
  strictly greater than `2 ^ l` for `l ≥ 2` and `n` above an explicit polynomial threshold.
-/

public section

namespace CslibFrontier.Logic.PL.CuttingPlanes

open Cslib Cslib.Logic.PL Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Clique
  CslibFrontier.Circuits.MonotoneReal Finset

/-! ### Feasible Monotone Real Interpolation for Cutting Planes -/

/-- A clause inequality `I` of `CNF.clique n k` (embedded via `Sum.inl` / `Sum.inr ∘ Sum.inl`)
has at most one shared edge variable, with coefficient `+1`, and zero `z`-coefficients. -/
private theorem clique_clause_toIneq_props {n k r : ℕ}
    {c : Clause (Fin (edgeCount n) ⊕ Fin k × Fin n)} (hc : c ∈ CNF.clique n k) :
    let I : Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r)) :=
      (c.relabel (Sum.map id Sum.inl)).toIneq
    (∀ z : Fin n × Fin r, I.coeff (.inr (.inr z)) = 0) ∧
    ((∀ e : Fin (edgeCount n), I.coeff (.inl e) = 0) ∨
      ∃ e₀ : Fin (edgeCount n), I.coeff (.inl e₀) = 1 ∧
        ∀ e : Fin (edgeCount n), e ≠ e₀ → I.coeff (.inl e) = 0) := by
  intro I
  have hIeq : I = c.toIneq.relabel (Sum.map id Sum.inl) :=
    Clause.toIneq_relabel (Function.injective_id.sumMap Sum.inl_injective) c
  have hz : ∀ z : Fin n × Fin r, I.coeff (.inr (.inr z)) = 0 := by
    intro z
    rw [hIeq, Ineq.coeff_relabel, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨a | b, h⟩ <;> simp at h
  refine ⟨hz, ?_⟩
  have hcoeff_e : ∀ e : Fin (edgeCount n), I.coeff (.inl e) = c.toIneq.coeff (.inl e) := fun e => by
    rw [hIeq]
    exact Ineq.coeff_relabel_apply
      (Function.injective_id.sumMap Sum.inl_injective) c.toIneq (.inl e)
  rcases CNF.mem_clique.1 hc with ⟨u, rfl⟩ | ⟨u, v, -, i, rfl⟩ | ⟨u, v, -, i, j, hij, rfl⟩
  · left
    intro e
    rw [hcoeff_e e, Clause.toIneq, Ineq.coeff_add, Ineq.coeff_contra, Finsupp.add_apply,
      Finsupp.zero_apply, zero_add]
    have hsum : ∀ s : Finset (Literal (Fin (edgeCount n) ⊕ Fin k × Fin n)),
        (∀ l ∈ s, l.1 ≠ .inl e) → (∑ l ∈ s, l.toIneq).coeff (.inl e) = 0 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Ineq.coeff_add, Finsupp.add_apply,
          ih (fun l hl => hs l (Finset.mem_insert_of_mem hl)), add_zero]
        have hne : a.1 ≠ .inl e := hs a (Finset.mem_insert_self _ _)
        cases hb : a.2 <;> simp [Literal.toIneq, Ineq.nonneg, Ineq.leOne, hb, hne]
    refine hsum _ fun l hl => ?_
    have := List.mem_toFinset.1 hl
    simp only [CNF.cliqueMemberClause, List.mem_map] at this
    obtain ⟨_, _, rfl⟩ := this
    simp
  · left
    intro e
    rw [hcoeff_e e, Clause.toIneq, Ineq.coeff_add, Ineq.coeff_contra, Finsupp.add_apply,
      Finsupp.zero_apply, zero_add]
    have hsum : ∀ s : Finset (Literal (Fin (edgeCount n) ⊕ Fin k × Fin n)),
        (∀ l ∈ s, l.1 ≠ .inl e) → (∑ l ∈ s, l.toIneq).coeff (.inl e) = 0 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Ineq.coeff_add, Finsupp.add_apply,
          ih (fun l hl => hs l (Finset.mem_insert_of_mem hl)), add_zero]
        have hne : a.1 ≠ .inl e := hs a (Finset.mem_insert_self _ _)
        cases hb : a.2 <;> simp [Literal.toIneq, Ineq.nonneg, Ineq.leOne, hb, hne]
    refine hsum _ fun l hl => ?_
    have := List.mem_toFinset.1 hl
    simp only [CNF.cliqueDistinctClause, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl <;> simp
  · right
    refine ⟨edgeEquiv n (edge hij), ?_, ?_⟩
    · rw [hcoeff_e, Clause.toIneq, CNF.cliqueEdgeClause]
      have hne1 : ((Sum.inr (u, i) : Fin (edgeCount n) ⊕ Fin k × Fin n), false) ≠
          (Sum.inr (v, j), false) := by
        intro h; exact hij (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj h).1)).2
      have hne2 : ((Sum.inr (u, i) : Fin (edgeCount n) ⊕ Fin k × Fin n), false) ≠
          (Sum.inl (edgeEquiv n (edge hij)), true) := by simp
      have hne3 : ((Sum.inr (v, j) : Fin (edgeCount n) ⊕ Fin k × Fin n), false) ≠
          (Sum.inl (edgeEquiv n (edge hij)), true) := by simp
      simp [List.toFinset_cons, hne1, hne2, hne3, Literal.toIneq, Ineq.nonneg, Ineq.leOne]
    · intro e he
      rw [hcoeff_e, Clause.toIneq, CNF.cliqueEdgeClause]
      have hne1 : ((Sum.inr (u, i) : Fin (edgeCount n) ⊕ Fin k × Fin n), false) ≠
          (Sum.inr (v, j), false) := by
        intro h; exact hij (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj h).1)).2
      have hne2 : ((Sum.inr (u, i) : Fin (edgeCount n) ⊕ Fin k × Fin n), false) ≠
          (Sum.inl (edgeEquiv n (edge hij)), true) := by simp
      have hne3 : ((Sum.inr (v, j) : Fin (edgeCount n) ⊕ Fin k × Fin n), false) ≠
          (Sum.inl (edgeEquiv n (edge hij)), true) := by simp
      have he' : Sum.inl (edgeEquiv n (edge hij)) ≠
          (Sum.inl e : Fin (edgeCount n) ⊕ Fin k × Fin n) :=
        fun h => he (Sum.inl.inj h).symm
      simp [List.toFinset_cons, hne1, hne2, hne3, Literal.toIneq, Ineq.nonneg, Ineq.leOne, he']

private theorem coloring_clause_toIneq_q_zero {n k r : ℕ}
    {c : Clause (Fin (edgeCount n) ⊕ Fin n × Fin r)} (q : Fin k × Fin n) :
    ((c.relabel (Sum.map id Sum.inr)).toIneq :
        Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r))).coeff (.inr (.inl q)) = 0 := by
  rw [Clause.toIneq_relabel (Function.injective_id.sumMap Sum.inr_injective), Ineq.coeff_relabel,
    Finsupp.mapDomain_of_notMem_range]
  rintro ⟨a | b, h⟩ <;> simp at h

/-- Split linear evaluation of an inequality over `Fin m ⊕ (α ⊕ β)`. -/
private noncomputable def lhsP {m : ℕ} {α β : Type*}
    (I : Ineq (Fin m ⊕ (α ⊕ β))) (p : Fin m → Bool) : ℝ :=
  ∑ j : Fin m, (I.coeff (.inl j) : ℝ) * (if p j then 1 else 0)

private noncomputable def lhsQ {m : ℕ} {α β : Type*} [Fintype α]
    (I : Ineq (Fin m ⊕ (α ⊕ β))) (q : α → Bool) : ℝ :=
  ∑ a : α, (I.coeff (.inr (.inl a)) : ℝ) * (if q a then 1 else 0)

private noncomputable def lhsZ {m : ℕ} {α β : Type*} [Fintype β]
    (I : Ineq (Fin m ⊕ (α ⊕ β))) (z : β → Bool) : ℝ :=
  ∑ b : β, (I.coeff (.inr (.inr b)) : ℝ) * (if z b then 1 else 0)

private theorem lhs_split {m : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (I : Ineq (Fin m ⊕ (α ⊕ β))) (p : Fin m → Bool) (q : α → Bool) (z : β → Bool) :
    (I.lhs (Sum.elim p (Sum.elim q z)) : ℝ) = lhsP I p + lhsQ I q + lhsZ I z := by
  rw [Ineq.lhs_eq_sum, Int.cast_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [lhsP, lhsQ, lhsZ, Sum.elim_inl, Sum.elim_inr, Int.cast_mul, add_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => by cases p j <;> simp
  · congr 1
    · refine Finset.sum_congr rfl fun a _ => by cases q a <;> simp
    · refine Finset.sum_congr rfl fun b _ => by cases z b <;> simp

/-- Append one new gate at wire index `s` on top of an existing size-`s` gate array. -/
private def snocGates {m s : ℕ}
    (g_prev : ∀ idx : Fin s, MonotoneRealGate m idx.val)
    (g_new : MonotoneRealGate m s) :
    ∀ idx : Fin (s + 1), MonotoneRealGate m idx.val :=
  fun idx =>
    if h : idx.val < s then g_prev ⟨idx.val, h⟩
    else Eq.rec (motive := fun k _ => MonotoneRealGate m k) g_new (show s = idx.val by omega)

private theorem snocGates_lt {m s : ℕ}
    (g_prev : ∀ idx : Fin s, MonotoneRealGate m idx.val)
    (g_new : MonotoneRealGate m s) (idx : Fin (s + 1)) (h : idx.val < s) :
    snocGates g_prev g_new idx = g_prev ⟨idx.val, h⟩ := by
  simp [snocGates, h]

private theorem snocGates_last {m s : ℕ}
    (g_prev : ∀ idx : Fin s, MonotoneRealGate m idx.val)
    (g_new : MonotoneRealGate m s) :
    snocGates g_prev g_new ⟨s, Nat.lt_succ_self s⟩ = g_new := by
  simp [snocGates]

private theorem evalWire_snocGates_lt {m s : ℕ}
    (g_prev : ∀ idx : Fin s, MonotoneRealGate m idx.val)
    (g_new : MonotoneRealGate m s) (out₁ : Fin (s + 1)) (out₂ : Fin s)
    (x : Fin m → Bool) (idx : Fin s) :
    (MonotoneRealCircuit.mk (s + 1) (snocGates g_prev g_new) out₁).evalWire x
        ⟨idx.val, Nat.lt_succ_of_lt idx.isLt⟩ =
      (MonotoneRealCircuit.mk s g_prev out₂).evalWire x idx := by
  obtain ⟨v, hv⟩ := idx
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    have hg : snocGates g_prev g_new ⟨v, Nat.lt_succ_of_lt hv⟩ = g_prev ⟨v, hv⟩ :=
      snocGates_lt g_prev g_new ⟨v, Nat.lt_succ_of_lt hv⟩ hv
    cases hgate : g_prev ⟨v, hv⟩ with
    | input j =>
      rw [MonotoneRealCircuit.evalWire_input _ _ _ (hg.trans hgate),
        MonotoneRealCircuit.evalWire_input _ _ _ hgate]
    | const c =>
      rw [MonotoneRealCircuit.evalWire_const _ _ _ (hg.trans hgate),
        MonotoneRealCircuit.evalWire_const _ _ _ hgate]
    | binary f hmono i₁ i₂ =>
      rw [MonotoneRealCircuit.evalWire_binary
          (C := MonotoneRealCircuit.mk (s + 1) (snocGates g_prev g_new) out₁)
          x ⟨v, Nat.lt_succ_of_lt hv⟩ (hg.trans hgate),
        MonotoneRealCircuit.evalWire_binary
          (C := MonotoneRealCircuit.mk s g_prev out₂) x ⟨v, hv⟩ hgate]
      rw [ih i₁.val i₁.isLt (lt_trans i₁.isLt hv), ih i₂.val i₂.isLt (lt_trans i₂.isLt hv)]

private theorem eval_snocGates_last_const {m s : ℕ}
    (g_prev : ∀ idx : Fin s, MonotoneRealGate m idx.val) (c : ℝ) (x : Fin m → Bool) :
    (MonotoneRealCircuit.mk (s + 1) (snocGates g_prev (.const c))
        ⟨s, Nat.lt_succ_self s⟩).eval x = c :=
  MonotoneRealCircuit.evalWire_const _ _ _ (snocGates_last g_prev (.const c))

private theorem eval_snocGates_last_input {m s : ℕ}
    (g_prev : ∀ idx : Fin s, MonotoneRealGate m idx.val) (j : Fin m) (x : Fin m → Bool) :
    (MonotoneRealCircuit.mk (s + 1) (snocGates g_prev (.input j))
        ⟨s, Nat.lt_succ_self s⟩).eval x = if x j then 1 else 0 :=
  MonotoneRealCircuit.evalWire_input _ _ _ (snocGates_last g_prev (.input j))

private theorem eval_snocGates_last_binary {m s : ℕ}
    (g_prev : ∀ idx : Fin s, MonotoneRealGate m idx.val)
    (f : ℝ → ℝ → ℝ) (hmono : ∀ ⦃a₁ a₂ b₁ b₂ : ℝ⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → f a₁ b₁ ≤ f a₂ b₂)
    (i₁ i₂ : Fin s) (x : Fin m → Bool) :
    (MonotoneRealCircuit.mk (s + 1) (snocGates g_prev (.binary f hmono i₁ i₂))
        ⟨s, Nat.lt_succ_self s⟩).eval x =
      f ((MonotoneRealCircuit.mk s g_prev i₁).eval x)
        ((MonotoneRealCircuit.mk s g_prev i₂).eval x) := by
  rw [MonotoneRealCircuit.eval,
    MonotoneRealCircuit.evalWire_binary _ _ _ (snocGates_last g_prev (.binary f hmono i₁ i₂))]
  rw [evalWire_snocGates_lt g_prev _ ⟨s, Nat.lt_succ_self s⟩ i₁ x i₁,
    evalWire_snocGates_lt g_prev _ ⟨s, Nat.lt_succ_self s⟩ i₂ x i₂]
  rfl

/-- Cons step for monotone real interpolation: extend a valid gate array for `ls` by one gate
satisfying the two-sided invariant for the newly prepended inequality `I_new`. -/
private theorem pudlak_cons_step {n k r : ℕ}
    {ls : List (Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r)))}
    (I_new : Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r)))
    (g_prev : ∀ idx : Fin ls.length, MonotoneRealGate (edgeCount n) idx.val)
    (hinv_prev :
      ∀ (idx : Fin ls.length),
        let I := ls[ls.length - 1 - idx.val]'(by omega)
        (∀ (p : Fin (edgeCount n) → Bool) (q : Fin k × Fin n → Bool),
          (CNF.clique n k).eval (Sum.elim p q) = true →
          (I.bound : ℝ) ≤ (MonotoneRealCircuit.mk ls.length g_prev idx).eval p + lhsQ I q) ∧
        (∀ (p : Fin (edgeCount n) → Bool) (z : Fin n × Fin r → Bool),
          (CNF.coloring n r).eval (Sum.elim p z) = true →
          (MonotoneRealCircuit.mk ls.length g_prev idx).eval p ≤ lhsP I p + lhsZ I z))
    (g_new : MonotoneRealGate (edgeCount n) ls.length)
    (hA_new : ∀ (p : Fin (edgeCount n) → Bool) (q : Fin k × Fin n → Bool),
      (CNF.clique n k).eval (Sum.elim p q) = true →
      (I_new.bound : ℝ) ≤
        (MonotoneRealCircuit.mk (ls.length + 1) (snocGates g_prev g_new)
          ⟨ls.length, Nat.lt_succ_self _⟩).eval p + lhsQ I_new q)
    (hB_new : ∀ (p : Fin (edgeCount n) → Bool) (z : Fin n × Fin r → Bool),
      (CNF.coloring n r).eval (Sum.elim p z) = true →
      (MonotoneRealCircuit.mk (ls.length + 1) (snocGates g_prev g_new)
        ⟨ls.length, Nat.lt_succ_self _⟩).eval p ≤ lhsP I_new p + lhsZ I_new z) :
    ∃ (gates : ∀ idx : Fin (I_new :: ls).length, MonotoneRealGate (edgeCount n) idx.val),
      ∀ (idx : Fin (I_new :: ls).length),
        let I := (I_new :: ls)[(I_new :: ls).length - 1 - idx.val]'(by omega)
        (∀ (p : Fin (edgeCount n) → Bool) (q : Fin k × Fin n → Bool),
          (CNF.clique n k).eval (Sum.elim p q) = true →
          (I.bound : ℝ) ≤
            (MonotoneRealCircuit.mk (I_new :: ls).length gates idx).eval p + lhsQ I q) ∧
        (∀ (p : Fin (edgeCount n) → Bool) (z : Fin n × Fin r → Bool),
          (CNF.coloring n r).eval (Sum.elim p z) = true →
          (MonotoneRealCircuit.mk (I_new :: ls).length gates idx).eval p ≤
            lhsP I p + lhsZ I z) := by
  refine ⟨snocGates g_prev g_new, fun idx => ?_⟩
  have hlen : (I_new :: ls).length = ls.length + 1 := rfl
  by_cases hlt : idx.val < ls.length
  · have hidx_eq : (I_new :: ls)[(I_new :: ls).length - 1 - idx.val]'(by omega) =
        ls[ls.length - 1 - idx.val]'(by omega) := by
      simp only [List.length_cons]
      have hpos : ls.length - idx.val = (ls.length - 1 - idx.val) + 1 := by omega
      simp [hpos]
    rw [hidx_eq]
    have heval : ∀ p,
        (MonotoneRealCircuit.mk (ls.length + 1) (snocGates g_prev g_new) idx).eval p =
        (MonotoneRealCircuit.mk ls.length g_prev ⟨idx.val, hlt⟩).eval p := fun p =>
      evalWire_snocGates_lt g_prev g_new idx ⟨idx.val, hlt⟩ p ⟨idx.val, hlt⟩
    simpa [heval] using hinv_prev ⟨idx.val, hlt⟩
  · have heq : idx.val = ls.length := by
      have := idx.isLt; simp only [List.length_cons] at this; omega
    have hidx_eq : (I_new :: ls)[(I_new :: ls).length - 1 - idx.val]'(by omega) = I_new := by
      simp [heq]
    rw [hidx_eq]
    have hfin : idx = ⟨ls.length, Nat.lt_succ_self ls.length⟩ := Fin.ext heq
    rw [hfin]
    exact ⟨hA_new, hB_new⟩

/-- Feasible monotone real circuit interpolation for `CNF.cliqueColoring n k r`: every
unrestricted Cutting Planes proof `ls` of `CNF.cliqueColoring n k r` builds a monotone real
circuit of size `ls.length` whose wires satisfy the two-sided real interpolation invariant for
every line of `ls`. -/
private theorem pudlak_interpolation_proof {n k r : ℕ}
    {ls : List (Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r)))}
    (hproof : CuttingPlanes.IsProof (CNF.cliqueColoring n k r).toIneqs ls) :
    ∃ (gates : ∀ idx : Fin ls.length, MonotoneRealGate (edgeCount n) idx.val),
      ∀ (idx : Fin ls.length),
        let I := ls[ls.length - 1 - idx.val]'(by omega)
        (∀ (p : Fin (edgeCount n) → Bool) (q : Fin k × Fin n → Bool),
          (CNF.clique n k).eval (Sum.elim p q) = true →
          (I.bound : ℝ) ≤ (MonotoneRealCircuit.mk ls.length gates idx).eval p + lhsQ I q) ∧
        (∀ (p : Fin (edgeCount n) → Bool) (z : Fin n × Fin r → Bool),
          (CNF.coloring n r).eval (Sum.elim p z) = true →
          (MonotoneRealCircuit.mk ls.length gates idx).eval p ≤ lhsP I p + lhsZ I z) := by
  classical
  induction hproof with
  | nil =>
    exact ⟨fun idx => Fin.elim0 idx, fun idx => Fin.elim0 idx⟩
  | @hyp ls I hprev hI ih =>
    obtain ⟨g_prev, hinv_prev⟩ := ih
    obtain ⟨cl, hcl_mem, rfl⟩ := hI
    have hcl_or : (∃ c ∈ CNF.clique n k, c.relabel (Sum.map id Sum.inl) = cl) ∨
        (∃ c ∈ CNF.coloring n r, c.relabel (Sum.map id Sum.inr) = cl) := by
      simpa [CNF.cliqueColoring, CNF.appendShared, CNF.relabel] using hcl_mem
    rcases hcl_or with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · let cL : Clause (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r)) :=
        c.relabel (Sum.map id Sum.inl)
      obtain ⟨hz0, hzero | ⟨e₀, he₀1, he₀rest⟩⟩ := clique_clause_toIneq_props (r := r) hc
      · refine pudlak_cons_step cL.toIneq g_prev hinv_prev (.const 0)
            (fun p q hq => ?_) (fun p z _ => ?_)
        · rw [eval_snocGates_last_const, zero_add]
          have hholds : cL.toIneq.Holds
              (Sum.elim p (Sum.elim q (fun _ : Fin n × Fin r => false))) := by
            rw [Clause.holds_toIneq_iff, Clause.eval_relabel]
            have hcomp :
                Sum.elim p (Sum.elim q fun _ : Fin n × Fin r => false) ∘ Sum.map id Sum.inl =
                Sum.elim p q := by
              funext x; cases x <;> rfl
            rw [hcomp]
            exact (CNF.eval_eq_true_iff _ _).1 hq c hc
          have hlhs := lhs_split cL.toIneq p q (fun _ : Fin n × Fin r => false)
          have hp0 : lhsP cL.toIneq p = 0 := by simp [lhsP, cL, hzero]
          have hz0' : lhsZ cL.toIneq (fun _ : Fin n × Fin r => false) = 0 := by
            simp [lhsZ, cL, hz0]
          have hbd : (cL.toIneq.bound : ℝ) ≤
              (cL.toIneq.lhs (Sum.elim p (Sum.elim q (fun _ : Fin n × Fin r => false))) : ℝ) :=
            Int.cast_le.2 hholds
          linarith
        · rw [eval_snocGates_last_const]
          simp [lhsP, lhsZ, cL, hzero, hz0]
      · refine pudlak_cons_step cL.toIneq g_prev hinv_prev (.input e₀)
            (fun p q hq => ?_) (fun p z _ => ?_)
        · rw [eval_snocGates_last_input]
          have hholds : cL.toIneq.Holds
              (Sum.elim p (Sum.elim q (fun _ : Fin n × Fin r => false))) := by
            rw [Clause.holds_toIneq_iff, Clause.eval_relabel]
            have hcomp :
                Sum.elim p (Sum.elim q fun _ : Fin n × Fin r => false) ∘ Sum.map id Sum.inl =
                Sum.elim p q := by
              funext x; cases x <;> rfl
            rw [hcomp]
            exact (CNF.eval_eq_true_iff _ _).1 hq c hc
          have hlhs := lhs_split cL.toIneq p q (fun _ : Fin n × Fin r => false)
          have hp_eq : lhsP cL.toIneq p = if p e₀ then 1 else 0 := by
            rw [lhsP, Finset.sum_eq_single e₀]
            · simp [cL, he₀1]
            · intro e _ hne; simp [cL, he₀rest e hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          have hz0' : lhsZ cL.toIneq (fun _ : Fin n × Fin r => false) = 0 := by
            simp [lhsZ, cL, hz0]
          have hbd : (cL.toIneq.bound : ℝ) ≤
              (cL.toIneq.lhs (Sum.elim p (Sum.elim q (fun _ : Fin n × Fin r => false))) : ℝ) :=
            Int.cast_le.2 hholds
          linarith
        · rw [eval_snocGates_last_input]
          have hp_eq : lhsP cL.toIneq p = if p e₀ then 1 else 0 := by
            rw [lhsP, Finset.sum_eq_single e₀]
            · simp [cL, he₀1]
            · intro e _ hne; simp [cL, he₀rest e hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          have hz0' : lhsZ cL.toIneq z = 0 := by simp [lhsZ, cL, hz0]
          linarith
    · let cR : Clause (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r)) :=
        c.relabel (Sum.map id Sum.inr)
      refine pudlak_cons_step cR.toIneq g_prev hinv_prev
          (.const (cR.toIneq.bound : ℝ))
          (fun p q _ => ?_) (fun p z hz => ?_)
      · rw [eval_snocGates_last_const]
        have hq0 : lhsQ cR.toIneq q = 0 := by
          simp [lhsQ, cR, coloring_clause_toIneq_q_zero]
        linarith
      · rw [eval_snocGates_last_const]
        have hholds : cR.toIneq.Holds
            (Sum.elim p (Sum.elim (fun _ : Fin k × Fin n => false) z)) := by
          rw [Clause.holds_toIneq_iff, Clause.eval_relabel]
          have hcomp :
              Sum.elim p (Sum.elim (fun _ : Fin k × Fin n => false) z) ∘ Sum.map id Sum.inr =
              Sum.elim p z := by
            funext x; cases x <;> rfl
          rw [hcomp]
          exact (CNF.eval_eq_true_iff _ _).1 hz c hc
        have hlhs := lhs_split cR.toIneq p (fun _ : Fin k × Fin n => false) z
        have hq0 : lhsQ cR.toIneq (fun _ : Fin k × Fin n => false) = 0 := by
          simp [lhsQ, cR, coloring_clause_toIneq_q_zero]
        have hbd : (cR.toIneq.bound : ℝ) ≤
            (cR.toIneq.lhs (Sum.elim p (Sum.elim (fun _ : Fin k × Fin n => false) z)) : ℝ) :=
          Int.cast_le.2 hholds
        linarith
  | @nonneg ls _ v ih =>
    obtain ⟨g_prev, hinv_prev⟩ := ih
    refine pudlak_cons_step (Ineq.nonneg v) g_prev hinv_prev (.const 0)
      (fun p q _ => ?_) (fun p z _ => ?_)
    · rw [eval_snocGates_last_const, zero_add, Ineq.bound_nonneg, Int.cast_zero, lhsQ]
      refine Finset.sum_nonneg fun a _ => mul_nonneg ?_ (by split_ifs <;> norm_num)
      simp [Ineq.nonneg, Finsupp.single_apply]; split_ifs <;> norm_num
    · rw [eval_snocGates_last_const]
      refine add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg ?_ (by split_ifs <;> norm_num))
        (Finset.sum_nonneg fun b _ => mul_nonneg ?_ (by split_ifs <;> norm_num))
      · simp [Ineq.nonneg, Finsupp.single_apply]; split_ifs <;> norm_num
      · simp [Ineq.nonneg, Finsupp.single_apply]; split_ifs <;> norm_num
  | @leOne ls _ v ih =>
    obtain ⟨g_prev, hinv_prev⟩ := ih
    rcases v with j | (a | b)
    · refine pudlak_cons_step (Ineq.leOne (.inl j)) g_prev hinv_prev (.const (-1))
        (fun p q _ => ?_) (fun p z _ => ?_)
      · rw [eval_snocGates_last_const, Ineq.bound_leOne, Int.cast_neg, Int.cast_one]
        have hq0 : lhsQ (Ineq.leOne (.inl j) :
            Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r))) q = 0 := by
          simp [lhsQ, Ineq.leOne]
        linarith
      · rw [eval_snocGates_last_const]
        have hp_eq : lhsP (Ineq.leOne (.inl j) :
            Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r))) p =
            -(if p j then 1 else 0) := by
          rw [lhsP, Finset.sum_eq_single j]
          · cases p j <;> simp [Ineq.leOne]
          · intro j' _ hne
            have : (Sum.inl j : Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r)) ≠
                .inl j' := fun h => hne (Sum.inl.inj h).symm
            simp [Ineq.leOne, this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hz0 : lhsZ (Ineq.leOne (.inl j) :
            Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r))) z = 0 := by
          simp [lhsZ, Ineq.leOne]
        rw [hp_eq, hz0]
        cases p j <;> norm_num
    · refine pudlak_cons_step (Ineq.leOne (.inr (.inl a))) g_prev hinv_prev (.const 0)
        (fun p q _ => ?_) (fun p z _ => ?_)
      · rw [eval_snocGates_last_const, zero_add, Ineq.bound_leOne, Int.cast_neg, Int.cast_one]
        have hq_eq : lhsQ (Ineq.leOne (.inr (.inl a)) :
            Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r))) q =
            -(if q a then 1 else 0) := by
          rw [lhsQ, Finset.sum_eq_single a]
          · cases q a <;> simp [Ineq.leOne]
          · intro a' _ hne
            have : (Sum.inr (.inl a) : Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r)) ≠
                .inr (.inl a') := fun h => hne (Sum.inl.inj (Sum.inr.inj h)).symm
            simp [Ineq.leOne, this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hq_eq]
        cases q a <;> norm_num
      · rw [eval_snocGates_last_const]
        have hp0 : lhsP (Ineq.leOne (.inr (.inl a)) :
            Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r))) p = 0 := by
          simp [lhsP, Ineq.leOne]
        have hz0 : lhsZ (Ineq.leOne (.inr (.inl a)) :
            Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r))) z = 0 := by
          simp [lhsZ, Ineq.leOne]
        linarith
    · refine pudlak_cons_step (Ineq.leOne (.inr (.inr b))) g_prev hinv_prev (.const (-1))
        (fun p q _ => ?_) (fun p z _ => ?_)
      · rw [eval_snocGates_last_const, Ineq.bound_leOne, Int.cast_neg, Int.cast_one]
        have hq0 : lhsQ (Ineq.leOne (.inr (.inr b)) :
            Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r))) q = 0 := by
          simp [lhsQ, Ineq.leOne]
        linarith
      · rw [eval_snocGates_last_const]
        have hp0 : lhsP (Ineq.leOne (.inr (.inr b)) :
            Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r))) p = 0 := by
          simp [lhsP, Ineq.leOne]
        have hz_eq : lhsZ (Ineq.leOne (.inr (.inr b)) :
            Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r))) z =
            -(if z b then 1 else 0) := by
          rw [lhsZ, Finset.sum_eq_single b]
          · cases z b <;> simp [Ineq.leOne]
          · intro b' _ hne
            have : (Sum.inr (.inr b) : Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r)) ≠
                .inr (.inr b') := fun h => hne (Sum.inr.inj (Sum.inr.inj h)).symm
            simp [Ineq.leOne, this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hp0, hz_eq]
        cases z b <;> norm_num
  | @add ls I J _ hI hJ ih =>
    obtain ⟨g_prev, hinv_prev⟩ := ih
    obtain ⟨i₁, hi₁, hIeq⟩ := List.getElem_of_mem hI
    obtain ⟨i₂, hi₂, hJeq⟩ := List.getElem_of_mem hJ
    let w₁ : Fin ls.length := ⟨ls.length - 1 - i₁, by omega⟩
    let w₂ : Fin ls.length := ⟨ls.length - 1 - i₂, by omega⟩
    have hI_at : ls[ls.length - 1 - w₁.val]'(by omega) = I := by
      have : ls.length - 1 - w₁.val = i₁ := by dsimp [w₁]; omega
      simpa [this] using hIeq
    have hJ_at : ls[ls.length - 1 - w₂.val]'(by omega) = J := by
      have : ls.length - 1 - w₂.val = i₂ := by dsimp [w₂]; omega
      simpa [this] using hJeq
    have hinv1 := hinv_prev w₁
    have hinv2 := hinv_prev w₂
    rw [hI_at] at hinv1
    rw [hJ_at] at hinv2
    refine pudlak_cons_step (I + J) g_prev hinv_prev
      (.binary (fun a b => a + b) (fun _ _ _ _ ha hb => add_le_add ha hb) w₁ w₂)
      (fun p q hq => ?_) (fun p z hz => ?_)
    · rw [eval_snocGates_last_binary, Ineq.bound_add, Int.cast_add]
      have hQadd : lhsQ (I + J) q = lhsQ I q + lhsQ J q := by
        simp only [lhsQ, Ineq.coeff_add, Finsupp.add_apply, Int.cast_add, add_mul,
          Finset.sum_add_distrib]
      linarith [hinv1.1 p q hq, hinv2.1 p q hq]
    · rw [eval_snocGates_last_binary]
      have hPadd : lhsP (I + J) p = lhsP I p + lhsP J p := by
        simp only [lhsP, Ineq.coeff_add, Finsupp.add_apply, Int.cast_add, add_mul,
          Finset.sum_add_distrib]
      have hZadd : lhsZ (I + J) z = lhsZ I z + lhsZ J z := by
        simp only [lhsZ, Ineq.coeff_add, Finsupp.add_apply, Int.cast_add, add_mul,
          Finset.sum_add_distrib]
      linarith [hinv1.2 p z hz, hinv2.2 p z hz]
  | @smul ls I _ c hc hI ih =>
    obtain ⟨g_prev, hinv_prev⟩ := ih
    obtain ⟨i₁, hi₁, hIeq⟩ := List.getElem_of_mem hI
    let w₁ : Fin ls.length := ⟨ls.length - 1 - i₁, by omega⟩
    have hI_at : ls[ls.length - 1 - w₁.val]'(by omega) = I := by
      have : ls.length - 1 - w₁.val = i₁ := by dsimp [w₁]; omega
      simpa [this] using hIeq
    have hinv1 := hinv_prev w₁
    rw [hI_at] at hinv1
    refine pudlak_cons_step (c • I) g_prev hinv_prev
      (.binary (fun a _ => (c : ℝ) * a)
        (fun _ _ _ _ ha _ => mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg c)) w₁ w₁)
      (fun p q hq => ?_) (fun p z hz => ?_)
    · rw [eval_snocGates_last_binary, Ineq.bound_nsmul, nsmul_eq_mul, Int.cast_mul,
        Int.cast_natCast]
      have hQsmul : lhsQ (c • I) q = (c : ℝ) * lhsQ I q := by
        simp only [lhsQ, Ineq.coeff_nsmul, Finsupp.smul_apply, nsmul_eq_mul, Int.cast_mul,
          Int.cast_natCast, mul_assoc, ← Finset.mul_sum]
      rw [hQsmul, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hinv1.1 p q hq) (Nat.cast_nonneg c)
    · rw [eval_snocGates_last_binary]
      have hPsmul : lhsP (c • I) p = (c : ℝ) * lhsP I p := by
        simp only [lhsP, Ineq.coeff_nsmul, Finsupp.smul_apply, nsmul_eq_mul, Int.cast_mul,
          Int.cast_natCast, mul_assoc, ← Finset.mul_sum]
      have hZsmul : lhsZ (c • I) z = (c : ℝ) * lhsZ I z := by
        simp only [lhsZ, Ineq.coeff_nsmul, Finsupp.smul_apply, nsmul_eq_mul, Int.cast_mul,
          Int.cast_natCast, mul_assoc, ← Finset.mul_sum]
      rw [hPsmul, hZsmul, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hinv1.2 p z hz) (Nat.cast_nonneg c)
  | @div ls I _ c hc hdvd hI ih =>
    obtain ⟨g_prev, hinv_prev⟩ := ih
    obtain ⟨i₁, hi₁, hIeq⟩ := List.getElem_of_mem hI
    let w₁ : Fin ls.length := ⟨ls.length - 1 - i₁, by omega⟩
    have hI_at : ls[ls.length - 1 - w₁.val]'(by omega) = I := by
      have : ls.length - 1 - w₁.val = i₁ := by dsimp [w₁]; omega
      simpa [this] using hIeq
    have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc
    have hinv1 := hinv_prev w₁
    rw [hI_at] at hinv1
    refine pudlak_cons_step (I.div c) g_prev hinv_prev
      (.binary (fun a _ => (⌈a / (c : ℝ)⌉ : ℝ))
        (fun _ _ _ _ ha _ => Int.cast_le.2 (Int.ceil_mono (div_le_div_of_nonneg_right ha hcR.le)))
        w₁ w₁)
      (fun p q hq => ?_) (fun p z hz => ?_)
    · rw [eval_snocGates_last_binary]
      set Qint : ℤ := ∑ a : Fin k × Fin n, (I.div c).coeff (.inr (.inl a)) * (q a).toInt
      have hQ_eq : lhsQ (I.div c) q = (Qint : ℝ) := by
        simp only [lhsQ, Qint, Int.cast_sum, Int.cast_mul]
        refine Finset.sum_congr rfl fun a _ => by cases q a <;> simp
      have hQ_mul : lhsQ I q = (c : ℝ) * (Qint : ℝ) := by
        rw [← hQ_eq, lhsQ, lhsQ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc]
        congr 1
        have hd := Int.mul_ediv_cancel' (hdvd (.inr (.inl a)))
        exact_mod_cast hd.symm
      rw [hQ_eq]
      suffices hZ : (I.div c).bound ≤
          ⌈(MonotoneRealCircuit.mk ls.length g_prev w₁).eval p / (c : ℝ)⌉ + Qint by
        exact_mod_cast hZ
      rw [Ineq.bound_div_le_iff hc]
      have h1 := hinv1.1 p q hq
      rw [hQ_mul] at h1
      have hceil := Int.le_ceil ((MonotoneRealCircuit.mk ls.length g_prev w₁).eval p / (c : ℝ))
      have h2 : (I.bound : ℝ) ≤
          (c : ℝ) * ((⌈(MonotoneRealCircuit.mk ls.length g_prev w₁).eval p / (c : ℝ)⌉ : ℝ) +
            (Qint : ℝ)) := by
        have hm : (MonotoneRealCircuit.mk ls.length g_prev w₁).eval p ≤
            (c : ℝ) * (⌈(MonotoneRealCircuit.mk ls.length g_prev w₁).eval p / (c : ℝ)⌉ : ℝ) := by
          have := mul_le_mul_of_nonneg_left hceil hcR.le
          rwa [mul_div_cancel₀ _ hcR.ne'] at this
        linarith
      exact_mod_cast h2
    · rw [eval_snocGates_last_binary]
      set Zint : ℤ := (∑ j : Fin (edgeCount n), (I.div c).coeff (.inl j) * (p j).toInt) +
          ∑ b : Fin n × Fin r, (I.div c).coeff (.inr (.inr b)) * (z b).toInt
      have hZ_eq : lhsP (I.div c) p + lhsZ (I.div c) z = (Zint : ℝ) := by
        simp only [lhsP, lhsZ, Zint, Int.cast_add, Int.cast_sum, Int.cast_mul]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => by cases p j <;> simp
        · refine Finset.sum_congr rfl fun b _ => by cases z b <;> simp
      have hZ_mul : lhsP I p + lhsZ I z = (c : ℝ) * (Zint : ℝ) := by
        rw [← hZ_eq, mul_add, lhsP, lhsP, lhsZ, lhsZ, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_assoc]
          congr 1
          have hd := Int.mul_ediv_cancel' (hdvd (.inl j))
          exact_mod_cast hd.symm
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [← mul_assoc]
          congr 1
          have hd := Int.mul_ediv_cancel' (hdvd (.inr (.inr b)))
          exact_mod_cast hd.symm
      rw [hZ_eq]
      suffices hZ : ⌈(MonotoneRealCircuit.mk ls.length g_prev w₁).eval p / (c : ℝ)⌉ ≤ Zint by
        exact_mod_cast hZ
      rw [Int.ceil_le]
      have h2 := hinv1.2 p z hz
      rw [hZ_mul] at h2
      exact (div_le_iff₀' hcR).2 h2

/-- Feasible monotone real circuit interpolation: any unrestricted Cutting Planes
refutation of `CNF.cliqueColoring n k r` of size `s` yields a monotone real circuit of size at
most `s` separating `k`-cliques from `r`-colorable graphs. -/
theorem pudlak_monotoneReal_interpolation {n k r s : ℕ}
    (h : CuttingPlanes.RefutableInSize (CNF.cliqueColoring n k r).toIneqs s) :
    ∃ C : MonotoneRealCircuit (edgeCount n),
      C.size ≤ s ∧ RealSeparates n k r C.eval := by
  obtain ⟨ls, hproof, hcontra, hlen⟩ := h
  obtain ⟨gates, hinv⟩ := pudlak_interpolation_proof hproof
  obtain ⟨i, hi, hIeq⟩ := List.getElem_of_mem hcontra
  let out : Fin ls.length := ⟨ls.length - 1 - i, by omega⟩
  have hout_eq : ls[ls.length - 1 - out.val]'(by omega) = Ineq.contra := by
    have : ls.length - 1 - out.val = i := by dsimp [out]; omega
    simpa [this] using hIeq
  refine ⟨⟨ls.length, gates, out⟩, hlen, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨q, hq⟩ := (CNF.exists_eval_clique_iff x).2 hx
    have hA := (hinv out).1 x q hq
    rw [hout_eq] at hA
    have hq0 : lhsQ (Ineq.contra :
        Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r))) q = 0 := by
      simp [lhsQ]
    simp only [Ineq.bound_contra, Int.cast_one, hq0, add_zero] at hA
    exact hA
  · obtain ⟨z, hz⟩ := (CNF.exists_eval_coloring_iff x).2 hx
    have hB := (hinv out).2 x z hz
    rw [hout_eq] at hB
    have hp0 : lhsP (Ineq.contra :
        Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r))) x = 0 := by
      simp [lhsP]
    have hz0 : lhsZ (Ineq.contra :
        Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r))) z = 0 := by
      simp [lhsZ]
    linarith


/-- Unrestricted Cutting Planes exponential lower bound: for `l ≥ 2` and `n`
satisfying the explicit polynomial-in-`l` threshold, every unrestricted Cutting Planes refutation
of `CNF.cliqueColoring n (4 * l^2 + 1) (4 * l^2)` has size strictly greater than `2 ^ l`. -/
theorem cuttingPlanes_cliqueColoring_lb {n l s : ℕ} (hl : 2 ≤ l)
    (hn : 2 * (l + 1) ^ 2 * (l * (Nat.log 2 (n + 1) + 2) + 1) ^ 2 * l ^ 2 *
      (4 * l ^ 2 + 1) + l + 1 ≤ n)
    (h : CuttingPlanes.RefutableInSize
      (CNF.cliqueColoring n (4 * l ^ 2 + 1) (4 * l ^ 2)).toIneqs s) :
    2 ^ l < s := by
  obtain ⟨C, hCsize, hCsep⟩ := pudlak_monotoneReal_interpolation h
  exact (monotoneRealCircuit_clique_lb hl hn hCsep).trans_le hCsize


end CslibFrontier.Logic.PL.CuttingPlanes
