module

public import CslibFrontier.Computability.Complexity.Classes.Oracle.BoundedQuery
public import CslibFrontier.Computability.Complexity.Classes.BooleanHierarchy.Kadin
public import CslibFrontier.Computability.Complexity.Classes.DP
public import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Single-query `NP` oracle classes, `DP`, and two-to-one query collapse

This module relates bounded-query oracle classes to the difference hierarchy level `DP` and the
polynomial-time hierarchy `PH`:

* `CslibFrontier.Complexity.isPPTOn_pure_computableInPolyTime`: any deterministic function
  realized by a closed strict-PPT machine (`IsPPTOn ... (pure ∘ f)`) is deterministically
  computable in polynomial time (`ComputableInPolyTime`), obtained by replaying the machine on
  an all-`true` coin tape of clock length.
* `CslibFrontier.Complexity.PWithOracleQueries_one_subset_DP`: for any oracle language
  `A ∈ NP encBits` and injective instance encoding `enc`, `P^{A[1]} ⊆ DP`.
* `CslibFrontier.Complexity.coDP_subset_PWithOracleQueries_two`: `coDP ⊆ P^{SAT[2]}`.
* `CslibFrontier.Complexity.PH_eq_SigmaP_three_of_two_queries_subset_one`: if two queries to
  `SAT` collapse to one query to an `NP` oracle, then `coDP ⊆ DP` and hence `PH = Σ₃ᴾ`.
-/

public section

namespace CslibFrontier.Complexity

open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM Cslib.Logic.PL

/-- Any deterministic function realized by a closed strict-PPT machine (`IsPPTOn ... (pure ∘ f)`)
is deterministically computable in polynomial time (`ComputableInPolyTime`) by replaying the
machine on an all-`true` coin tape of clock length. -/
theorem isPPTOn_pure_computableInPolyTime {α β : Type}
    {input : α ↪ List Bool} {output : β ↪ List Bool} {f : α → β}
    (h : IsPPTOn input output (fun a => pure (f a))) :
    ComputableInPolyTime f input output := by
  obtain ⟨k, State, hfin, machine, c, d, hrun⟩ := h
  let poly : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  have hpoly_eval : ∀ n : ℕ, poly.eval n = c * (n + 1) ^ d := fun n => by
    simp [poly]
  have hcoins : ComputableInPolyTime
      (fun a : α => encUnary (c * ((input a).length + 1) ^ d)) input encBits := by
    have h1 : ComputableInPolyTime (fun a : α => poly.eval (input a).length) input encUnary :=
      (ComputableInPolyTime.unary_eval poly).comp (ComputableInPolyTime.encoding_length input)
    have h2 : ComputableInPolyTime (fun n : ℕ => encUnary n) encUnary encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have h3 := h2.comp h1
    simpa only [Function.comp_def, hpoly_eval] using h3
  have hin : ComputableInPolyTime (fun a : α => input a) input encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hreplay : ComputableInPolyTime
      (fun a : α => machine.runClosedCoins (encUnary (c * ((input a).length + 1) ^ d)) (input a))
      input encBits :=
    (Turing.MultiTapePTM.computableInPolyTime_runClosedCoins machine).comp (hcoins.prod hin)
  have heq : ∀ a : α,
      machine.runClosedCoins (encUnary (c * ((input a).length + 1) ^ d)) (input a) =
        output (f a) := by
    intro a
    have hmem := machine.runClosedCoins_mem_support
      (encUnary (c * ((input a).length + 1) ^ d)) (input a)
    have hlen : (encUnary (c * ((input a).length + 1) ^ d)).length =
        c * ((input a).length + 1) ^ d := by
      simp [encUnary_apply]
    rw [hlen, ← hrun a, ProbComp.eval_pure, PMF.pure_map, PMF.support_pure,
      Set.mem_singleton_iff] at hmem
    exact hmem
  exact hreplay.of_enc_eq fun a => (heq a).symm

/-- Extract the first oracle query word from a deterministic `WordQueryComp` via a stateful
handler `(recorded : Bool, word : List Bool)` that replies `[false]`. -/
private def firstQueryState (p : WordQueryComp Unit Bool) (st : Bool × List Bool) :
    Bool × (Bool × List Bool) :=
  (OracleComp.interpret (m := StateM (Bool × List Bool))
    (fun req => fun s => ([false], (true, if s.1 then s.2 else req.2))) p).run st

private theorem firstQueryState_eq_of_true (p : WordQueryComp Unit Bool) (w : List Bool) :
    (firstQueryState p (true, w)).2 = (true, w) := by
  induction p using PFunctor.FreeM.induction with
  | pure a => rfl
  | lift_bind q f ih => exact ih [false]

private theorem firstQueryState_none_iff (p : WordQueryComp Unit Bool) :
    (firstQueryState p (false, [])).2.1 = false →
    ∀ (ans : Unit × List Bool → List Bool),
      OracleComp.queriesWith ans p = [] ∧
      OracleComp.interpret (m := Id) ans p = (firstQueryState p (false, [])).1 := by
  induction p using PFunctor.FreeM.induction with
  | pure a =>
    intro _ ans
    exact ⟨rfl, rfl⟩
  | lift_bind q f ih =>
    intro hfalse ans
    have htrue : (firstQueryState (f [false]) (true, q.2)).2 = (true, q.2) :=
      firstQueryState_eq_of_true (f [false]) q.2
    change (firstQueryState (f [false]) (true, q.2)).2.1 = false at hfalse
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse

private theorem firstQueryState_some_head (p : WordQueryComp Unit Bool)
    (h : (firstQueryState p (false, [])).2.1 = true)
    (ans : Unit × List Bool → List Bool) :
    ∃ rest, OracleComp.queriesWith ans p = ((), (firstQueryState p (false, [])).2.2) :: rest := by
  cases p with
  | pure a => simp [firstQueryState] at h
  | liftBind q f =>
    have htrue : (firstQueryState (f [false]) (true, q.2)).2 = (true, q.2) :=
      firstQueryState_eq_of_true (f [false]) q.2
    have hw : (firstQueryState (.liftBind q f) (false, [])).2.2 = q.2 := by
      change (firstQueryState (f [false]) (true, q.2)).2.2 = q.2
      rw [htrue]
    rcases q with ⟨⟨⟩, w⟩
    refine ⟨OracleComp.queriesWith ans (f (ans ((), w))), ?_⟩
    rw [hw]
    rfl

private theorem run_interpret_wordQuery_eq_pure {β State : Type}
    (p : WordQueryComp Unit β) (handler : Unit × List Bool → State → List Bool × State)
    (st : State) :
    ProbComp.eval
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
          (fun req s => pure (handler req s)))
        (OracleComp.interpret ProbOracleComp.query p)).run st) =
    ProbComp.eval (pure ((OracleComp.interpret (m := StateM State)
      (fun req s => handler req s) p).run st)) := by
  induction p using PFunctor.FreeM.induction generalizing st with
  | pure a => rfl
  | lift_bind q f ih =>
    change ProbComp.eval
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
          (fun req s => pure (handler req s)))
        (OracleComp.interpret ProbOracleComp.query (f (handler q st).1))).run (handler q st).2) = _
    exact ih (handler q st).1 (handler q st).2

private theorem run_memoryless_wordQuery_eq_pure {β : Type}
    (p : WordQueryComp Unit β) (ans : Unit × List Bool → List Bool) :
    ProbComp.eval
      ((OracleComp.interpret ProbOracleComp.query p).run (fun req => pure (ans req))) =
    ProbComp.eval (pure (OracleComp.interpret (m := Id) ans p)) := by
  induction p using PFunctor.FreeM.induction with
  | pure a => rfl
  | lift_bind q f ih =>
    change ProbComp.eval
      ((OracleComp.interpret ProbOracleComp.query (f (ans q))).run (fun req => pure (ans req))) = _
    exact ih (ans q)

/-- For every oracle language `A ∈ NP encBits` and every injective instance encoding `enc`, any
language decided in polynomial time with at most one query to `A` lies in `DP enc`. -/
theorem PWithOracleQueries_one_subset_DP {α : Type} {A : Set (List Bool)}
    (hA : A ∈ NP encBits) (enc : α ↪ List Bool) :
    PWithOracleQueries A (fun _ => 1) enc ⊆ DP enc := by
  intro L hL
  obtain ⟨f, ⟨program, hprogram, hspec⟩, hLf⟩ := hL
  let outFalse : α → Bool := fun a => OracleComp.interpret (m := Id) (fun _ => [false]) (program a)
  let outTrue : α → Bool := fun a => OracleComp.interpret (m := Id) (fun _ => [true]) (program a)
  have houtFalse_ppt : IsPPTOn enc encBool (fun a => pure (outFalse a)) := by
    have h1 := hprogram.isPPTOn_run (operationEncoding := encFinEnum Unit)
      (oracle := fun (_ : α) _ => pure [false]) .id'
      (ComputableInPolyTime.const [false]).isPPTOn
    exact h1.congr fun a => run_memoryless_wordQuery_eq_pure (program a) (fun _ => [false])
  have houtTrue_ppt : IsPPTOn enc encBool (fun a => pure (outTrue a)) := by
    have h1 := hprogram.isPPTOn_run (operationEncoding := encFinEnum Unit)
      (oracle := fun (_ : α) _ => pure [true]) .id'
      (ComputableInPolyTime.const [true]).isPPTOn
    exact h1.congr fun a => run_memoryless_wordQuery_eq_pure (program a) (fun _ => [true])
  have houtFalse_pt : ComputableInPolyTime outFalse enc encBool :=
    isPPTOn_pure_computableInPolyTime houtFalse_ppt
  have houtTrue_pt : ComputableInPolyTime outTrue enc encBool :=
    isPPTOn_pure_computableInPolyTime houtTrue_ppt
  let stepFn : α × (Unit × List Bool) × (Bool × List Bool) → List Bool × (Bool × List Bool) :=
    fun ⟨_, req, st⟩ => ([false], (true, if st.1 then st.2 else req.2))
  have hstep_pt : ComputableInPolyTime stepFn
      (encHandlerCall enc (encFinEnum Unit) (encPair encBool encBits))
      (encPair encBits (encPair encBool encBits)) := by
    dsimp only [stepFn, encHandlerCall]
    refine (ComputableInPolyTime.const [false]).prod ?_
    refine (ComputableInPolyTime.const true).prod ?_
    have hflag : ComputableInPolyTime
        (fun p : α × (Unit × List Bool) × (Bool × List Bool) => p.2.2.1)
        (encPair enc (encPair (encPair (encFinEnum Unit) encBits) (encPair encBool encBits)))
        encBool := by fun_prop
    have hst2 : ComputableInPolyTime
        (fun p : α × (Unit × List Bool) × (Bool × List Bool) => p.2.2.2)
        (encPair enc (encPair (encPair (encFinEnum Unit) encBits) (encPair encBool encBits)))
        encBits := by fun_prop
    have hreq2 : ComputableInPolyTime
        (fun p : α × (Unit × List Bool) × (Bool × List Bool) => p.2.1.2)
        (encPair enc (encPair (encPair (encFinEnum Unit) encBits) (encPair encBool encBits)))
        encBits := by fun_prop
    exact hflag.ite' hst2 hreq2
  have hgrowth : PolyBounded
      (fun pair : α × List Bool => (encPair enc encBits pair).length)
      (fun pair => pair.2.length + 10) := by
    refine PolyBounded.of_forall_le 10 1 fun ⟨a, w⟩ => ?_
    have hw : w.length ≤ (encPair enc encBits (a, w)).length := by
      simp only [encPair_apply, List.length_append, encBits_apply]
      omega
    simp only [pow_one]
    omega
  have hstate_ppt : IsPPTOn enc (encPair encBool (encPair encBool encBits))
      (fun a => pure (firstQueryState (program a) (false, []))) := by
    have h1 := hprogram.run_interpret_preprocess_of_bounded_growth
      (operationEncoding := encFinEnum Unit)
      (stateEncoding := encPair encBool encBits)
      (handler := fun a req st => pure (stepFn (a, req, st)))
      (prepare := id) (initial := fun _ => (false, []))
      (growth := fun _ w => w.length + 10)
      .id' hstep_pt.isPPTOn (ComputableInPolyTime.const (false, []))
      (fun _ _ => True) (fun _ => trivial) hgrowth
      (fun a req st _ res hres => by
        rw [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hres
        subst hres
        refine ⟨trivial, ?_⟩
        dsimp only [stepFn]
        cases hflag : st.1
        · simp [encPair_apply, encBool_apply, encBits_apply]
          omega
        · simp [encPair_apply, encBool_apply, encBits_apply])
    exact h1.congr fun a => run_interpret_wordQuery_eq_pure (program a)
      (fun req st => ([false], (true, if st.1 then st.2 else req.2))) (false, [])
  have hstate_pt : ComputableInPolyTime (fun a => firstQueryState (program a) (false, []))
      enc (encPair encBool (encPair encBool encBits)) :=
    isPPTOn_pure_computableInPolyTime hstate_ppt
  let hasQ : α → Bool := fun a => (firstQueryState (program a) (false, [])).2.1
  let qWord : α → List Bool := fun a => (firstQueryState (program a) (false, [])).2.2
  have hhasQ_pt : ComputableInPolyTime hasQ enc encBool :=
    (ComputableInPolyTime.fst encBool encBits).comp
      ((ComputableInPolyTime.snd encBool (encPair encBool encBits)).comp hstate_pt)
  have hqWord_pt : ComputableInPolyTime qWord enc encBits :=
    (ComputableInPolyTime.snd encBool encBits).comp
      ((ComputableInPolyTime.snd encBool (encPair encBool encBits)).comp hstate_pt)
  have hf_char : ∀ a : α,
      (hasQ a = false → f a = outFalse a) ∧
      (hasQ a = true → (qWord a ∈ A → f a = outTrue a) ∧ (qWord a ∉ A → f a = outFalse a)) := by
    intro a
    obtain ⟨heval, hqlen⟩ := hspec a
    constructor
    · intro hno
      have h0 := firstQueryState_none_iff (program a) hno
      have hA_eq := (h0 (languageOracle A)).2
      have hF_eq := (h0 (fun _ => [false])).2
      rw [← heval, hA_eq, ← hF_eq]
    · intro hyes
      obtain ⟨rest, hhead⟩ := firstQueryState_some_head (program a) hyes (languageOracle A)
      have hrest : rest = [] := by
        rw [hhead] at hqlen
        cases rest with
        | nil => rfl
        | cons _ _ => simp at hqlen
      rw [hrest] at hhead
      constructor
      · intro hmem
        have hcongr := OracleComp.interpret_id_congr (languageOracle A) (fun _ => [true])
          (program a) (fun q hq => by
            classical
            rw [hhead, List.mem_singleton] at hq
            subst hq
            rw [languageOracle_apply]
            exact congrArg (fun b => [b]) (decide_eq_true hmem).symm)
        rw [← heval, ← hcongr.1]
      · intro hnmem
        have hcongr := OracleComp.interpret_id_congr (languageOracle A) (fun _ => [false])
          (program a) (fun q hq => by
            classical
            rw [hhead, List.mem_singleton] at hq
            subst hq
            rw [languageOracle_apply]
            exact congrArg (fun b => [b]) (decide_eq_false hnmem).symm)
        rw [← heval, ← hcongr.1]
  let c₁ : α → Bool := fun a => hasQ a && outTrue a && !outFalse a
  let c₂ : α → Bool := fun a => hasQ a && !outTrue a && outFalse a
  let c₃ : α → Bool := fun a => (!hasQ a && outFalse a) || (hasQ a && outTrue a && outFalse a)
  have hc₁ : ComputableInPolyTime c₁ enc encBool := by dsimp only [c₁]; fun_prop
  have hc₂ : ComputableInPolyTime c₂ enc encBool := by dsimp only [c₂]; fun_prop
  have hc₃ : ComputableInPolyTime c₃ enc encBool := by dsimp only [c₃]; fun_prop
  have hpreA : qWord ⁻¹' A ∈ NP enc :=
    PolyTimeReducible.mem_NP ⟨qWord, hqWord_pt, fun _ => Iff.rfl⟩ hA
  let B₁ : Set α := ({a | c₁ a = true} ∩ qWord ⁻¹' A) ∪ {a | c₂ a = true} ∪ {a | c₃ a = true}
  let B₂ : Set α := {a | c₂ a = true} ∩ qWord ⁻¹' A
  have hB₁ : B₁ ∈ NP enc :=
    union_mem_NP
      (union_mem_NP
        (mem_NP_of_guard hc₁ hpreA fun _ => Iff.rfl)
        (P_subset_NP ⟨c₂, hc₂, fun _ => Iff.rfl⟩))
      (P_subset_NP ⟨c₃, hc₃, fun _ => Iff.rfl⟩)
  have hB₂ : B₂ ∈ NP enc := mem_NP_of_guard hc₂ hpreA fun _ => Iff.rfl
  refine mem_DP_iff_diff.mpr ⟨B₁, hB₁, B₂, hB₂, ?_⟩
  ext a
  rw [hLf a]
  rcases hf_char a with ⟨hF0, hT0⟩
  simp only [Set.mem_sdiff, B₁, B₂, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_preimage, c₁, c₂, c₃]
  cases hq : hasQ a <;> cases ht : outTrue a <;> cases hf : outFalse a
  · simp [hF0 hq, hf]
  · simp [hF0 hq, hf]
  · simp [hF0 hq, hf]
  · simp [hF0 hq, hf]
  · by_cases hmem : qWord a ∈ A
    · simp [(hT0 hq).1 hmem, ht, hmem]
    · simp [(hT0 hq).2 hmem, hf, hmem]
  · by_cases hmem : qWord a ∈ A
    · simp [(hT0 hq).1 hmem, ht, hmem]
    · simp [(hT0 hq).2 hmem, hf, hmem]
  · by_cases hmem : qWord a ∈ A
    · simp [(hT0 hq).1 hmem, ht, hmem]
    · simp [(hT0 hq).2 hmem, hf, hmem]
  · by_cases hmem : qWord a ∈ A
    · simp [(hT0 hq).1 hmem, ht, hmem]
    · simp [(hT0 hq).2 hmem, hf, hmem]

/-- Every language in `coDP enc` is decided in polynomial time with at most two queries to
`encCNF '' SAT`. -/
theorem coDP_subset_PWithOracleQueries_two {α : Type} (enc : α ↪ List Bool) :
    coDP enc ⊆ PWithOracleQueries (encCNF '' SAT) (fun _ => 2) enc := by
  intro L hL
  obtain ⟨B, hB, C, hC, rfl⟩ := mem_coDP_iff_union.mp hL
  obtain ⟨f₁, hf₁, hf₁B⟩ := CookLevin.SAT_npHard enc B hB
  obtain ⟨f₂, hf₂, hf₂C⟩ := CookLevin.SAT_npHard enc Cᶜ hC
  have hencCNF : ComputableInPolyTime (fun φ : CNF ℕ => encCNF φ) encCNF encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  let q₁ : α → List Bool := fun a => encCNF (f₁ a)
  let q₂ : α → List Bool := fun a => encCNF (f₂ a)
  have hq₁ : ComputableInPolyTime q₁ enc encBits := hencCNF.comp hf₁
  have hq₂ : ComputableInPolyTime q₂ enc encBits := hencCNF.comp hf₂
  let prog : α → WordQueryComp Unit Bool := fun a =>
    queryBit (q₁ a) >>= fun b₁ =>
      (fun b₂ => b₁ || !b₂) <$> queryBit (q₂ a)
  have hprog_ppt : IsOraclePPTOn enc encBool
      (fun a => OracleComp.interpret ProbOracleComp.query (prog a)) := by
    have h1 : IsOraclePPTOn enc encBool
        (fun a => OracleComp.interpret ProbOracleComp.query (queryBit (q₁ a))) :=
      isOraclePPTOn_queryBit hq₁
    have h2 : IsOraclePPTOn (encPair enc encBool) encBool
        (fun p => OracleComp.interpret ProbOracleComp.query
          ((fun b₂ => p.2 || !b₂) <$> queryBit (q₂ p.1))) := by
      have hq2' : ComputableInPolyTime (fun p : α × Bool => q₂ p.1) (encPair enc encBool) encBits :=
        hq₂.comp (ComputableInPolyTime.fst enc encBool)
      have hb : IsOraclePPTOn (encPair enc encBool) encBool
          (fun p => OracleComp.interpret ProbOracleComp.query (queryBit (q₂ p.1))) :=
        isOraclePPTOn_queryBit hq2'
      simpa only [OracleComp.interpret_map] using
        hb.map_with (f := fun p b₂ => p.2 || !b₂) (by fun_prop)
    have hbind := h1.bind_with
      (second := fun a b₁ => OracleComp.interpret ProbOracleComp.query
        ((fun b₂ => b₁ || !b₂) <$> queryBit (q₂ a))) h2
    simpa only [prog, OracleComp.interpret_bind] using hbind
  classical
  refine ⟨fun a => decide (q₁ a ∈ encCNF '' SAT) || !decide (q₂ a ∈ encCNF '' SAT),
    ⟨prog, hprog_ppt, fun a => ⟨?_, ?_⟩⟩, fun a => ?_⟩
  · simp only [prog, OracleComp.interpret_bind, OracleComp.interpret_map, interpret_queryBit]
    rfl
  · simp only [prog, OracleComp.queriesWith_bind, OracleComp.queriesWith_map,
      queriesWith_queryBit, List.length_append, List.length_singleton]
    omega
  · have h1 : q₁ a ∈ encCNF '' SAT ↔ a ∈ B := by
      rw [hf₁B a]
      exact ⟨fun ⟨_, hs, he⟩ => encCNF.injective he ▸ hs, fun hs => ⟨f₁ a, hs, rfl⟩⟩
    have h2 : q₂ a ∈ encCNF '' SAT ↔ a ∈ Cᶜ := by
      rw [hf₂C a]
      exact ⟨fun ⟨_, hs, he⟩ => encCNF.injective he ▸ hs, fun hs => ⟨f₂ a, hs, rfl⟩⟩
    simp only [Set.mem_union, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, h1, h2, Set.mem_compl_iff, not_not]

/-- If two queries to `SAT` collapse to one query to an `NP` oracle, then `coDP ⊆ DP` and the
polynomial-time hierarchy collapses to its third level `Σ₃ᴾ`. -/
theorem PH_eq_SigmaP_three_of_two_queries_subset_one
    (hcollapse : PWithOracleQueries (encCNF '' SAT) (fun _ => 2) encBits ⊆
      ⋃ A ∈ NP encBits, PWithOracleQueries A (fun _ => 1) encBits)
    {α : Type} (enc : α ↪ List Bool) :
    PH enc = SigmaP 3 enc := by
  have hcoDP_sub_DP : coDP encBits ⊆ DP encBits := by
    intro L hL
    have h2 : L ∈ PWithOracleQueries (encCNF '' SAT) (fun _ => 2) encBits :=
      coDP_subset_PWithOracleQueries_two encBits hL
    obtain ⟨A, hA, h1⟩ := Set.mem_iUnion₂.mp (hcollapse h2)
    exact PWithOracleQueries_one_subset_DP hA encBits h1
  exact PH_eq_SigmaP_three_of_coDP_subset_DP hcoDP_sub_DP

end CslibFrontier.Complexity
