/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BoundedQuery
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Metric
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.Oracle.Support

/-!
# Function Oracles, Substitution, and Single-Query Metric Reductions

This module defines polynomial-time deterministic computation with word-valued function oracles
(unbounded and query-bounded), proves general open-oracle substitution for arbitrary output
encodings, and characterizes single-query function-oracle computations as metric reductions.

## Main definitions

* `CslibFrontier.Complexity.functionOracle`: word-valued oracle handler for `f : List Bool → β`.
* `CslibFrontier.Complexity.PolyBoundedLength`: polynomial bound on encoded output lengths.
* `CslibFrontier.Complexity.ComputableInPolyTimeWithFuncOracle`: polynomial-time computation
  relative to a function oracle.
* `CslibFrontier.Complexity.ComputableInPolyTimeWithFuncOracleQueries`: query-bounded version.

## Main results

* `CslibFrontier.Complexity.ComputableInPolyTimeWithFuncOracle.subst_funcOracle`,
  `CslibFrontier.Complexity.ComputableInPolyTimeWithFuncOracle.subst_oracle`: general oracle
  substitution for arbitrary output encodings.
* `CslibFrontier.Complexity.computableInPolyTimeWithFuncOracleQueries_one_iff_metricReducible`:
  one query to a polynomially length-bounded function oracle coincides with metric reducibility.
-/

public section

namespace CslibFrontier.Complexity

open Cslib Cslib.Complexity Cslib.Probability Turing Turing.MultiTapeTM

variable {Operation α β γ δ : Type}

/-! ### Function oracles and bounded-query deterministic oracle computation -/

/-- The word-valued oracle handler answering every request `(op, w)` with the encoded value
`outF (f w)`. -/
@[expose] def functionOracle (outF : β ↪ List Bool) (f : List Bool → β)
    (q : Operation × List Bool) : List Bool :=
  outF (f q.2)

/-- A function `f : List Bool → β` has polynomially bounded encoded output length under `outF`. -/
@[expose] def PolyBoundedLength (outF : β ↪ List Bool) (f : List Bool → β) : Prop :=
  ∃ p : Polynomial ℕ, ∀ w : List Bool, (outF (f w)).length ≤ p.eval w.length

/-- `g` is computable in polynomial time relative to the function oracle `f` (encoded by `outF`). -/
@[expose] def ComputableInPolyTimeWithFuncOracle (outF : β ↪ List Bool) (f : List Bool → β)
    (g : α → γ) (input : α ↪ List Bool) (output : γ ↪ List Bool) : Prop :=
  ∃ program : α → WordQueryComp Unit γ,
    IsOraclePPTOn input output (fun a => OracleComp.interpret ProbOracleComp.query (program a)) ∧
      ∀ a, OracleComp.interpret (m := Id) (functionOracle outF f) (program a) = g a

/-- `g` is computable in polynomial time relative to the function oracle `f` using at most
`r (|input a|)` oracle queries on input `a`. -/
@[expose] def ComputableInPolyTimeWithFuncOracleQueries (outF : β ↪ List Bool) (f : List Bool → β)
    (r : ℕ → ℕ) (g : α → γ) (input : α ↪ List Bool) (output : γ ↪ List Bool) : Prop :=
  ∃ program : α → WordQueryComp Unit γ,
    IsOraclePPTOn input output (fun a => OracleComp.interpret ProbOracleComp.query (program a)) ∧
      ∀ a, OracleComp.interpret (m := Id) (functionOracle outF f) (program a) = g a ∧
        (OracleComp.queriesWith (functionOracle outF f) (program a)).length ≤ r (input a).length

theorem languageOracle_eq_functionOracle (A : Set (List Bool)) :
    (languageOracle (Operation := Operation) A) =
      functionOracle encBool (fun w => @decide (w ∈ A) (Classical.propDecidable _)) := by
  classical
  funext q
  simp [languageOracle, functionOracle, encBool_apply]

theorem computableInPolyTimeWithOracle_iff_funcOracle {A : Set (List Bool)} {g : α → γ}
    {input : α ↪ List Bool} {output : γ ↪ List Bool} :
    ComputableInPolyTimeWithOracle A g input output ↔
      ComputableInPolyTimeWithFuncOracle encBool
        (fun w => @decide (w ∈ A) (Classical.propDecidable _)) g input output := by
  simp only [ComputableInPolyTimeWithOracle, ComputableInPolyTimeWithFuncOracle,
    languageOracle_eq_functionOracle]

theorem computableInPolyTimeWithOracleQueries_iff_funcOracleQueries {A : Set (List Bool)}
    {r : ℕ → ℕ} {g : α → γ} {input : α ↪ List Bool} {output : γ ↪ List Bool} :
    ComputableInPolyTimeWithOracleQueries A r g input output ↔
      ComputableInPolyTimeWithFuncOracleQueries encBool
        (fun w => @decide (w ∈ A) (Classical.propDecidable _)) r g input output := by
  simp only [ComputableInPolyTimeWithOracleQueries, ComputableInPolyTimeWithFuncOracleQueries,
    languageOracle_eq_functionOracle]

theorem polyBoundedLength_of_computableInPolyTime {outF : β ↪ List Bool} {f : List Bool → β}
    (hf : ComputableInPolyTime f encBits outF) : PolyBoundedLength outF f :=
  hf.polyBounded_length.exists_polynomial

theorem polyBoundedLength_of_computableInPolyTimeWithOracle {A : Set (List Bool)}
    {outF : β ↪ List Bool} {f : List Bool → β}
    (hf : ComputableInPolyTimeWithOracle A f encBits outF) : PolyBoundedLength outF f :=
  hf.polyBounded_length.exists_polynomial

theorem polyBoundedLength_bool (f : List Bool → Bool) : PolyBoundedLength encBool f :=
  ⟨1, fun w => by simp [encBool_apply]⟩

/-! ### Closure properties for function-oracle computations -/

namespace ComputableInPolyTimeWithFuncOracle

variable {outF : β ↪ List Bool} {f : List Bool → β}
  {input : α ↪ List Bool} {middle : γ ↪ List Bool} {output : δ ↪ List Bool}

theorem of_polyTime {g : α → γ} (hg : ComputableInPolyTime g input middle) :
    ComputableInPolyTimeWithFuncOracle outF f g input middle :=
  ⟨fun a => pure (g a), hg.isOraclePPTOn, fun _ => rfl⟩

theorem preprocess {g : γ → δ} {h : α → γ}
    (hg : ComputableInPolyTimeWithFuncOracle outF f g middle output)
    (hh : ComputableInPolyTime h input middle) :
    ComputableInPolyTimeWithFuncOracle outF f (fun a => g (h a)) input output :=
  let ⟨prog, hprog, heq⟩ := hg
  ⟨fun a => prog (h a), hprog.preprocess hh, fun a => heq (h a)⟩

theorem map {g : α → γ} {h : γ → δ}
    (hg : ComputableInPolyTimeWithFuncOracle outF f g input middle)
    (hh : ComputableInPolyTime h middle output) :
    ComputableInPolyTimeWithFuncOracle outF f (fun a => h (g a)) input output := by
  obtain ⟨prog, hprog, heq⟩ := hg
  refine ⟨fun a => h <$> prog a, ?_, fun a => ?_⟩
  · simpa only [OracleComp.interpret_map] using hprog.map hh
  · rw [OracleComp.interpret_map, heq a]; rfl

theorem map_with {g : α → γ} {h : α → γ → δ}
    (hg : ComputableInPolyTimeWithFuncOracle outF f g input middle)
    (hh : ComputableInPolyTime (fun p : α × γ => h p.1 p.2) (encPair input middle) output) :
    ComputableInPolyTimeWithFuncOracle outF f (fun a => h a (g a)) input output := by
  obtain ⟨prog, hprog, heq⟩ := hg
  refine ⟨fun a => h a <$> prog a, ?_, fun a => ?_⟩
  · simpa only [OracleComp.interpret_map] using hprog.map_with hh
  · rw [OracleComp.interpret_map, heq a]; rfl

theorem prod {g₁ : α → γ} {g₂ : α → δ}
    (h₁ : ComputableInPolyTimeWithFuncOracle outF f g₁ input middle)
    (h₂ : ComputableInPolyTimeWithFuncOracle outF f g₂ input output) :
    ComputableInPolyTimeWithFuncOracle outF f (fun a => (g₁ a, g₂ a)) input
      (encPair middle output) := by
  obtain ⟨p₁, hp₁, heq₁⟩ := h₁
  obtain ⟨p₂, hp₂, heq₂⟩ := h₂
  refine ⟨fun a => do let b ← p₁ a; (fun c => (b, c)) <$> p₂ a, ?_, fun a => ?_⟩
  · simp only [OracleComp.interpret_bind, OracleComp.interpret_map]
    exact hp₁.bind_with ((hp₂.preprocess (ComputableInPolyTime.fst input middle)).map_with
      (((ComputableInPolyTime.snd input middle).comp (.fst _ _)).prod (.snd _ _)))
  · simp only [OracleComp.interpret_bind, OracleComp.interpret_map, heq₁, heq₂]; rfl

theorem comp {g : γ → δ} {h : α → γ}
    (hg : ComputableInPolyTimeWithFuncOracle outF f g middle output)
    (hh : ComputableInPolyTimeWithFuncOracle outF f h input middle) :
    ComputableInPolyTimeWithFuncOracle outF f (fun a => g (h a)) input output := by
  obtain ⟨p₁, hp₁, heq₁⟩ := hh
  obtain ⟨p₂, hp₂, heq₂⟩ := hg
  refine ⟨fun a => p₁ a >>= p₂, ?_, fun a => ?_⟩
  · simpa only [OracleComp.interpret_bind] using hp₁.bind hp₂
  · simp only [OracleComp.interpret_bind, heq₁, heq₂]; rfl

theorem cond {c : α → Bool} {g₁ g₂ : α → γ}
    (hc : ComputableInPolyTime c input encBool)
    (h₁ : ComputableInPolyTimeWithFuncOracle outF f g₁ input middle)
    (h₂ : ComputableInPolyTimeWithFuncOracle outF f g₂ input middle) :
    ComputableInPolyTimeWithFuncOracle outF f (fun a => if c a then g₁ a else g₂ a)
      input middle := by
  obtain ⟨p₁, hp₁, heq₁⟩ := h₁
  obtain ⟨p₂, hp₂, heq₂⟩ := h₂
  refine ⟨fun a => if c a then p₁ a else p₂ a, ?_, fun a => ?_⟩
  · simpa only [apply_ite (OracleComp.interpret ProbOracleComp.query)] using
      IsOraclePPTOn.cond hc hp₁ hp₂
  · cases hc' : c a <;> simp [hc', heq₁, heq₂]

theorem polyBounded_length {g : α → γ}
    (hg : ComputableInPolyTimeWithFuncOracle outF f g input middle) :
    PolyBounded (fun a => (input a).length) (fun a => (middle (g a)).length) := by
  obtain ⟨prog, hcert, hprog⟩ := hg
  obtain ⟨c, d, hbound⟩ := hcert.length_le
  refine PolyBounded.of_forall_le c d fun a => ?_
  have h := hbound a Unit (fun q s => PMF.pure (functionOracle outF f q, s)) () ()
    (OracleComp.interpret (m := Id) (functionOracle outF f) (prog a))
  rw [ProbOracleComp.runWith_eq_run_interpret] at h
  have hdet :
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
          (fun q s => PMF.pure (functionOracle outF f q, s)))
        (OracleComp.interpret ProbOracleComp.query (prog a))).run () =
      PMF.pure (OracleComp.interpret (m := Id) (functionOracle outF f) (prog a), ()) := by
    rw [OracleComp.interpret_interpret]
    simp only [ProbOracleComp.interpret_query]
    have key : ∀ (p : WordQueryComp Unit γ) (s : Unit),
        (OracleComp.interpret (m := StateT Unit PMF)
          (fun q s => PMF.pure (functionOracle outF f q, s)) p).run s =
        PMF.pure (OracleComp.interpret (m := Id) (functionOracle outF f) p, s) := by
      intro p
      induction p using PFunctor.FreeM.induction with
      | pure b => intro s; rfl
      | lift_bind q cont ih =>
        intro s
        rw [show (PFunctor.FreeM.lift q).bind cont = OracleComp.query q >>= cont from rfl,
          OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
          Probability.PMF.monad_bind_eq_bind, OracleComp.interpret_bind,
          OracleComp.interpret_query]
        exact (PMF.pure_bind _ _).trans (ih _ _)
    exact key (prog a) ()
  rw [hdet] at h
  simpa only [hprog a] using h (by simp)

end ComputableInPolyTimeWithFuncOracle

namespace ComputableInPolyTimeWithFuncOracleQueries

variable {outF : β ↪ List Bool} {f : List Bool → β} {r r' : ℕ → ℕ}
  {input : α ↪ List Bool} {middle : γ ↪ List Bool} {output : δ ↪ List Bool}

theorem computableInPolyTimeWithFuncOracle {g : α → γ}
    (h : ComputableInPolyTimeWithFuncOracleQueries outF f r g input middle) :
    ComputableInPolyTimeWithFuncOracle outF f g input middle :=
  let ⟨prog, hprog, heq⟩ := h
  ⟨prog, hprog, fun a => (heq a).1⟩

theorem mono {g : α → γ}
    (h : ComputableInPolyTimeWithFuncOracleQueries outF f r g input middle)
    (hr : ∀ n, r n ≤ r' n) :
    ComputableInPolyTimeWithFuncOracleQueries outF f r' g input middle :=
  let ⟨prog, hprog, heq⟩ := h
  ⟨prog, hprog, fun a => ⟨(heq a).1, (heq a).2.trans (hr _)⟩⟩

theorem of_polyTime {g : α → γ} (hg : ComputableInPolyTime g input middle) :
    ComputableInPolyTimeWithFuncOracleQueries outF f r g input middle :=
  ⟨fun a => pure (g a), hg.isOraclePPTOn, fun _ => ⟨rfl, by simp⟩⟩

theorem map {g : α → γ} {h : γ → δ}
    (hg : ComputableInPolyTimeWithFuncOracleQueries outF f r g input middle)
    (hh : ComputableInPolyTime h middle output) :
    ComputableInPolyTimeWithFuncOracleQueries outF f r (fun a => h (g a)) input output := by
  obtain ⟨prog, hprog, heq⟩ := hg
  refine ⟨fun a => h <$> prog a, ?_, fun a => ⟨?_, ?_⟩⟩
  · simpa only [OracleComp.interpret_map] using hprog.map hh
  · rw [OracleComp.interpret_map, (heq a).1]; rfl
  · rw [OracleComp.queriesWith_map]; exact (heq a).2

theorem map_with {g : α → γ} {h : α → γ → δ}
    (hg : ComputableInPolyTimeWithFuncOracleQueries outF f r g input middle)
    (hh : ComputableInPolyTime (fun p : α × γ => h p.1 p.2) (encPair input middle) output) :
    ComputableInPolyTimeWithFuncOracleQueries outF f r (fun a => h a (g a)) input output := by
  obtain ⟨prog, hprog, heq⟩ := hg
  refine ⟨fun a => h a <$> prog a, ?_, fun a => ⟨?_, ?_⟩⟩
  · simpa only [OracleComp.interpret_map] using hprog.map_with hh
  · rw [OracleComp.interpret_map, (heq a).1]; rfl
  · rw [OracleComp.queriesWith_map]; exact (heq a).2

theorem preprocess_const {k : ℕ} {g : γ → δ} {h : α → γ}
    (hg : ComputableInPolyTimeWithFuncOracleQueries outF f (fun _ => k) g middle output)
    (hh : ComputableInPolyTime h input middle) :
    ComputableInPolyTimeWithFuncOracleQueries outF f (fun _ => k) (fun a => g (h a))
      input output :=
  let ⟨prog, hprog, heq⟩ := hg
  ⟨fun a => prog (h a), hprog.preprocess hh, fun a => heq (h a)⟩

theorem cond {c : α → Bool} {g₁ g₂ : α → γ}
    (hc : ComputableInPolyTime c input encBool)
    (h₁ : ComputableInPolyTimeWithFuncOracleQueries outF f r g₁ input middle)
    (h₂ : ComputableInPolyTimeWithFuncOracleQueries outF f r g₂ input middle) :
    ComputableInPolyTimeWithFuncOracleQueries outF f r (fun a => if c a then g₁ a else g₂ a)
      input middle := by
  obtain ⟨p₁, hp₁, heq₁⟩ := h₁
  obtain ⟨p₂, hp₂, heq₂⟩ := h₂
  refine ⟨fun a => if c a then p₁ a else p₂ a, ?_, fun a => ?_⟩
  · simpa only [apply_ite (OracleComp.interpret ProbOracleComp.query)] using
      IsOraclePPTOn.cond hc hp₁ hp₂
  · cases hc' : c a <;> simp [hc', heq₁, heq₂]

end ComputableInPolyTimeWithFuncOracleQueries

/-! ### General open oracle substitution -/

/-- Every possible word output of a strict oracle PPT program has length bounded by its clock
polynomial. -/
private theorem support_length_le_of_isOraclePPTOn {α : Type} {input : α ↪ List Bool}
    {prog : α → WordOracleComp Unit (List Bool)}
    (h : IsOraclePPTOn input encBits prog) :
    ∃ c d : ℕ, ∀ a reply, reply ∈ OracleComp.support (prog a) →
      reply.length ≤ c * ((input a).length + 1) ^ d := by
  obtain ⟨c, d, hlen⟩ := h.length_le
  refine ⟨c, d, fun a reply hreply => ?_⟩
  obtain ⟨State, oracle, s, s', hmem⟩ :=
    (ProbOracleComp.mem_support_iff_exists (hne := fun _ => ⟨[]⟩)).mp hreply
  rw [← ProbOracleComp.runWith_eq_run_interpret] at hmem
  simpa only [encBits_apply] using hlen a State oracle s s' reply hmem

/-- Interpreting a deterministic word-query program by a strict oracle PPT handler produces a
strict oracle PPT program. -/
private theorem isOraclePPTOn_interpret_handler {α β : Type}
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {prog : α → WordQueryComp Unit β}
    {gProg : List Bool → WordQueryComp Unit (List Bool)}
    (hprog : IsOraclePPTOn input output
      (fun a => OracleComp.interpret ProbOracleComp.query (prog a)))
    (hg : IsOraclePPTOn encBits encBits
      (fun w => OracleComp.interpret ProbOracleComp.query (gProg w))) :
    IsOraclePPTOn input output
      (fun a => OracleComp.interpret ProbOracleComp.query
        (OracleComp.interpret (fun q : Unit × List Bool => gProg q.2) (prog a))) := by
  obtain ⟨c, d, hlen⟩ := support_length_le_of_isOraclePPTOn hg
  have hhandler : IsOraclePPTOn (encPair input (encPair (encFinEnum Unit) encBits)) encBits
      (fun pair : α × Unit × List Bool =>
        OracleComp.interpret ProbOracleComp.query (gProg pair.2.2)) :=
    hg.preprocess (by fun_prop)
  have hres : ComputableInPolyTime
      (fun pair : α × List Bool => c * (pair.2.length + 1) ^ d)
      (encPair input encBits) encUnary := by fun_prop
  have hsub := hprog.interpret_preprocess_open'
    (operationEncoding := encFinEnum Unit)
    (handler := fun (_ : α) (q : Unit × List Bool) =>
      OracleComp.interpret ProbOracleComp.query (gProg q.2))
    (prepare := id)
    (resources := fun _ w => c * (w.length + 1) ^ d)
    ComputableInPolyTime.id' hhandler hres (fun _ q reply hreply => hlen q.2 reply hreply)
  convert hsub using 2 with a
  simp only [id, OracleComp.interpret_interpret, ProbOracleComp.interpret_query]

/-- **General function-oracle substitution (function into function):** if `h ∈ FP^g` and `g ∈ FP^f`,
then `h ∈ FP^f`, for arbitrary output encodings. -/
theorem ComputableInPolyTimeWithFuncOracle.subst_funcOracle
    {outF : β ↪ List Bool} {outG : γ ↪ List Bool} {input : α ↪ List Bool}
    {output : δ ↪ List Bool} {f : List Bool → β} {g : List Bool → γ} {h : α → δ}
    (hh : ComputableInPolyTimeWithFuncOracle outG g h input output)
    (hg : ComputableInPolyTimeWithFuncOracle outF f g encBits outG) :
    ComputableInPolyTimeWithFuncOracle outF f h input output := by
  obtain ⟨gProg, hgCert, hgEq⟩ := hg
  obtain ⟨hProg, hhCert, hhEq⟩ := hh
  have hgEnc : IsOraclePPTOn encBits encBits
      (fun w => OracleComp.interpret ProbOracleComp.query (outG <$> gProg w)) := by
    have h' := IsOraclePPTOn.iff_encoded.mp hgCert
    simpa only [OracleComp.interpret_map] using h'
  refine ⟨fun a => OracleComp.interpret (fun q : Unit × List Bool => outG <$> gProg q.2) (hProg a),
    isOraclePPTOn_interpret_handler hhCert hgEnc, fun a => ?_⟩
  rw [OracleComp.interpret_interpret]
  have hfun : (fun q : Unit × List Bool =>
      OracleComp.interpret (m := Id) (functionOracle outF f) (outG <$> gProg q.2)) =
      functionOracle outG g := by
    funext q
    rw [OracleComp.interpret_map, hgEq q.2]
    rfl
  rw [hfun, hhEq a]

/-- **General function-oracle substitution (language into function):** if `h ∈ FP^g` and `g ∈ FP^A`,
then `h ∈ FP^A`, for arbitrary output encodings. -/
theorem ComputableInPolyTimeWithFuncOracle.subst_oracle
    {A : Set (List Bool)} {outG : γ ↪ List Bool} {input : α ↪ List Bool}
    {output : δ ↪ List Bool} {g : List Bool → γ} {h : α → δ}
    (hh : ComputableInPolyTimeWithFuncOracle outG g h input output)
    (hg : ComputableInPolyTimeWithOracle A g encBits outG) :
    ComputableInPolyTimeWithOracle A h input output :=
  computableInPolyTimeWithOracle_iff_funcOracle.mpr
    (hh.subst_funcOracle (computableInPolyTimeWithOracle_iff_funcOracle.mp hg))

/-- **General language-oracle substitution:** if `h ∈ FP^{O₁}` and `O₁ ∈ P^{O₂}`, then
`h ∈ FP^{O₂}`, for arbitrary output encodings. -/
theorem computableInPolyTimeWithOracle_subst_PWithOracle
    {O₁ O₂ : Set (List Bool)} {input : α ↪ List Bool} {output : γ ↪ List Bool} {h : α → γ}
    (hO₁ : O₁ ∈ PWithOracle O₂ encBits)
    (hh : ComputableInPolyTimeWithOracle O₁ h input output) :
    ComputableInPolyTimeWithOracle O₂ h input output := by
  classical
  obtain ⟨dec, hdec, hdec_iff⟩ := hO₁
  have hdec' : dec = fun w => decide (w ∈ O₁) := funext fun w =>
    Bool.eq_iff_iff.mpr ⟨fun h => decide_eq_true ((hdec_iff w).mpr h),
      fun h => (hdec_iff w).mp (of_decide_eq_true h)⟩
  rw [hdec'] at hdec
  exact (computableInPolyTimeWithOracle_iff_funcOracle.mp hh).subst_oracle hdec

/-- **Language oracle into function oracle:** if `A ∈ P^g` and `h ∈ FP^A`, then `h ∈ FP^g`. -/
theorem computableInPolyTimeWithOracle_subst_funcOracle
    {outG : β ↪ List Bool} {g : List Bool → β} {A : Set (List Bool)}
    {input : α ↪ List Bool} {output : γ ↪ List Bool} {h : α → γ}
    (hA : ComputableInPolyTimeWithFuncOracle outG g
      (fun w => @decide (w ∈ A) (Classical.propDecidable _)) encBits encBool)
    (hh : ComputableInPolyTimeWithOracle A h input output) :
    ComputableInPolyTimeWithFuncOracle outG g h input output :=
  (computableInPolyTimeWithOracle_iff_funcOracle.mp hh).subst_funcOracle hA

/-- **Polynomial-time function oracle elimination:** if `h ∈ FP^g` and `g ∈ FP`, then `h ∈ FP`. -/
theorem ComputableInPolyTimeWithFuncOracle.computableInPolyTime
    {outG : γ ↪ List Bool} {input : α ↪ List Bool} {output : δ ↪ List Bool}
    {g : List Bool → γ} {h : α → δ}
    (hh : ComputableInPolyTimeWithFuncOracle outG g h input output)
    (hg : ComputableInPolyTime g encBits outG) :
    ComputableInPolyTime h input output :=
  (hh.subst_oracle (hg.computableInPolyTimeWithOracle ∅)).computableInPolyTime empty_mem_P

/-! ### Single word query and metric-reduction equivalence -/

/-- One word query returning up to `lim` bits of the oracle reply. -/
def queryWord (req : List Bool) (lim : ℕ) : WordQueryComp Unit (List Bool) :=
  List.take lim <$> OracleComp.query ((), req)

theorem isOraclePPTOn_queryWord {input : α ↪ List Bool}
    {req : α → List Bool} {lim : α → ℕ}
    (hreq : ComputableInPolyTime req input encBits)
    (hlim : ComputableInPolyTime lim input encUnary) :
    IsOraclePPTOn input encBits
      (fun a => OracleComp.interpret ProbOracleComp.query (queryWord (req a) (lim a))) := by
  simpa only [queryWord, OracleComp.interpret_map, OracleComp.interpret_query] using
    IsOraclePPTOn.query_take () hreq hlim

theorem interpret_queryWord {outF : β ↪ List Bool} {f : List Bool → β}
    (req : List Bool) (lim : ℕ) (hle : (outF (f req)).length ≤ lim) :
    OracleComp.interpret (m := Id) (functionOracle outF f) (queryWord req lim) =
      outF (f req) := by
  rw [queryWord, OracleComp.interpret_map, OracleComp.interpret_query]
  exact List.take_of_length_le hle

theorem queriesWith_queryWord_length {outF : β ↪ List Bool} {f : List Bool → β}
    (req : List Bool) (lim : ℕ) :
    (OracleComp.queriesWith (functionOracle outF f) (queryWord req lim)).length = 1 := by
  simp [queryWord]

/-- One query to a polynomially length-bounded function oracle retrieves `outF (f (req a))`. -/
theorem computableInPolyTimeWithFuncOracleQueries_query_encoded {outF : β ↪ List Bool}
    {f : List Bool → β} {input : α ↪ List Bool} {req : α → List Bool}
    (hbd : PolyBoundedLength outF f) (hreq : ComputableInPolyTime req input encBits) :
    ComputableInPolyTimeWithFuncOracleQueries outF f (fun _ => 1)
      (fun a => outF (f (req a))) input encBits := by
  obtain ⟨p, hp⟩ := hbd
  refine ⟨fun a => queryWord (req a) (p.eval (req a).length),
    isOraclePPTOn_queryWord hreq (by fun_prop), fun a => ⟨?_, ?_⟩⟩
  · exact interpret_queryWord (req a) (p.eval (req a).length) (hp (req a))
  · rw [queriesWith_queryWord_length]

/-- One query to a polynomially length-bounded function oracle with a decoder retrieves `f (req a)`.
-/
theorem computableInPolyTimeWithFuncOracleQueries_query {outF : β ↪ List Bool}
    {f : List Bool → β} {input : α ↪ List Bool} {req : α → List Bool}
    (D : Decoder outF) (hbd : PolyBoundedLength outF f)
    (hreq : ComputableInPolyTime req input encBits) :
    ComputableInPolyTimeWithFuncOracleQueries outF f (fun _ => 1)
      (fun a => f (req a)) input outF := by
  have h := (computableInPolyTimeWithFuncOracleQueries_query_encoded hbd hreq).map
    D.computableInPolyTime
  convert h using 1
  funext a
  exact (D.decode_enc (f (req a))).symm

/-- Any metric reduction to a polynomially length-bounded function `f` is computable in polynomial
time with at most 1 query to `f`. -/
theorem computableInPolyTimeWithFuncOracleQueries_of_metricReducible
    {outF : β ↪ List Bool} {input : α ↪ List Bool} {output : γ ↪ List Bool}
    {g : α → γ} {f : List Bool → β} (D : Decoder outF) (hbd : PolyBoundedLength outF f)
    (hm : MetricReducible input encBits output outF g f) :
    ComputableInPolyTimeWithFuncOracleQueries outF f (fun _ => 1) g input output := by
  obtain ⟨r, post, hr, hpost, hgf⟩ := hm
  have h := (computableInPolyTimeWithFuncOracleQueries_query D hbd hr).map_with
    (h := fun a y => post (a, y)) hpost
  convert h using 1
  funext a
  exact hgf a

/-- Install a full word reply to a pending query on a finite oracle configuration. -/
private def receiveWord {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (p : MultiTapeMachine.FiniteConfig k Bool Control Unit × List Bool) :
    MultiTapeMachine.FiniteConfig k Bool Control Unit :=
  match machine.pendingQuery p.1 with
  | some (op, next) => p.1.receive op next p.2
  | none => p.1

private theorem receiveWord_pt {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) :
    ComputableInPolyTime (receiveWord machine)
      (encPair encFiniteConfig encBits) encFiniteConfig := by
  refine ComputableInPolyTime.finite_cases
    (tag := fun p : MultiTapeMachine.FiniteConfig k Bool Control Unit × List Bool =>
      machine.pendingQuery p.1)
    (branch := fun q (p : MultiTapeMachine.FiniteConfig k Bool Control Unit × List Bool) =>
      match q with
      | some (op, next) => p.1.receive op next p.2
      | none => p.1)
    (machine.pendingQuery_pt.comp (ComputableInPolyTime.fst encFiniteConfig encBits)) ?_
  rintro (_ | ⟨op, next⟩)
  · exact ComputableInPolyTime.fst _ _
  · exact ComputableInPolyTime.finiteConfig_receive
      (ComputableInPolyTime.fst encFiniteConfig encBits)
      (ComputableInPolyTime.snd encFiniteConfig encBits) op next

private theorem answerStep_word {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (answer : Unit × List Bool → List Bool)
    (cfg : MultiTapeMachine.FiniteConfig k Bool Control Unit) :
    machine.answerStep answer cfg =
      if (machine.pendingQuery cfg).isSome then
        receiveWord machine (cfg, answer ((), machine.pendingRequest cfg))
      else machine.localStep cfg := by
  unfold MultiTapePTM.answerStep receiveWord MultiTapePTM.pendingRequest MultiTapePTM.localStep
    MultiTapePTM.pendingQuery
  cases cfg.tapes.state with
  | none => rfl
  | some control =>
    simp only [Option.map_some]
    cases machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols
      false with
    | step => rfl
    | query op next =>
      cases op
      rfl

private theorem spaceBound_localStep {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit)
    {inputSize steps ansSize : ℕ}
    {cfg : MultiTapeMachine.FiniteConfig k Bool Control Unit}
    (h : MultiTapeMachine.FiniteConfig.SpaceBound inputSize steps ansSize cfg) :
    MultiTapeMachine.FiniteConfig.SpaceBound inputSize (steps + 1) ansSize
      (machine.localStep cfg) := by
  unfold MultiTapePTM.localStep
  cases cfg.tapes.state with
  | none => exact h.mono le_rfl (Nat.le_succ _) le_rfl
  | some control =>
    simp only [Option.map_some]
    cases machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols
      false with
    | step action symbol move => exact h.step action symbol move
    | query => exact h.mono le_rfl (Nat.le_succ _) le_rfl

private theorem spaceBound_receiveWord {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit)
    {inputSize steps ansSize : ℕ}
    {cfg : MultiTapeMachine.FiniteConfig k Bool Control Unit} {w : List Bool}
    (h : MultiTapeMachine.FiniteConfig.SpaceBound inputSize steps ansSize cfg)
    (hw : w.length ≤ ansSize) :
    MultiTapeMachine.FiniteConfig.SpaceBound inputSize (steps + 1) ansSize
      (receiveWord machine (cfg, w)) := by
  unfold receiveWord
  cases machine.pendingQuery cfg with
  | none => exact h.mono le_rfl (Nat.le_succ _) le_rfl
  | some q => exact h.receive q.1 q.2 w hw

/-- Interpreting a `WordQueryComp` with a counter oracle records `(result, n + #queries)`. -/
private theorem interpret_stateM_count {γ : Type} (answer : Unit × List Bool → List Bool)
    (p : WordQueryComp Unit γ) (n : ℕ) :
    (OracleComp.interpret (m := StateM ℕ)
      (fun q => (fun s => (answer q, s + 1) : StateM ℕ _)) p).run n =
      (OracleComp.interpret (m := Id) answer p,
        n + (OracleComp.queriesWith answer p).length) := by
  induction p using PFunctor.FreeM.induction generalizing n with
  | pure b => rfl
  | lift_bind q cont ih =>
    rw [show (PFunctor.FreeM.lift q).bind cont = OracleComp.query q >>= cont from rfl,
      OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.queriesWith_query_bind, List.length_cons]
    change (OracleComp.interpret (m := StateM ℕ) _ (cont (answer q))).run (n + 1) = _
    rw [ih (answer q) (n + 1)]
    congr 1
    omega

/-- Count how many steps in a clocked coin-fixed run submit a query. -/
private def countQueries {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (answer : Unit × List Bool → List Bool) :
    ℕ → MultiTapeMachine.FiniteConfig k Bool Control Unit → ℕ
  | 0, _ => 0
  | fuel + 1, cfg =>
      (if (machine.pendingQuery cfg).isSome then 1 else 0) +
        countQueries machine answer fuel (machine.answerStep answer cfg)

private theorem run_stateM_count_snd {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (answer : Unit × List Bool → List Bool)
    (fuel : ℕ) (input : List Bool) (n : ℕ) :
    ((OracleComp.interpret (m := StateM ℕ)
      (fun q => (fun s => (answer q, s + 1) : StateM ℕ _))
      (machine.run (pure false)
        (fun op word => OracleComp.query (spec := fun _ : Unit × List Bool => List Bool) (op, word))
        fuel input)).run n).2 =
      n + countQueries machine answer fuel
        (MultiTapeMachine.FiniteConfig.init machine.initial input) := by
  have hstep : ∀ (cfg : MultiTapeMachine.FiniteConfig k Bool Control Unit) (m : ℕ),
      (OracleComp.interpret (m := StateM ℕ)
        (fun q => (fun s => (answer q, s + 1) : StateM ℕ _))
        (MultiTapeMachine.finiteStep machine
          (fun choices => choices <$> (pure false : OracleComp _ Bool))
          (fun op word =>
            OracleComp.query (spec := fun _ : Unit × List Bool => List Bool) (op, word))
          cfg)).run m =
        (machine.answerStep answer cfg,
          m + if (machine.pendingQuery cfg).isSome then 1 else 0) := by
    intro cfg m
    unfold MultiTapeMachine.finiteStep MultiTapePTM.answerStep
    cases hs : cfg.tapes.state with
    | none => simp [MultiTapePTM.pendingQuery, hs]; rfl
    | some control =>
      simp only [map_pure, pure_bind]
      cases htr : machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
        cfg.answerSymbols false with
      | step action symbol move =>
        simp [MultiTapePTM.pendingQuery, hs, htr]; rfl
      | query op next =>
        simp [MultiTapePTM.pendingQuery, hs, htr]; rfl
  have hiter : ∀ (f : ℕ) (cfg : MultiTapeMachine.FiniteConfig k Bool Control Unit) (m : ℕ),
      (OracleComp.interpret (m := StateM ℕ)
        (fun q => (fun s => (answer q, s + 1) : StateM ℕ _))
        (OracleComp.iterate f
          (MultiTapeMachine.finiteStep machine
            (fun choices => choices <$> (pure false : OracleComp _ Bool))
            (fun op word =>
              OracleComp.query (spec := fun _ : Unit × List Bool => List Bool) (op, word)))
          cfg)).run m =
        ((machine.answerStep answer)^[f] cfg, m + countQueries machine answer f cfg) := by
    intro f
    induction f with
    | zero => intro cfg m; rfl
    | succ f ih =>
      intro cfg m
      rw [OracleComp.iterate_succ_bind, OracleComp.interpret_bind, StateT.run_bind, hstep]
      change (OracleComp.interpret (m := StateM ℕ) _ _).run _ = _
      rw [ih, Function.iterate_succ_apply, countQueries, Nat.add_assoc]
  change ((OracleComp.interpret (m := StateM ℕ) _
    (MultiTapeMachine.run machine
      (fun choices => choices <$> (pure false : OracleComp _ Bool))
      (fun op word => OracleComp.query (spec := fun _ : Unit × List Bool => List Bool) (op, word))
      fuel input)).run n).2 = _
  rw [← MultiTapeMachine.finiteRunFrom_init, MultiTapeMachine.finiteRunFrom,
    OracleComp.interpret_map, StateT.run_map, hiter]
  rfl

/-- One step of finding the first query submitted along a deterministic local run. -/
private def findFirstQueryStep {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit)
    (st : MultiTapeMachine.FiniteConfig k Bool Control Unit × List Bool × Bool) :
    MultiTapeMachine.FiniteConfig k Bool Control Unit × List Bool × Bool :=
  if st.2.2 then st
  else if (machine.pendingQuery st.1).isSome then (st.1, machine.pendingRequest st.1, true)
  else (machine.localStep st.1, st.2.1, false)

/-- One step of replaying a deterministic run that uses at most one supplied word answer `ans`. -/
private def replayOneAnswerStep {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (ans : List Bool)
    (st : MultiTapeMachine.FiniteConfig k Bool Control Unit × Bool) :
    MultiTapeMachine.FiniteConfig k Bool Control Unit × Bool :=
  if (machine.pendingQuery st.1).isSome && !st.2 then
    (receiveWord machine (st.1, ans), true)
  else
    (machine.localStep st.1, st.2)

private theorem iterate_replayOneAnswerStep_zero {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (answer : Unit × List Bool → List Bool)
    (ans : List Bool) (fuel : ℕ) (cfg : MultiTapeMachine.FiniteConfig k Bool Control Unit)
    (h0 : countQueries machine answer fuel cfg = 0) (used : Bool) :
    ((replayOneAnswerStep machine ans)^[fuel] (cfg, used)).1 =
      (machine.answerStep answer)^[fuel] cfg := by
  induction fuel generalizing cfg used with
  | zero => rfl
  | succ fuel ih =>
    simp only [countQueries, Nat.add_eq_zero_iff] at h0
    have hq : (machine.pendingQuery cfg).isSome = false := by
      cases h : (machine.pendingQuery cfg).isSome <;> simp [h] at h0 ⊢
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, replayOneAnswerStep, hq]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hstep : machine.answerStep answer cfg = machine.localStep cfg := by
      rw [answerStep_word, hq]; rfl
    rw [hstep]
    exact ih (machine.localStep cfg) (hstep ▸ h0.2) used

private theorem iterate_replayOneAnswerStep_le_one {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (answer : Unit × List Bool → List Bool)
    (fuel : ℕ) (cfg : MultiTapeMachine.FiniteConfig k Bool Control Unit)
    (h1 : countQueries machine answer fuel cfg ≤ 1) (q0 : List Bool) :
    let q := ((findFirstQueryStep machine)^[fuel] (cfg, q0, false)).2.1
    ((replayOneAnswerStep machine (answer ((), q)))^[fuel] (cfg, false)).1 =
      (machine.answerStep answer)^[fuel] cfg := by
  induction fuel generalizing cfg q0 with
  | zero => rfl
  | succ fuel ih =>
    dsimp only
    by_cases hq : (machine.pendingQuery cfg).isSome = true
    · have hq0 : countQueries machine answer fuel (machine.answerStep answer cfg) = 0 := by
        simp only [countQueries, hq, ↓reduceIte] at h1
        omega
      have hfind :
          ((findFirstQueryStep machine)^[fuel + 1] (cfg, q0, false)).2.1 =
            machine.pendingRequest cfg := by
        rw [Function.iterate_succ_apply, findFirstQueryStep]
        simp only [Bool.false_eq_true, ↓reduceIte, hq]
        have hconst : ∀ n,
            (findFirstQueryStep machine)^[n] (cfg, machine.pendingRequest cfg, true) =
              (cfg, machine.pendingRequest cfg, true) := by
          intro n
          induction n with
          | zero => rfl
          | succ n ihn =>
            rw [Function.iterate_succ_apply', ihn, findFirstQueryStep]
            rfl
        rw [hconst]
      rw [hfind, Function.iterate_succ_apply, Function.iterate_succ_apply, replayOneAnswerStep, hq]
      simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
      have hstep : receiveWord machine (cfg, answer ((), machine.pendingRequest cfg)) =
          machine.answerStep answer cfg := by
        rw [answerStep_word, hq]; rfl
      rw [hstep]
      exact iterate_replayOneAnswerStep_zero machine answer _ fuel _ hq0 true
    · have hq' : (machine.pendingQuery cfg).isSome = false := Bool.eq_false_iff.mpr hq
      have hstep : machine.answerStep answer cfg = machine.localStep cfg := by
        rw [answerStep_word, hq']; rfl
      have h1' : countQueries machine answer fuel (machine.localStep cfg) ≤ 1 := by
        simp only [countQueries, hq', Bool.false_eq_true, ↓reduceIte, zero_add, hstep] at h1
        exact h1
      have hfind :
          ((findFirstQueryStep machine)^[fuel + 1] (cfg, q0, false)).2.1 =
            ((findFirstQueryStep machine)^[fuel] (machine.localStep cfg, q0, false)).2.1 := by
        rw [Function.iterate_succ_apply, findFirstQueryStep]
        simp [hq']
      rw [hfind, Function.iterate_succ_apply, Function.iterate_succ_apply, replayOneAnswerStep, hq']
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [hstep]
      exact ih (machine.localStep cfg) h1' q0

/-- **One query to a function oracle yields a metric reduction** (for any output encoding with a
decoder). -/
theorem computableInPolyTimeWithFuncOracleQueries_one_to_metricReducible
    {outF : β ↪ List Bool} {input : α ↪ List Bool} {output : γ ↪ List Bool}
    {g : α → γ} {f : List Bool → β} (D : Decoder output)
    (h : ComputableInPolyTimeWithFuncOracleQueries outF f (fun _ => 1) g input output) :
    MetricReducible input encBits output outF g f := by
  classical
  obtain ⟨prog, hcert, hprog⟩ := h
  obtain ⟨k, Control, hfin, machine, c, d, hrun⟩ := hcert.exists_run_pure_false_stateM
  let _ := hfin
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Control) (Oracle := Unit)
  let T : α → ℕ := fun a => c * ((input a).length + 1) ^ d
  have hT : ComputableInPolyTime T input encUnary := by
    refine ((ComputableInPolyTime.unary_eval (Polynomial.C c * (Polynomial.X + 1) ^ d)).comp
      (ComputableInPolyTime.encoding_length input)).of_enc_eq fun a => ?_
    simp [T]
  have hinit : ComputableInPolyTime
      (fun a => MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Unit)
        machine.initial (input a)) input encFiniteConfig :=
    ComputableInPolyTime.finiteConfig_init (by fun_prop) _
  -- Step 1: compute the first query in polynomial time
  let encSt1 := encPair (encFiniteConfig (k := k) (State := Control) (Oracle := Unit))
    (encPair encBits encBool)
  have hstep1 : ComputableInPolyTime (findFirstQueryStep machine) encSt1 encSt1 := by
    have hq_pt : ComputableInPolyTime
        (fun st : MultiTapeMachine.FiniteConfig k Bool Control Unit × List Bool × Bool =>
          (machine.pendingQuery st.1).isSome) encSt1 encBool :=
      (ComputableInPolyTime.of_finite Option.isSome).comp
        (machine.pendingQuery_pt.comp (ComputableInPolyTime.fst _ _))
    have hreq_pt : ComputableInPolyTime
        (fun st : MultiTapeMachine.FiniteConfig k Bool Control Unit × List Bool × Bool =>
          machine.pendingRequest st.1) encSt1 encBits :=
      machine.pendingRequest_pt.comp (ComputableInPolyTime.fst _ _)
    have hloc_pt : ComputableInPolyTime
        (fun st : MultiTapeMachine.FiniteConfig k Bool Control Unit × List Bool × Bool =>
          machine.localStep st.1) encSt1 encFiniteConfig :=
      machine.localStep_pt.comp (ComputableInPolyTime.fst _ _)
    have hqword_pt : ComputableInPolyTime
        (fun st : MultiTapeMachine.FiniteConfig k Bool Control Unit × List Bool × Bool => st.2.1)
        encSt1 encBits :=
      (ComputableInPolyTime.fst encBits encBool).comp (ComputableInPolyTime.snd _ _)
    have hflag_pt : ComputableInPolyTime
        (fun st : MultiTapeMachine.FiniteConfig k Bool Control Unit × List Bool × Bool => st.2.2)
        encSt1 encBool :=
      (ComputableInPolyTime.snd encBits encBool).comp (ComputableInPolyTime.snd _ _)
    unfold findFirstQueryStep
    exact ComputableInPolyTime.ite hflag_pt ComputableInPolyTime.id'
      (ComputableInPolyTime.ite hq_pt
        ((ComputableInPolyTime.fst _ _).prod (hreq_pt.prod (.const true)))
        (hloc_pt.prod (hqword_pt.prod (.const false))))
  have hinit1 : ComputableInPolyTime
      (fun a => (MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Unit)
        machine.initial (input a), ([] : List Bool), false)) input encSt1 :=
    hinit.prod ((ComputableInPolyTime.const []).prod (.const false))
  have hiter1 := (ComputableInPolyTime.iterate_spec hT hinit1 hstep1
    (fun a i st =>
      MultiTapeMachine.FiniteConfig.SpaceBound (input a).length i 0 st.1 ∧ st.2.1.length ≤ i)
    (fun a => ⟨MultiTapeMachine.FiniteConfig.spaceBound_init _ _ _, Nat.zero_le _⟩)
    (fun a i st _ hinv => by
      unfold findFirstQueryStep
      split_ifs with h1 h2
      · exact ⟨hinv.1.mono le_rfl (Nat.le_succ _) le_rfl, hinv.2.trans (Nat.le_succ _)⟩
      · exact ⟨hinv.1.mono le_rfl (Nat.le_succ _) le_rfl,
          (machine.length_pendingRequest_le hinv.1).trans (Nat.le_succ _)⟩
      · exact ⟨spaceBound_localStep machine hinv.1, hinv.2.trans (Nat.le_succ _)⟩)
    (size := fun a => 2 * (cf * ((input a).length + T a + 0 + 1)) + 1 + (2 * T a + 1 + 1))
    (by dsimp [T]; growth_poly)
    (fun a i st hi hinv => by
      have hlen1 : (encFiniteConfig st.1).length ≤ cf * ((input a).length + T a + 0 + 1) :=
        (hcf (input a).length i 0 st.1 hinv.1).trans (Nat.mul_le_mul_left cf (by omega))
      simp only [encSt1, length_encPair, encBits_apply, encBool_apply, List.length_singleton]
      have := hinv.2.trans hi
      omega)).1
  let r : α → List Bool := fun a =>
    ((findFirstQueryStep machine)^[T a]
      (MultiTapeMachine.FiniteConfig.init machine.initial (input a), [], false)).2.1
  have hr : ComputableInPolyTime r input encBits :=
    ((ComputableInPolyTime.fst encBits encBool).comp
      (ComputableInPolyTime.snd _ _)).comp hiter1
  -- Step 2: replay with supplied answer `y : β` in polynomial time
  let encIn2 := encPair input outF
  let encSt2 := encPair (encFiniteConfig (k := k) (State := Control) (Oracle := Unit)) encBool
  have hpar2 : ComputableInPolyTime (fun p : α × β => outF p.2) encIn2 encBits :=
    (ComputableInPolyTime.of_eq (encIn := outF) (encOut := encBits) fun _ => rfl).comp
      (ComputableInPolyTime.snd input outF)
  have hT2 : ComputableInPolyTime (fun p : α × β => T p.1) encIn2 encUnary :=
    hT.comp (ComputableInPolyTime.fst input outF)
  have hinit2 : ComputableInPolyTime
      (fun p : α × β => (MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Unit)
        machine.initial (input p.1), false)) encIn2 encSt2 :=
    (hinit.comp (ComputableInPolyTime.fst input outF)).prod (.const false)
  have hstep2 : ComputableInPolyTime
      (fun q : List Bool × (MultiTapeMachine.FiniteConfig k Bool Control Unit × Bool) =>
        replayOneAnswerStep machine q.1 q.2)
      (encPair encBits encSt2) encSt2 := by
    have hcfg : ComputableInPolyTime
        (fun q : List Bool × (MultiTapeMachine.FiniteConfig k Bool Control Unit × Bool) => q.2.1)
        (encPair encBits encSt2) encFiniteConfig :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hused : ComputableInPolyTime
        (fun q : List Bool × (MultiTapeMachine.FiniteConfig k Bool Control Unit × Bool) => q.2.2)
        (encPair encBits encSt2) encBool :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hans : ComputableInPolyTime
        (fun q : List Bool × (MultiTapeMachine.FiniteConfig k Bool Control Unit × Bool) => q.1)
        (encPair encBits encSt2) encBits :=
      ComputableInPolyTime.fst _ _
    have hcond : ComputableInPolyTime
        (fun q : List Bool × (MultiTapeMachine.FiniteConfig k Bool Control Unit × Bool) =>
          (machine.pendingQuery q.2.1).isSome && !q.2.2) (encPair encBits encSt2) encBool :=
      ComputableInPolyTime.bool_and'
        ((ComputableInPolyTime.of_finite Option.isSome).comp (machine.pendingQuery_pt.comp hcfg))
        (ComputableInPolyTime.bool_not.comp hused)
    unfold replayOneAnswerStep
    exact ComputableInPolyTime.ite hcond
      (((receiveWord_pt machine).comp (hcfg.prod hans)).prod (.const true))
      ((machine.localStep_pt.comp hcfg).prod hused)
  have hsize2 : PolyBounded (fun p : α × β => (encIn2 p).length)
      (fun p : α × β =>
        2 * (cf * ((input p.1).length + T p.1 + (outF p.2).length + 1)) + 1 + 1) := by
    refine PolyBounded.of_forall_le
      (2 * cf * (c + 3) + 2) (d + 1) fun p => ?_
    have hl1 : (input p.1).length ≤ (encIn2 p).length := length_le_encPair_left input outF p
    have hl2 : (outF p.2).length ≤ (encIn2 p).length := length_le_encPair_right input outF p
    set L := (encIn2 p).length
    have hpow1 : ((input p.1).length + 1) ^ d ≤ (L + 1) ^ (d + 1) :=
      (Nat.pow_le_pow_left (by omega) d).trans
        (Nat.pow_le_pow_right (Nat.succ_pos L) (Nat.le_succ d))
    have hlin : L + 1 ≤ (L + 1) ^ (d + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero d) (L + 1)
    have hpos : 1 ≤ (L + 1) ^ (d + 1) := Nat.one_le_pow _ _ (Nat.succ_pos L)
    have hmul : c * ((input p.1).length + 1) ^ d ≤ c * (L + 1) ^ (d + 1) :=
      Nat.mul_le_mul_left c hpow1
    have hsum : (input p.1).length + c * ((input p.1).length + 1) ^ d + (outF p.2).length + 1 ≤
        (c + 3) * (L + 1) ^ (d + 1) := by nlinarith
    have hcf' := Nat.mul_le_mul_left cf hsum
    dsimp only [T]
    calc
      2 * (cf * ((input p.1).length + c * ((input p.1).length + 1) ^ d + (outF p.2).length + 1)) +
          1 + 1 ≤
        2 * (cf * ((c + 3) * (L + 1) ^ (d + 1))) + 2 * (L + 1) ^ (d + 1) := by omega
      _ = (2 * cf * (c + 3) + 2) * (L + 1) ^ (d + 1) := by ring
  have hiter2 := (ComputableInPolyTime.iterateWith_spec hpar2 hT2 hinit2 hstep2
    (fun p i st =>
      MultiTapeMachine.FiniteConfig.SpaceBound (input p.1).length i (outF p.2).length st.1)
    (fun p => MultiTapeMachine.FiniteConfig.spaceBound_init _ _ _)
    (fun p i st _ hinv => by
      unfold replayOneAnswerStep
      split_ifs
      · exact spaceBound_receiveWord machine hinv le_rfl
      · exact spaceBound_localStep machine hinv)
    hsize2
    (fun p i st hi hinv => by
      have hlen2 :
          (encFiniteConfig st.1).length ≤
            cf * ((input p.1).length + T p.1 + (outF p.2).length + 1) :=
        (hcf (input p.1).length i (outF p.2).length st.1 hinv).trans
          (Nat.mul_le_mul_left cf (by omega))
      simp only [encSt2, length_encPair, encBool_apply, List.length_singleton]
      omega)).1
  let postBits : α × β → List Bool := fun p =>
    (((replayOneAnswerStep machine (outF p.2))^[T p.1]
      (MultiTapeMachine.FiniteConfig.init machine.initial (input p.1), false)).1).tapes.output
  have hpostBits : ComputableInPolyTime postBits encIn2 encBits :=
    (ComputableInPolyTime.finiteCfg_output.comp
      (ComputableInPolyTime.finiteConfig_tapes.comp
        (ComputableInPolyTime.fst _ _))).comp hiter2
  refine ⟨r, fun p => D.decode (postBits p), hr, D.computableInPolyTime.comp hpostBits, fun a => ?_⟩
  have hstate := hrun a ℕ (fun q s => (functionOracle outF f q, s + 1)) 0
  have hcnt : countQueries machine (functionOracle outF f) (T a)
      (MultiTapeMachine.FiniteConfig.init machine.initial (input a)) ≤ 1 := by
    have hsnd := congrArg Prod.snd hstate
    rw [run_stateM_count_snd, Prod.map_snd, id_eq, interpret_stateM_count] at hsnd
    have hle := (hprog a).2
    dsimp only [T] at hsnd hle ⊢
    omega
  have hfst := congrArg Prod.fst hstate
  rw [Prod.map_fst, interpret_stateM_count, interpret_stateM_count, (hprog a).1] at hfst
  have hrun_out :
      ((machine.answerStep (functionOracle outF f))^[T a]
        (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).tapes.output =
      output (g a) := by
    rw [← machine.interpret_run_pure_false]
    exact hfst
  have heq := iterate_replayOneAnswerStep_le_one machine (functionOracle outF f) (T a)
    (MultiTapeMachine.FiniteConfig.init machine.initial (input a)) hcnt []
  dsimp only [postBits]
  change g a = D.decode
    ((((replayOneAnswerStep machine (outF (f (r a))))^[T a]
      (MultiTapeMachine.FiniteConfig.init machine.initial (input a), false)).1).tapes.output)
  change ((replayOneAnswerStep machine (outF (f (r a))))^[T a]
    (MultiTapeMachine.FiniteConfig.init machine.initial (input a), false)).1 = _ at heq
  rw [heq, hrun_out, D.decode_enc]

/-- **Characterization of 1-query function-oracle computations:** for any polynomially
length-bounded function `f` and decoded input/output encodings, `g ∈ FP^{f[1]}` iff `g` metric
reduces to `f`. -/
theorem computableInPolyTimeWithFuncOracleQueries_one_iff_metricReducible
    {outF : β ↪ List Bool} {input : α ↪ List Bool} {output : γ ↪ List Bool}
    {g : α → γ} {f : List Bool → β} (DF : Decoder outF) (DOut : Decoder output)
    (hbd : PolyBoundedLength outF f) :
    ComputableInPolyTimeWithFuncOracleQueries outF f (fun _ => 1) g input output ↔
      MetricReducible input encBits output outF g f :=
  ⟨computableInPolyTimeWithFuncOracleQueries_one_to_metricReducible DOut,
    computableInPolyTimeWithFuncOracleQueries_of_metricReducible DF hbd⟩

end CslibFrontier.Complexity
