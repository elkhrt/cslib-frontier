/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Collapse
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Lowness
import CslibFrontier.Computability.Complexity.AcceptCount
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Oracle.Space
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Complexity.Classes.Oracle.TQBF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.RunsWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Tidy
import CslibFrontier.Computability.Probabilistic.Oracle.Composition

/-!
# General Time-Bounded Relativized Complexity Classes and Oracle Joins

Defines general deterministic time-bounded oracle machines (`IsOracleTimeOn`), relativized
time-bounded function and decision classes (`FTIMEWithOracle`, `DTIMEWithOracle`, `EXPWithOracle`),
`coNPWithOracle`, disjoint oracle pair classes (`disjNPWithOracle`, `disjEXPWithOracle`), and
tagged oracle joins (`oracleJoin`).

## Main definitions

* `CslibFrontier.Complexity.Oracle.IsOracleTimeOn`: tidy finite-control oracle machine computing a
  word-query program within clock `c₁ * t n + c₂`.
* `CslibFrontier.Complexity.Oracle.ComputableInTimeWithOracle`, `FTIMEWithOracle`,
  `DTIMEWithOracle`, `coNPWithOracle`, `EXPWithOracle`, `disjNPWithOracle`, `disjEXPWithOracle`.
* `CslibFrontier.Complexity.Oracle.oracleJoin`, `kTQBF`: tagged disjoint union of two binary
  oracles and canonical `PSPACE`-complete oracle base.

## Main results

* `CslibFrontier.Complexity.Oracle.IsOracleTimeOn.exists_fin_run_pure_false`: extraction of a
  deterministic finite-state clocked run from an `IsOracleTimeOn` witness.
* `CslibFrontier.Complexity.Oracle.IsOraclePPTOn.preprocess_time_of_le`: composition of
  deterministic `ComputableInO` preprocessing with strict polynomial-time oracle computation.
* `CslibFrontier.Complexity.Oracle.PSPACE_subset_PWithOracle_kTQBF_join`: `PSPACE ⊆ P^{TQBF ⊕ G}`.
* `CslibFrontier.Complexity.Oracle.exists_inseparable_of_PWithOracle_ne_UPWithOracle`:
  relativized Grollmann–Selman theorem (`P^A ≠ UP^A` implies a `P^A`-inseparable pair in
  `disjNP^A`).
-/

public section

namespace CslibFrontier.Complexity.Oracle

open Cslib Cslib.Complexity Cslib.Probability
open Turing Turing.MultiTapeTM Turing.MultiTapePTM Filter

/-! ### General Time-Bounded Oracle Machines -/

/-- One finite-control oracle machine computing `output <$> program a` tidily within clock
`c₁ * t (input a).length + c₂` against every shared stateful oracle. -/
def IsOracleTimeOn {Operation α β : Type} [DecidableEq Operation]
    (t : ℕ → ℕ) (input : α ↪ List Bool) (output : β ↪ List Bool)
    (program : α → WordOracleComp Operation β) : Prop :=
  Finite Operation ∧ ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
    (machine : MultiTapePTM k Bool Control Operation) (c₁ c₂ : ℕ),
    ∀ a, machine.ComputesTidily (input a) (c₁ * t (input a).length + c₂)
      (output <$> program a)

theorem IsOracleTimeOn.mono_of_le_mul_add {Operation α β : Type} [DecidableEq Operation]
    {t₁ t₂ : ℕ → ℕ} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → WordOracleComp Operation β} {C : ℕ}
    (hle : ∀ n, t₁ n ≤ C * t₂ n + C)
    (h : IsOracleTimeOn t₁ input output program) :
    IsOracleTimeOn t₂ input output program := by
  obtain ⟨hops, k, Control, hfin, machine, c₁, c₂, hm⟩ := h
  refine ⟨hops, k, Control, hfin, machine, c₁ * C, c₁ * C + c₂, fun a => (hm a).mono ?_⟩
  have h1 := hle (input a).length
  calc
    c₁ * t₁ (input a).length + c₂ ≤ c₁ * (C * t₂ (input a).length + C) + c₂ :=
      Nat.add_le_add_right (Nat.mul_le_mul_left c₁ h1) c₂
    _ = c₁ * C * t₂ (input a).length + (c₁ * C + c₂) := by ring

theorem IsOracleTimeOn.mono_of_eventually_le {Operation α β : Type} [DecidableEq Operation]
    {t₁ t₂ : ℕ → ℕ} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → WordOracleComp Operation β}
    (hle : ∀ᶠ n in atTop, t₁ n ≤ t₂ n)
    (h : IsOracleTimeOn t₁ input output program) :
    IsOracleTimeOn t₂ input output program := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hle
  set C := (Finset.range N).sup t₁ + 1
  refine h.mono_of_le_mul_add (C := C) fun n => ?_
  rcases lt_or_ge n N with hlt | hge
  · have hsup : t₁ n ≤ (Finset.range N).sup t₁ :=
      Finset.le_sup (f := t₁) (Finset.mem_range.mpr hlt)
    have : t₁ n ≤ C := hsup.trans (Nat.le_succ _)
    omega
  · have h1 := hN n hge
    have h2 : t₂ n ≤ C * t₂ n := Nat.le_mul_of_pos_left _ (by dsimp [C]; omega)
    omega

theorem IsOraclePPTOn.isOracleTimeOn_of_poly_le {Operation α β : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → WordOracleComp Operation β} {t : ℕ → ℕ}
    (h : IsOraclePPTOn input output program)
    (ht : ∀ d : ℕ, ∃ C : ℕ, ∀ n, (n + 1) ^ d ≤ C * t n + C) :
    IsOracleTimeOn t input output program := by
  obtain ⟨hops, k, Control, hfin, machine, c, d, hm⟩ := h.oraclePhase
  obtain ⟨C, hC⟩ := ht d
  refine ⟨hops, k, Control, hfin, machine, c * C, c * C, fun a => (hm a).mono ?_⟩
  have h1 := hC (input a).length
  calc
    c * ((input a).length + 1) ^ d ≤ c * (C * t (input a).length + C) :=
      Nat.mul_le_mul_left c h1
    _ = c * C * t (input a).length + c * C := by ring

private theorem run_interpret_interpret_query_stateM {Operation β σ : Type}
    (step : Operation × List Bool → σ → List Bool × σ)
    (program : WordQueryComp Operation β) (s : σ) :
    (OracleComp.interpret (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (fun q s => PMF.pure (step q s)))
      (OracleComp.interpret ProbOracleComp.query program)).run s =
      PMF.pure ((OracleComp.interpret (m := StateM σ) (fun q => (step q : StateM σ _))
        program).run s) := by
  rw [OracleComp.interpret_interpret]
  simp only [ProbOracleComp.interpret_query]
  induction program using PFunctor.FreeM.induction generalizing s with
  | pure b => rfl
  | lift_bind q cont ih =>
    rw [show (PFunctor.FreeM.lift q).bind cont = OracleComp.query q >>= cont from rfl,
      OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      Probability.PMF.monad_bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
      StateT.run_bind]
    exact (PMF.pure_bind _ _).trans (ih _ _)

theorem IsOracleTimeOn.exists_run_pure_false_stateM {Operation α β : Type} [DecidableEq Operation]
    {t : ℕ → ℕ} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → WordQueryComp Operation β}
    (h : IsOracleTimeOn t input output
      (fun a => OracleComp.interpret ProbOracleComp.query (program a))) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM k Bool Control Operation) (c₁ c₂ : ℕ),
      ∀ a (σ : Type) (step : Operation × List Bool → σ → List Bool × σ) (s : σ),
        (OracleComp.interpret (m := StateM σ) (fun q => (step q : StateM σ _))
            (machine.run (pure false)
              (fun op word => OracleComp.query (op, word)) (c₁ * t (input a).length + c₂)
              (input a))).run s =
          Prod.map output id
            ((OracleComp.interpret (m := StateM σ) (fun q => (step q : StateM σ _))
              (program a)).run s) := by
  obtain ⟨-, k, Control, hfin, machine, c₁, c₂, hm⟩ := h
  refine ⟨k, Control, hfin, machine, c₁, c₂, fun a σ step s => ?_⟩
  have hcert := ((hm a).runOracle (fun q s => PMF.pure (step q s)) s).symm
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret,
    OracleComp.interpret_map, StateT.run_map, run_interpret_interpret_query_stateM,
    PMF.monad_map_eq_map, PMF.pure_map] at hcert
  have hmem := MultiTapePTM.mem_support_runConfigFrom_pure_stateM machine false step s
    (c₁ * t (input a).length + c₂) (machine.initialConfig (input a))
  rw [ProbOracleComp.runWith_eq_run_interpret] at hmem
  rw [← PMF.mem_support_pure_iff, Prod.map_def]
  dsimp only [id]
  rw [hcert]
  simp only [MultiTapePTM.runOracle, MultiTapePTM.run, MultiTapePTM.runFrom,
    OracleComp.interpret_map, StateT.run_map, PMF.monad_map_eq_map, PMF.mem_support_map_iff]
  exact ⟨_, hmem, rfl⟩

theorem IsOracleTimeOn.exists_run_pure_false {Operation α β : Type} [DecidableEq Operation]
    {t : ℕ → ℕ} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → WordQueryComp Operation β}
    (h : IsOracleTimeOn t input output
      (fun a => OracleComp.interpret ProbOracleComp.query (program a))) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM k Bool Control Operation) (c₁ c₂ : ℕ),
      ∀ a (answer : Operation × List Bool → List Bool),
        OracleComp.interpret (m := Id) answer (machine.run (pure false)
            (fun op word => OracleComp.query (op, word)) (c₁ * t (input a).length + c₂)
            (input a)) =
          output (OracleComp.interpret (m := Id) answer (program a)) := by
  obtain ⟨k, Control, hfin, machine, c₁, c₂, hst⟩ := h.exists_run_pure_false_stateM
  refine ⟨k, Control, hfin, machine, c₁, c₂, fun a answer => ?_⟩
  have h1 := congrArg Prod.fst (hst a Unit (fun q s => (answer q, s)) ())
  have e {γ} (p : WordQueryComp Operation γ) : (OracleComp.interpret (m := StateM Unit)
      (fun q => ((fun s => (answer q, s)) : StateM Unit _)) p).run () =
      (OracleComp.interpret (m := Id) answer p, ()) :=
    OracleComp.run_interpret_stateless (m := Id) answer p ()
  rwa [e, e] at h1

theorem IsOracleTimeOn.exists_fin_run_pure_false {Operation α β : Type} [DecidableEq Operation]
    {t : ℕ → ℕ} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → WordQueryComp Operation β}
    (h : IsOracleTimeOn t input output
      (fun a => OracleComp.interpret ProbOracleComp.query (program a))) :
    ∃ (k m : ℕ) (machine : MultiTapePTM k Bool (Fin m) Operation) (c₁ c₂ : ℕ),
      ∀ a (answer : Operation × List Bool → List Bool),
        OracleComp.interpret (m := Id) answer (machine.run (pure false)
            (fun op word => OracleComp.query (op, word)) (c₁ * t (input a).length + c₂)
            (input a)) =
          output (OracleComp.interpret (m := Id) answer (program a)) := by
  obtain ⟨k, Control, hfin, machine, c₁, c₂, hrun⟩ := h.exists_run_pure_false
  have := Fintype.ofFinite Control
  refine ⟨k, Fintype.card Control, machine.relabel (Fintype.equivFin Control), c₁, c₂,
    fun a answer => ?_⟩
  rw [MultiTapePTM.run, MultiTapePTM.initialConfig_relabel, MultiTapePTM.runFrom_relabel,
    ← MultiTapePTM.run]
  exact hrun a answer

/-- Deterministic `ComputableInO` preprocessing followed by strict polynomial-time oracle
computation, preserving the intermediate-output length bound `L`. -/
theorem IsOraclePPTOn.preprocess_time_of_le {Operation α β γ : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {program : β → WordOracleComp Operation γ} {prepare : α → β} {T S : α → ℕ}
    {T' L : ℕ → ℕ}
    (hprogram : IsOraclePPTOn middle output program)
    (hprepare : ComputableInO prepare input middle T S)
    (hT : ∀ a, T a ≤ T' (input a).length)
    (hL : ∀ a, (middle (prepare a)).length ≤ L (input a).length) :
    ∃ d : ℕ, IsOracleTimeOn (fun n => T' n + (L n + 1) ^ d + L n + 1) input output
      (fun a => program (prepare a)) := by
  classical
  obtain ⟨hops, k₂, Control₂, hfin₂, target, c₂, d₂, htarget⟩ := hprogram.oraclePhase
  obtain ⟨C, ⟨k₁, State₁, hfin₁, tm, htm⟩, -⟩ :=
    Turing.MultiTapeTM.Internal.NormalForm.inO hprepare
  let source : MultiTapePTM k₁ Bool State₁ Operation := ofDeterministic tm
  have hsource (a : α) : source.ComputesTidily (input a) (C * (T a + 1))
      (pure (middle (prepare a))) :=
    ComputesTidily.of_deterministic (htm a)
  let continuation : List Bool → WordOracleComp Operation (List Bool) :=
    Function.extend middle (fun b => output <$> program b) (fun _ => pure [])
  have hcontinuation (b : β) : continuation (middle b) = output <$> program b :=
    middle.injective.extend_apply _ _ b
  refine ⟨d₂, hops, max k₁ k₂ + 2, _, inferInstance, target.tidyComp source true,
    C + c₂ + 9, C + 9, fun a => ?_⟩
  have hcomp := (hsource a).comp_of_le (l := L (input a).length) true (prog₂ := continuation)
    (t₂ := c₂ * (L (input a).length + 1) ^ d₂)
    (fun OracleState oracle s w s' hw => by
      simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hw
      obtain ⟨rfl, -⟩ := hw
      exact hL a)
    (fun w OracleState oracle s s' hw => by
      simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hw
      obtain ⟨rfl, -⟩ := hw
      rw [hcontinuation]
      exact (htarget (prepare a)).mono (Nat.mul_le_mul_left c₂
        (Nat.pow_le_pow_left (Nat.add_le_add_right (hL a) 1) d₂)))
  have htime :
      C * (T a + 1) + c₂ * (L (input a).length + 1) ^ d₂ + 4 * L (input a).length + 9 ≤
        (C + c₂ + 9) * (T' (input a).length + (L (input a).length + 1) ^ d₂ +
          L (input a).length + 1) + (C + 9) := by
    have hTa := hT a
    have h1 : C * T a ≤ (C + c₂ + 9) * T' (input a).length :=
      Nat.mul_le_mul (by omega) hTa
    have h2 : c₂ * (L (input a).length + 1) ^ d₂ ≤
        (C + c₂ + 9) * (L (input a).length + 1) ^ d₂ :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : 4 * L (input a).length ≤ (C + c₂ + 9) * L (input a).length :=
      Nat.mul_le_mul_right _ (by omega)
    have hexp : (C + c₂ + 9) * (T' (input a).length + (L (input a).length + 1) ^ d₂ +
        L (input a).length + 1) =
        (C + c₂ + 9) * T' (input a).length + (C + c₂ + 9) * (L (input a).length + 1) ^ d₂ +
        (C + c₂ + 9) * L (input a).length + (C + c₂ + 9) := by ring
    have hmul : C * (T a + 1) = C * T a + C := by ring
    omega
  have hbind : (pure (middle (prepare a)) >>= continuation) = (output <$> program (prepare a)) := by
    simp [hcontinuation]
  exact hbind ▸ hcomp.mono htime

/-! ### Relativized Time-Bounded Complexity Classes -/

/-- `f` is computable in deterministic time `O(t(n))` relative to oracle `A`. -/
def ComputableInTimeWithOracle {α β : Type} (A : Set (List Bool)) (f : α → β)
    (input : α ↪ List Bool) (output : β ↪ List Bool) (t : ℕ → ℕ) : Prop :=
  ∃ program : α → WordQueryComp Unit β,
    IsOracleTimeOn t input output
        (fun a => OracleComp.interpret ProbOracleComp.query (program a)) ∧
      ∀ a, OracleComp.interpret (m := Id) (languageOracle A) (program a) = f a

/-- The relativized function time class `FTIME^A(t)`. -/
def FTIMEWithOracle {α β : Type} (A : Set (List Bool))
    (input : α ↪ List Bool) (output : β ↪ List Bool) (t : ℕ → ℕ) : Set (α → β) :=
  {f | ComputableInTimeWithOracle A f input output t}

/-- The relativized deterministic time class `DTIME^A(t)`. -/
def DTIMEWithOracle {α : Type} (A : Set (List Bool))
    (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  {L | ∃ f : α → Bool, ComputableInTimeWithOracle A f enc encBool t ∧ ∀ a, a ∈ L ↔ f a = true}

/-- Relativized `coNP^A`: complements of languages in `NP^A`. -/
def coNPWithOracle {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | Lᶜ ∈ NPWithOracle A enc}

/-- Relativized `EXP^A = ⋃ k, DTIME^A(2 ^ (n ^ k))`. -/
def EXPWithOracle {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k : ℕ, DTIMEWithOracle A enc (fun n => 2 ^ n ^ k)

/-- Relativized `disjNP^A`: disjoint pairs of `NP^A` languages. -/
def disjNPWithOracle (A : Set (List Bool)) : Set (PromiseProblem (List Bool)) :=
  {Q | Q.yes ∈ NPWithOracle A encBits ∧ Q.no ∈ NPWithOracle A encBits}

/-- Relativized `disjEXP^A`: disjoint pairs of `EXP^A` languages. -/
def disjEXPWithOracle (A : Set (List Bool)) : Set (PromiseProblem (List Bool)) :=
  {Q | Q.yes ∈ EXPWithOracle A encBits ∧ Q.no ∈ EXPWithOracle A encBits}

theorem ComputableInTimeWithOracle.mono_of_le_mul_add {α β : Type} {A : Set (List Bool)}
    {f : α → β} {input : α ↪ List Bool} {output : β ↪ List Bool} {t₁ t₂ : ℕ → ℕ} {C : ℕ}
    (hle : ∀ n, t₁ n ≤ C * t₂ n + C)
    (h : ComputableInTimeWithOracle A f input output t₁) :
    ComputableInTimeWithOracle A f input output t₂ :=
  let ⟨prog, hcert, hprog⟩ := h
  ⟨prog, hcert.mono_of_le_mul_add hle, hprog⟩

theorem ComputableInTimeWithOracle.mono_of_eventually_le {α β : Type} {A : Set (List Bool)}
    {f : α → β} {input : α ↪ List Bool} {output : β ↪ List Bool} {t₁ t₂ : ℕ → ℕ}
    (hle : ∀ᶠ n in atTop, t₁ n ≤ t₂ n)
    (h : ComputableInTimeWithOracle A f input output t₁) :
    ComputableInTimeWithOracle A f input output t₂ :=
  let ⟨prog, hcert, hprog⟩ := h
  ⟨prog, hcert.mono_of_eventually_le hle, hprog⟩

theorem DTIMEWithOracle_mono_of_le_mul_add {α : Type} {A : Set (List Bool)} {enc : α ↪ List Bool}
    {t₁ t₂ : ℕ → ℕ} {C : ℕ} (hle : ∀ n, t₁ n ≤ C * t₂ n + C) :
    DTIMEWithOracle A enc t₁ ⊆ DTIMEWithOracle A enc t₂ :=
  fun _ ⟨f, hf, hL⟩ => ⟨f, hf.mono_of_le_mul_add hle, hL⟩

theorem DTIMEWithOracle_mono_of_eventually_le {α : Type} {A : Set (List Bool)}
    {enc : α ↪ List Bool} {t₁ t₂ : ℕ → ℕ} (hle : ∀ᶠ n in atTop, t₁ n ≤ t₂ n) :
    DTIMEWithOracle A enc t₁ ⊆ DTIMEWithOracle A enc t₂ :=
  fun _ ⟨f, hf, hL⟩ => ⟨f, hf.mono_of_eventually_le hle, hL⟩

theorem ComputableInPolyTimeWithOracle.computableInTimeWithOracle_of_poly_le {α β : Type}
    {A : Set (List Bool)} {f : α → β} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {t : ℕ → ℕ} (hf : ComputableInPolyTimeWithOracle A f input output)
    (ht : ∀ d : ℕ, ∃ C : ℕ, ∀ n, (n + 1) ^ d ≤ C * t n + C) :
    ComputableInTimeWithOracle A f input output t :=
  let ⟨prog, hcert, hprog⟩ := hf
  ⟨prog, IsOraclePPTOn.isOracleTimeOn_of_poly_le hcert ht, hprog⟩

theorem ComputableInTimeWithOracle.of_preprocess_polyTime {α β γ : Type} {A : Set (List Bool)}
    {g : β → γ} {prepare : α → β} {input : α ↪ List Bool} {middle : β ↪ List Bool}
    {output : γ ↪ List Bool} {T S : α → ℕ} {T' L : ℕ → ℕ}
    (hg : ComputableInPolyTimeWithOracle A g middle output)
    (hprepare : ComputableInO prepare input middle T S)
    (hT : ∀ a, T a ≤ T' (input a).length)
    (hL : ∀ a, (middle (prepare a)).length ≤ L (input a).length) :
    ∃ d : ℕ, ComputableInTimeWithOracle A (fun a => g (prepare a)) input output
      (fun n => T' n + (L n + 1) ^ d + L n + 1) := by
  obtain ⟨prog, hcert, hprog⟩ := hg
  obtain ⟨d, htime⟩ := IsOraclePPTOn.preprocess_time_of_le hcert hprepare hT hL
  exact ⟨d, fun a => prog (prepare a), htime, fun a => hprog (prepare a)⟩

theorem PWithOracle_subset_coNPWithOracle {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ coNPWithOracle A enc := by
  intro L ⟨f, hf, hL⟩
  refine PWithOracle_subset_NPWithOracle A enc ⟨fun a => !f a, hf.map .bool_not, fun a => ?_⟩
  simp [hL a]

/-! ### Tagged Oracle Join and `PSPACE ⊆ P^{TQBF ⊕ G}` -/

/-- Tagged disjoint union `K ⊕ G = {0x | x ∈ K} ∪ {1y | y ∈ G}`. -/
def oracleJoin (K G : Set (List Bool)) : Set (List Bool) :=
  {w | match w with | false :: x => x ∈ K | true :: y => y ∈ G | [] => False}

/-- Canonical `PSPACE`-complete oracle language `encQBF '' TQBF`. -/
def kTQBF : Set (List Bool) := encQBF '' TQBF

@[simp]
theorem false_cons_mem_oracleJoin {K G : Set (List Bool)} {x : List Bool} :
    false :: x ∈ oracleJoin K G ↔ x ∈ K := Iff.rfl

@[simp]
theorem true_cons_mem_oracleJoin {K G : Set (List Bool)} {y : List Bool} :
    true :: y ∈ oracleJoin K G ↔ y ∈ G := Iff.rfl

@[simp]
theorem nil_notMem_oracleJoin {K G : Set (List Bool)} : [] ∉ oracleJoin K G := id

theorem mem_PWithOracle_oracleJoin_left (K G : Set (List Bool)) :
    K ∈ PWithOracle (oracleJoin K G) encBits := by
  have hred : PolyTimeReducible encBits encBits K (oracleJoin K G) :=
    ⟨fun x => false :: x, ComputableInPolyTime.bitsCons (.const false) .id', fun _ => Iff.rfl⟩
  exact hred.mem_PWithOracle (mem_PWithOracle_self (oracleJoin K G))

theorem mem_PWithOracle_oracleJoin_right (K G : Set (List Bool)) :
    G ∈ PWithOracle (oracleJoin K G) encBits := by
  have hred : PolyTimeReducible encBits encBits G (oracleJoin K G) :=
    ⟨fun y => true :: y, ComputableInPolyTime.bitsCons (.const true) .id', fun _ => Iff.rfl⟩
  exact hred.mem_PWithOracle (mem_PWithOracle_self (oracleJoin K G))

theorem PSPACE_subset_PWithOracle_kTQBF_join {α : Type} (G : Set (List Bool))
    (enc : α ↪ List Bool) : PSPACE enc ⊆ PWithOracle (oracleJoin kTQBF G) enc := fun L hL =>
  (image_TQBF_pspaceHard enc L hL).mem_PWithOracle (mem_PWithOracle_oracleJoin_left kTQBF G)

/-! ### Relativized Grollmann–Selman Theorem -/

private theorem acceptCount_le_one_unique {α : Type} {V : α × List Bool → Bool} {a : α}
    {n : ℕ} (hle : acceptCount V a n ≤ 1) {w₁ w₂ : List Bool}
    (h1 : w₁.length = n) (h2 : w₂.length = n) (hv1 : V (a, w₁) = true) (hv2 : V (a, w₂) = true) :
    w₁ = w₂ := by
  let f₁ : Fin n → Bool := fun i => w₁[i.val]'(by omega)
  let f₂ : Fin n → Bool := fun i => w₂[i.val]'(by omega)
  have hf1 : List.ofFn f₁ = w₁ := by
    apply List.ext_getElem (by simp [h1])
    intro i hi1 hi2; simp [f₁]
  have hf2 : List.ofFn f₂ = w₂ := by
    apply List.ext_getElem (by simp [h2])
    intro i hi1 hi2; simp [f₂]
  have hm1 : f₁ ∈ Finset.univ.filter fun w : Fin n → Bool => V (a, List.ofFn w) = true := by
    simp [hf1, hv1]
  have hm2 : f₂ ∈ Finset.univ.filter fun w : Fin n → Bool => V (a, List.ofFn w) = true := by
    simp [hf2, hv2]
  have hfeq : f₁ = f₂ := Finset.card_le_one.mp hle f₁ hm1 f₂ hm2
  rw [← hf1, ← hf2, hfeq]

private theorem poly_eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- **Relativized Grollmann–Selman theorem**: if `P^A ≠ UP^A`, then `disjNP^A` contains a disjoint
pair outside `promiseClass (P^A)`. -/
theorem exists_inseparable_of_PWithOracle_ne_UPWithOracle {A : Set (List Bool)}
    (h : PWithOracle A encBits ≠ UPWithOracle A encBits) :
    ∃ Q ∈ disjNPWithOracle A, Q ∉ promiseClass (PWithOracle A encBits) := by
  have hsub : PWithOracle A encBits ⊆ UPWithOracle A encBits := by
    intro L ⟨f, hf, hL⟩
    refine mem_UPWithOracle.mpr ⟨0, fun aw => f aw.1, hf.preprocess (.fst _ _), fun x => ?_,
      fun x => ?_⟩
    · simp only [Polynomial.eval_zero, acceptCount_zero]
      cases f x <;> simp
    · simp only [Polynomial.eval_zero, acceptCount_zero, hL x]
      cases f x <;> simp
  have hex : ∃ U ∈ UPWithOracle A encBits, U ∉ PWithOracle A encBits := by
    by_contra hall
    push Not at hall
    exact h (Set.Subset.antisymm hsub hall)
  obtain ⟨U, hU_UP, hU_notP⟩ := hex
  obtain ⟨p, V, hV, hle1, hUiff⟩ := mem_UPWithOracle.mp hU_UP
  let A₀ : Set (List Bool) :=
    {z | ∃ (x y w : List Bool), z = encPair encBits encBits (x, y) ∧
      w.length = p.eval x.length ∧ V (x, w) = true ∧ y ++ [false] <+: w}
  let B₀ : Set (List Bool) :=
    {z | ∃ (x y w : List Bool), z = encPair encBits encBits (x, y) ∧
      w.length = p.eval x.length ∧ V (x, w) = true ∧ y ++ [true] <+: w}
  have hdisj : Disjoint A₀ B₀ := by
    rw [Set.disjoint_left]
    rintro z ⟨x, y, w₁, rfl, hlen₁, hV₁, ⟨t₁, ht₁⟩⟩ ⟨x', y', w₂, heq, hlen₂, hV₂, ⟨t₂, ht₂⟩⟩
    rcases Prod.mk.inj ((encPair encBits encBits).injective heq) with ⟨rfl, rfl⟩
    have hw : w₁ = w₂ := acceptCount_le_one_unique (hle1 x) hlen₁ hlen₂ hV₁ hV₂
    subst hw
    have happ := ht₁.trans ht₂.symm
    rw [List.append_assoc, List.append_assoc] at happ
    have hcons : false :: t₁ = true :: t₂ := by
      simpa using List.append_cancel_left happ
    exact Bool.noConfusion (List.cons.inj hcons).1
  have hp_pt : ComputableInPolyTime (fun n : ℕ => p.eval n) encUnary encUnary :=
    ComputableInPolyTime.unary_eval p
  have hmem_NP_side : ∀ bit : Bool,
      {z : List Bool | ∃ (x y w : List Bool), z = encPair encBits encBits (x, y) ∧
        w.length = p.eval x.length ∧ V (x, w) = true ∧ y ++ [bit] <+: w} ∈
      NPWithOracle A encBits := by
    intro bit
    let dec := Decoder.pair Decoder.bits Decoder.bits
    let chk (zw : List Bool × List Bool) : Bool :=
      let xy := dec.decode zw.1
      let x := xy.1
      let y := xy.2
      let w := zw.2.take (p.eval x.length)
      decide (encPair encBits encBits xy = zw.1) &&
      V (x, w) &&
      decide (y.length + 1 ≤ w.length) &&
      decide (w.take (y.length + 1) = y ++ [bit])
    have hdec_pt : ComputableInPolyTime (fun zw : List Bool × List Bool => dec.decode zw.1)
        (encPair encBits encBits) (encPair encBits encBits) :=
      dec.computableInPolyTime.comp (.fst _ _)
    have hx_pt : ComputableInPolyTime (fun zw : List Bool × List Bool => (dec.decode zw.1).1)
        (encPair encBits encBits) encBits := hdec_pt.fst'
    have hy_pt : ComputableInPolyTime (fun zw : List Bool × List Bool => (dec.decode zw.1).2)
        (encPair encBits encBits) encBits := hdec_pt.snd'
    have hpx_pt : ComputableInPolyTime
        (fun zw : List Bool × List Bool => p.eval (dec.decode zw.1).1.length)
        (encPair encBits encBits) encUnary :=
      hp_pt.comp (ComputableInPolyTime.length_bits.comp hx_pt)
    have hw_pt : ComputableInPolyTime
        (fun zw : List Bool × List Bool => zw.2.take (p.eval (dec.decode zw.1).1.length))
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsTake.comp ((ComputableInPolyTime.snd _ _).prod hpx_pt)
    have hV_zw : ComputableInPolyTimeWithOracle A
        (fun zw : List Bool × List Bool =>
          V ((dec.decode zw.1).1, zw.2.take (p.eval (dec.decode zw.1).1.length)))
        (encPair encBits encBits) encBool :=
      hV.preprocess (hx_pt.prod hw_pt)
    have hrest_pt : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × Bool =>
          let xy := dec.decode q.1.1
          let y := xy.2
          let w := q.1.2.take (p.eval xy.1.length)
          decide (encPair encBits encBits xy = q.1.1) &&
          q.2 &&
          decide (y.length + 1 ≤ w.length) &&
          decide (w.take (y.length + 1) = y ++ [bit]))
        (encPair (encPair encBits encBits) encBool) encBool := by
      have hf1 : ComputableInPolyTime (fun q : (List Bool × List Bool) × Bool => q.1)
          (encPair (encPair encBits encBits) encBool) (encPair encBits encBits) := .fst _ _
      have hdec1 := hdec_pt.comp hf1
      have hy1 := hy_pt.comp hf1
      have hw1 := hw_pt.comp hf1
      have hyl1 : ComputableInPolyTime
          (fun q : (List Bool × List Bool) × Bool => (dec.decode q.1.1).2.length + 1)
          (encPair (encPair encBits encBits) encBool) encUnary :=
        ComputableInPolyTime.unary_add' (ComputableInPolyTime.length_bits.comp hy1) (.const 1)
      have h1 : ComputableInPolyTime
          (fun q : (List Bool × List Bool) × Bool =>
            decide (encPair encBits encBits (dec.decode q.1.1) = q.1.1))
          (encPair (encPair encBits encBits) encBool) encBool :=
        ComputableInPolyTime.decide_eq'
          (ComputableInPolyTime.encoding_comp hdec1) ((ComputableInPolyTime.fst _ _).comp hf1)
      have h3 : ComputableInPolyTime
          (fun q : (List Bool × List Bool) × Bool =>
            decide ((dec.decode q.1.1).2.length + 1 ≤
              (q.1.2.take (p.eval (dec.decode q.1.1).1.length)).length))
          (encPair (encPair encBits encBits) encBool) encBool :=
        ComputableInPolyTime.unary_le.comp (hyl1.prod (ComputableInPolyTime.length_bits.comp hw1))
      have h4 : ComputableInPolyTime
          (fun q : (List Bool × List Bool) × Bool =>
            decide ((q.1.2.take (p.eval (dec.decode q.1.1).1.length)).take
                ((dec.decode q.1.1).2.length + 1) =
              (dec.decode q.1.1).2 ++ [bit]))
          (encPair (encPair encBits encBits) encBool) encBool :=
        ComputableInPolyTime.decide_eq'
          (ComputableInPolyTime.bitsTake.comp (hw1.prod hyl1))
          (ComputableInPolyTime.bitsAppend hy1 (.const [bit]))
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 (.snd _ _)) h3) h4
    have hchk : ComputableInPolyTimeWithOracle A chk (encPair encBits encBits) encBool :=
      hV_zw.map_with
        (g := fun (zw : List Bool × List Bool) (b : Bool) =>
          let xy := dec.decode zw.1
          let y := xy.2
          let w := zw.2.take (p.eval xy.1.length)
          decide (encPair encBits encBits xy = zw.1) &&
          b &&
          decide (y.length + 1 ≤ w.length) &&
          decide (w.take (y.length + 1) = y ++ [bit]))
        hrest_pt
    refine ⟨p, chk, hchk, fun z => ?_⟩
    simp only [Set.mem_ofPred_eq, encBits_apply]
    constructor
    · rintro ⟨x, y, w, rfl, hlen, hVw, ⟨t, ht⟩⟩
      have hpxle : p.eval x.length ≤ p.eval (encPair encBits encBits (x, y)).length :=
        poly_eval_mono_nat p (by simp only [length_encPair, encBits_apply]; omega)
      refine ⟨w ++ List.replicate (p.eval (encPair encBits encBits (x, y)).length - w.length) false,
        by
          simp only [List.length_append, List.length_replicate, hlen]
          omega, ?_⟩
      have htake : (w ++ List.replicate
          (p.eval (encPair encBits encBits (x, y)).length - w.length) false).take
          (p.eval x.length) = w := by
        rw [← hlen, List.take_left]
      have hdeq : dec.decode (encPair encBits encBits (x, y)) = (x, y) := dec.decode_enc (x, y)
      simp only [chk, hdeq, htake, hVw, Bool.and_eq_true, decide_eq_true_eq, true_and]
      refine ⟨?_, ?_⟩
      · rw [← ht]; simp
      · rw [← ht, List.take_left' (by simp)]
    · rintro ⟨wpad, hwpad, hchkT⟩
      simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hchkT
      obtain ⟨⟨⟨henc, hVw⟩, hlen_le⟩, htake⟩ := hchkT
      set x := (dec.decode z).1
      set y := (dec.decode z).2
      set w := wpad.take (p.eval x.length)
      have hxle : x.length ≤ z.length := by
        rw [← henc]
        simp only [length_encPair, encBits_apply]
        dsimp only [x]
        omega
      have hpxle : p.eval x.length ≤ wpad.length := by
        rw [hwpad]; exact poly_eval_mono_nat p hxle
      have hwlen : w.length = p.eval x.length := by
        simp [w, List.length_take, Nat.min_eq_left hpxle]
      refine ⟨x, y, w, henc.symm, hwlen, hVw, ?_⟩
      refine ⟨w.drop (y.length + 1), ?_⟩
      rw [← htake, List.take_append_drop]
  refine ⟨⟨A₀, B₀, hdisj⟩, ⟨hmem_NP_side false, hmem_NP_side true⟩, ?_⟩
  rw [mem_promiseClass]
  rintro ⟨S, hS, hAsub, hBdisj⟩
  obtain ⟨decS, ⟨progS, hcertS, hprogS⟩, hSiff⟩ := hS
  let stepProg (x pref : List Bool) : WordQueryComp Unit (List Bool) :=
    (fun b => pref ++ [!b]) <$> progS (encPair encBits encBits (x, pref))
  have hstep_cert : IsOraclePPTOn (encPair encBits encBits) encBits
      (fun p : List Bool × List Bool =>
        OracleComp.interpret ProbOracleComp.query (stepProg p.1 p.2)) := by
    have h1 : IsOraclePPTOn (encPair encBits encBits) encBool
        (fun p : List Bool × List Bool =>
          OracleComp.interpret ProbOracleComp.query (progS (encPair encBits encBits p))) :=
      hcertS.preprocess (ComputableInPolyTime.encoding_comp .id')
    have h2 : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × Bool => q.1.2 ++ [!q.2])
        (encPair (encPair encBits encBits) encBool) encBits :=
      ComputableInPolyTime.bitsAppend ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
        (ComputableInPolyTime.bitsCons (ComputableInPolyTime.bool_not.comp (.snd _ _)) (.const []))
    simpa only [stepProg, OracleComp.interpret_map] using h1.map_with h2
  have hiter_cert : IsOraclePPTOn encBits encBits
      (fun x : List Bool =>
        OracleComp.interpret ProbOracleComp.query
          (OracleComp.iterate (p.eval x.length) (stepProg x) [])) := by
    have hiter_eq (x : List Bool) :
        OracleComp.interpret ProbOracleComp.query
          (OracleComp.iterate (p.eval x.length) (stepProg x) []) =
        OracleComp.iterate (p.eval x.length)
          (fun pref => OracleComp.interpret ProbOracleComp.query (stepProg x pref)) [] := by
      induction (p.eval x.length) with
      | zero => rfl
      | succ n ih =>
        rw [OracleComp.iterate_succ, OracleComp.iterate_succ, OracleComp.interpret_bind, ih]
    simp only [hiter_eq]
    refine IsOraclePPTOn.iterateWith_of_bounded_growth
      (hp_pt.comp ComputableInPolyTime.length_bits) (.const []) hstep_cert
      (growth := fun _ => 1) (.const 1) fun x pref next hnext => ?_
    simp only [stepProg, OracleComp.interpret_map, OracleComp.mem_supportWith_map_iff] at hnext
    obtain ⟨b, -, rfl⟩ := hnext
    simp [encBits_apply]
  let stepFn (x pref : List Bool) : List Bool :=
    pref ++ [!decS (encPair encBits encBits (x, pref))]
  have hfindW : ComputableInPolyTimeWithOracle A
      (fun x : List Bool => (stepFn x)^[p.eval x.length] []) encBits encBits := by
    refine ⟨fun x => OracleComp.iterate (p.eval x.length) (stepProg x) [], hiter_cert, fun x => ?_⟩
    rw [OracleComp.interpret_id_iterate]
    have hstep_eq : (fun pref => OracleComp.interpret (m := Id) (languageOracle A)
        (stepProg x pref)) = stepFn x := by
      funext pref
      simp only [stepProg, stepFn, OracleComp.interpret_map, hprogS]
      rfl
    exact congrFun (congrArg (fun f : List Bool → List Bool => f^[p.eval x.length]) hstep_eq) []
  have hstep_len (x pref : List Bool) (n : ℕ) : ((stepFn x)^[n] pref).length = pref.length + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h1 : (stepFn x ((stepFn x)^[n] pref)).length = ((stepFn x)^[n] pref).length + 1 := by
        simp [stepFn]
      omega
  have hU_P : U ∈ PWithOracle A encBits := by
    refine ⟨fun x => V (x, (stepFn x)^[p.eval x.length] []), hV.comp_with hfindW, fun x => ?_⟩
    rw [hUiff x]
    simp only [encBits_apply]
    constructor
    · intro hcnt1
      obtain ⟨w, hlen, hVw⟩ :=
        acceptCount_pos_iff.mp (by omega : 0 < acceptCount V x (p.eval x.length))
      have hpref : ∀ i ≤ p.eval x.length, (stepFn x)^[i] [] = w.take i := by
        intro i hi
        induction i with
        | zero => simp
        | succ i ih =>
          rw [Function.iterate_succ_apply', ih (by omega),
            List.take_succ_eq_append_getElem (by omega)]
          simp only [stepFn]
          congr 2
          have hpi : w.take i ++ [w[i]'(by omega)] <+: w := by
            refine ⟨w.drop (i + 1), ?_⟩
            rw [← List.take_succ_eq_append_getElem (by omega), List.take_append_drop]
          cases hbit : w[i]'(by omega)
          · have hmemA : encPair encBits encBits (x, w.take i) ∈ A₀ :=
              ⟨x, w.take i, w, rfl, hlen, hVw, hbit ▸ hpi⟩
            rw [(hSiff _).mp (hAsub hmemA)]; rfl
          · have hmemB : encPair encBits encBits (x, w.take i) ∈ B₀ :=
              ⟨x, w.take i, w, rfl, hlen, hVw, hbit ▸ hpi⟩
            have hnotS : encPair encBits encBits (x, w.take i) ∉ S :=
              Set.disjoint_right.mp hBdisj hmemB
            have hdecF : decS (encPair encBits encBits (x, w.take i)) = false :=
              Bool.eq_false_iff.mpr fun ht => hnotS ((hSiff _).mpr ht)
            rw [hdecF]; rfl
      have heq := hpref (p.eval x.length) le_rfl
      rw [heq, List.take_of_length_le hlen.le]
      exact hVw
    · intro hVtrue
      have hpos : 0 < acceptCount V x (p.eval x.length) :=
        acceptCount_pos_iff.mpr ⟨(stepFn x)^[p.eval x.length] [], by simp [hstep_len], hVtrue⟩
      have hle := hle1 x
      simp only [encBits_apply] at hle
      omega
  exact hU_notP hU_P

end CslibFrontier.Complexity.Oracle
