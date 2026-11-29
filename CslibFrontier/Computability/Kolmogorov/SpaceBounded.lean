/-
Copyright (c) 2026 Cslib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Kolmogorov.Conditional
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolySpace
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.Id
import CslibFrontier.Computability.Kolmogorov.Incompressibility

/-!
# Space-Bounded and Conditional Space-Bounded Kolmogorov Complexity (`C^s(x)` and `C^s(x | y)`)

Extending the universal multi-tape description method `DescriptionMethod.universalTM` and its
conditional counterpart `condUniversalTM`, this module restricts execution to runs whose visited
work-tape cells (`Turing.MultiTapeTM.Universal.simSpace`) remain within a budget `s`.
Because visited space stabilizes once a machine halts, the space-restricted runner is monotone in
the step count and defines genuine description methods `spaceUniversalTM s` and
`condSpaceUniversalTM s y`, yielding the space-bounded complexities `spaceBounded` (`C^s(x)`) and
`condSpaceBounded` (`C^s(x | y)`).

## Main definitions

* `Cslib.Kolmogorov.DescriptionMethod.universalTMRunForSpace`: clocked space-budgeted execution.
* `Cslib.Kolmogorov.DescriptionMethod.spaceUniversalTM`,
  `Cslib.Kolmogorov.DescriptionMethod.condSpaceUniversalTM`: unconditional and conditional
  space-bounded universal multi-tape description methods.
* `Cslib.Kolmogorov.DescriptionMethod.spaceClock`: configuration-count step bound sufficient for
  any halting computation within `s` visited work-tape cells.
* `Cslib.Kolmogorov.spaceBounded`, `Cslib.Kolmogorov.spaceBoundedNat`: unconditional space-bounded
  Kolmogorov complexity `C^s(x)`.
* `Cslib.Kolmogorov.condSpaceBounded`, `Cslib.Kolmogorov.condSpaceBoundedNat`: conditional
  space-bounded Kolmogorov complexity `C^s(x | y)`.
* `Cslib.Kolmogorov.condSpaceTargetSet`: explicit computable `Finset` of all `n`-bit strings `x`
  with `condSpaceBounded s x y ≤ k`.

## Main results

* `Cslib.Kolmogorov.DescriptionMethod.spaceUniversalTM_produces_iff_spaceClock`,
  `Cslib.Kolmogorov.DescriptionMethod.condSpaceUniversalTM_produces_iff_spaceClock`:
  configuration-count clock equivalence showing space-bounded production is decidable.
* `Cslib.Kolmogorov.DescriptionMethod.exists_ecomplexity_spaceUniversalTM_le_ofMultiTapeTM`,
  `Cslib.Kolmogorov.DescriptionMethod.exists_ecomplexity_condSpaceUniversalTM_le_ofMultiTapeTM`:
  exact space-preserving simulation of every finite-state binary multi-tape Turing machine.
* `Cslib.Kolmogorov.exists_condSpaceBounded_le_of_computableInSpace`: conditional invariance for
  functions computable in bounded space.
* `Cslib.Kolmogorov.exists_spaceBounded_zero_le_length_add`,
  `Cslib.Kolmogorov.exists_condSpaceBounded_self_le`,
  `Cslib.Kolmogorov.exists_condSpaceBounded_le_length_add`: zero-space literal and linear-space
  conditional upper bounds.
* `Cslib.Kolmogorov.spaceBounded_antitone`, `Cslib.Kolmogorov.condSpaceBounded_antitone`,
  `Cslib.Kolmogorov.condPlain_le_condSpaceBounded`, `Cslib.Kolmogorov.iInf_condSpaceBounded`:
  monotonicity in space and convergence to plain conditional complexity.
* `Cslib.Kolmogorov.encard_setOf_condSpaceBounded_lt`,
  `Cslib.Kolmogorov.exists_length_eq_forall_le_condSpaceBounded`,
  `Cslib.Kolmogorov.mem_condSpaceTargetSet_iff`, `Cslib.Kolmogorov.card_condSpaceTargetSet_lt`:
  counting, incompressibility, and computable target-set bounds for `C^s(· | y)`.
-/

@[expose] public section

namespace Cslib.Kolmogorov

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open Cslib.BitString

namespace DescriptionMethod

/-- Clocked evaluation of a binary program `p` under `universalTM` for `t` steps, succeeding only
when the simulated multi-tape machine visits at most `s` work-tape cells up to step `t`. -/
def universalTMRunForSpace (s : ℕ) (p : List Bool) (t : ℕ) : Option (List Bool) :=
  if simSpace (decodeDesc (unframe p)) ((dropFrame p).map eBit) t ≤ s then
    universalTMRunFor p t
  else
    none

/-- Membership in `universalTMRunForSpace s p t` unpacks into the visited-space bound and
membership in `universalTMRunFor p t`. -/
theorem mem_universalTMRunForSpace_iff {s : ℕ} {p x : List Bool} {t : ℕ} :
    x ∈ universalTMRunForSpace s p t ↔
      simSpace (decodeDesc (unframe p)) ((dropFrame p).map eBit) t ≤ s ∧
        x ∈ universalTMRunFor p t := by
  unfold universalTMRunForSpace
  split_ifs with hsp
  · simp [hsp]
  · simp [hsp]

/-- Running `universalTMRunForSpace` for `0` steps always returns `none`. -/
@[simp]
theorem universalTMRunForSpace_zero (s : ℕ) (p : List Bool) :
    universalTMRunForSpace s p 0 = none := by
  unfold universalTMRunForSpace
  split_ifs <;> simp

/-- Step monotonicity of `universalTMRunForSpace`: once the simulated machine halts within space
`s`, both its output and its visited work-tape cells remain fixed at all later steps. -/
theorem universalTMRunForSpace_mono (s : ℕ) (p : List Bool) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    {x : List Bool} (h : x ∈ universalTMRunForSpace s p t₁) :
    x ∈ universalTMRunForSpace s p t₂ := by
  obtain ⟨hsp, hrun⟩ := mem_universalTMRunForSpace_iff.mp h
  have hhalt : (simulate (decodeDesc (unframe p)) ((dropFrame p).map eBit) t₁).2 = true :=
    (mem_universalTMRunFor_iff_simulate.mp hrun).1
  have hstate : (Universal.run (decodeDesc (unframe p)) ((dropFrame p).map eBit) t₁).state =
      none :=
    Option.isNone_iff_eq_none.mp hhalt
  refine mem_universalTMRunForSpace_iff.mpr ⟨?_, universalTMRunFor_mono p ht hrun⟩
  rw [simSpace_eq_of_state_eq_none _ _ hstate ht]
  exact hsp

/-- Monotonicity of `universalTMRunForSpace` in the space budget `s`. -/
theorem universalTMRunForSpace_mono_space {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (p : List Bool) (t : ℕ)
    {x : List Bool} (h : x ∈ universalTMRunForSpace s₁ p t) :
    x ∈ universalTMRunForSpace s₂ p t := by
  obtain ⟨hsp, hrun⟩ := mem_universalTMRunForSpace_iff.mp h
  exact mem_universalTMRunForSpace_iff.mpr ⟨hsp.trans hs, hrun⟩

/-- The space-bounded universal multi-tape Turing machine description method at work-space budget
`s`: a program `p` outputs `x` if its described multi-tape machine halts with output `x` while
visiting at most `s` work-tape cells. -/
def spaceUniversalTM (s : ℕ) : DescriptionMethod (List Bool) where
  run p := ⟨universalTMRunForSpace s p, fun t _ hx => universalTMRunForSpace_mono s p t.le_succ hx⟩

@[simp]
theorem spaceUniversalTM_runFor (s : ℕ) (p : List Bool) (t : ℕ) :
    ((spaceUniversalTM s).run p).runFor t = universalTMRunForSpace s p t :=
  rfl

/-- The conditional space-bounded universal multi-tape description method at work-space budget `s`
and condition string `y`. -/
def condSpaceUniversalTM (s : ℕ) (y : List Bool) : DescriptionMethod (List Bool) where
  run p := (spaceUniversalTM s).run (condUniversalTMProgram p y)

@[simp]
theorem condSpaceUniversalTM_runFor (s : ℕ) (y p : List Bool) (t : ℕ) :
    ((condSpaceUniversalTM s y).run p).runFor t =
      universalTMRunForSpace s (condUniversalTMProgram p y) t :=
  rfl

/-- Production under `spaceUniversalTM s` is equivalent to halting under `universalTM` at some step
within `s` visited work-tape cells. -/
theorem spaceUniversalTM_produces_iff {s : ℕ} {p x : List Bool} :
    (spaceUniversalTM s).Produces p x ↔
      ∃ t : ℕ, simSpace (decodeDesc (unframe p)) ((dropFrame p).map eBit) t ≤ s ∧
        x ∈ universalTMRunFor p t := by
  simp only [produces_iff_exists_mem_runFor, spaceUniversalTM_runFor,
    mem_universalTMRunForSpace_iff]

/-- Production under `condSpaceUniversalTM s y` is equivalent to halting under `condUniversalTM y`
at some step within `s` visited work-tape cells. -/
theorem condSpaceUniversalTM_produces_iff {s : ℕ} {y p x : List Bool} :
    (condSpaceUniversalTM s y).Produces p x ↔
      ∃ t : ℕ,
        simSpace (decodeDesc (unframe (condUniversalTMProgram p y)))
          ((dropFrame (condUniversalTMProgram p y)).map eBit) t ≤ s ∧
        x ∈ condUniversalTMRunFor p y t := by
  simp only [produces_iff_exists_mem_runFor, condSpaceUniversalTM_runFor,
    mem_universalTMRunForSpace_iff, condUniversalTMRunFor]

/-- **Configuration-count clock for space-bounded universal execution:** any simulation of program
`p` within `s` visited work-tape cells that ever halts must already halt within `spaceClock s p`
steps. -/
def spaceClock (s : ℕ) (p : List Bool) : ℕ :=
  let d := decodeDesc (unframe p)
  2 ^ (cfgSpaceBound (descLen d) ((dropFrame p).map eBit).length d.tapes s + 1)

/-- **Clocked characterization of space-bounded production:** `spaceUniversalTM s` produces `x`
from `p` if and only if it produces `x` by step `spaceClock s p`. -/
theorem spaceUniversalTM_produces_iff_spaceClock {s : ℕ} {p x : List Bool} :
    (spaceUniversalTM s).Produces p x ↔ x ∈ universalTMRunForSpace s p (spaceClock s p) := by
  constructor
  · intro h
    obtain ⟨t, hsp, hrun⟩ := spaceUniversalTM_produces_iff.mp h
    obtain ⟨out, hout, rfl⟩ := mem_universalTMRunFor_iff.mp hrun
    set d := decodeDesc (unframe p)
    set w := (dropFrame p).map eBit
    have hhalt : (Universal.universal (d, w, t)).2 = true := by
      change (simulate d w t).2 = true
      rw [hout]
    obtain ⟨t₀, ht₀_le, ht₀_sp, ht₀_eq⟩ :=
      exists_simSpace_le_and_universal_le_two_pow d w hsp hhalt le_rfl
    have ht₀_sim : simulate d w t₀ = (out, true) := by
      change Universal.universal (d, w, t₀) = (out, true)
      exact ht₀_eq.trans hout
    have ht₀_run : out.map (· != 0) ∈ universalTMRunForSpace s p t₀ :=
      mem_universalTMRunForSpace_iff.mpr ⟨ht₀_sp, mem_universalTMRunFor_iff.mpr ⟨out, ht₀_sim, rfl⟩⟩
    exact universalTMRunForSpace_mono s p ht₀_le ht₀_run
  · intro h
    exact spaceUniversalTM_produces_iff.mpr ⟨spaceClock s p, mem_universalTMRunForSpace_iff.mp h⟩

/-- **Clocked characterization of conditional space-bounded production:** `condSpaceUniversalTM s y`
produces `x` from `p` if and only if `condUniversalTMProgram p y` produces `x` within `s` visited
cells by step `spaceClock s (condUniversalTMProgram p y)`. -/
theorem condSpaceUniversalTM_produces_iff_spaceClock {s : ℕ} {y p x : List Bool} :
    (condSpaceUniversalTM s y).Produces p x ↔
      x ∈ universalTMRunForSpace s (condUniversalTMProgram p y)
        (spaceClock s (condUniversalTMProgram p y)) :=
  spaceUniversalTM_produces_iff_spaceClock

/-- **Space-preserving simulation of binary `MultiTapeTM`:** for every finite-state binary
multi-tape Turing machine `tm`, there is a constant `c` such that whenever `tm` computes `x` from
`w` within `t` steps and `s` work-tape cells, `spaceUniversalTM s` describes `x` by a program of
length at most `w.length + c`. -/
theorem exists_ecomplexity_spaceUniversalTM_le_ofMultiTapeTM {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) :
    ∃ c : ℕ, ∀ (t s : ℕ) (w x : List Bool),
      tm.ComputesInTimeAndSpace w x t s →
        (spaceUniversalTM s).ecomplexity x ≤ (w.length + c : ℕ) := by
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let hdr := frame (eDesc (desc eS eBit tm))
  refine ⟨hdr.length, fun t s w x hcomp => ?_⟩
  have hrun : x ∈ universalTMRunFor (hdr ++ w) t := by
    rw [universalTMRunFor_frame_eDesc_append]
    exact (mem_ofMultiTapeTM_runFor_iff (tm := tm)).mpr ⟨hcomp.2.1, hcomp.1⟩
  have hsp : simSpace (decodeDesc (unframe (hdr ++ w)))
      ((dropFrame (hdr ++ w)).map eBit) t ≤ s := by
    simp only [hdr, unframe_frame_append, decodeDesc_eDesc, dropFrame_frame_append]
    rw [simSpace_desc]
    exact hcomp.2.2 (MultiTapeNTM.ComputationPath.ofDeterministic tm w t)
  have hprod : (spaceUniversalTM s).Produces (hdr ++ w) x :=
    spaceUniversalTM_produces_iff.mpr ⟨t, hsp, hrun⟩
  refine (ecomplexity_le_length hprod).trans ?_
  rw [List.length_append, Nat.add_comm]

/-- **Space-preserving conditional simulation of binary `MultiTapeTM`:** for every finite-state
binary multi-tape Turing machine `tm`, there is a constant `c` such that whenever `tm` computes `x`
on `encPair encBits encBits (w, y)` within `t` steps and `s` work-tape cells,
`condSpaceUniversalTM s y` describes `x` by a program of length at most `w.length + c`. -/
theorem exists_ecomplexity_condSpaceUniversalTM_le_ofMultiTapeTM {k : ℕ} {State : Type}
    [Finite State] (tm : MultiTapeTM k Bool State) :
    ∃ c : ℕ, ∀ (t s : ℕ) (w y x : List Bool),
      tm.ComputesInTimeAndSpace (encPair encBits encBits (w, y)) x t s →
        (condSpaceUniversalTM s y).ecomplexity x ≤ (w.length + c : ℕ) := by
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let hdr := frame (eDesc (desc eS eBit tm))
  refine ⟨hdr.length, fun t s w y x hcomp => ?_⟩
  have hprog : condUniversalTMProgram (hdr ++ w) y = hdr ++ encPair encBits encBits (w, y) := by
    simp [condUniversalTMProgram, hdr]
  have hrun : x ∈ condUniversalTMRunFor (hdr ++ w) y t := by
    rw [condUniversalTMRunFor, hprog, universalTMRunFor_frame_eDesc_append]
    exact (mem_ofMultiTapeTM_runFor_iff (tm := tm)).mpr ⟨hcomp.2.1, hcomp.1⟩
  have hsp : simSpace (decodeDesc (unframe (condUniversalTMProgram (hdr ++ w) y)))
      ((dropFrame (condUniversalTMProgram (hdr ++ w) y)).map eBit) t ≤ s := by
    simp only [hprog, hdr, unframe_frame_append, decodeDesc_eDesc, dropFrame_frame_append]
    rw [simSpace_desc]
    exact hcomp.2.2 (MultiTapeNTM.ComputationPath.ofDeterministic tm
      (encPair encBits encBits (w, y)) t)
  have hprod : (condSpaceUniversalTM s y).Produces (hdr ++ w) x :=
    condSpaceUniversalTM_produces_iff.mpr ⟨t, hsp, hrun⟩
  refine (ecomplexity_le_length hprod).trans ?_
  rw [List.length_append, Nat.add_comm]

end DescriptionMethod

open DescriptionMethod

/-- Space-bounded Kolmogorov complexity `C^s(x)` of a binary string `x` at work-space budget `s`,
taking values in `ℕ∞`. -/
noncomputable def spaceBounded (s : ℕ) (x : List Bool) : ℕ∞ :=
  (spaceUniversalTM s).ecomplexity x

/-- Space-bounded Kolmogorov complexity `C^s(x)` as a natural number. -/
noncomputable def spaceBoundedNat (s : ℕ) (x : List Bool) : ℕ :=
  (spaceUniversalTM s).complexity x

/-- Conditional space-bounded Kolmogorov complexity `C^s(x | y)` of `x` given `y` at work-space
budget `s`, taking values in `ℕ∞`. -/
noncomputable def condSpaceBounded (s : ℕ) (x y : List Bool) : ℕ∞ :=
  (condSpaceUniversalTM s y).ecomplexity x

/-- Conditional space-bounded Kolmogorov complexity `C^s(x | y)` as a natural number. -/
noncomputable def condSpaceBoundedNat (s : ℕ) (x y : List Bool) : ℕ :=
  (condSpaceUniversalTM s y).complexity x

/-- Threshold characterization of `spaceBounded`: `C^s(x) ≤ k` iff some program of length at most
`k` outputs `x` while visiting at most `s` work-tape cells. -/
theorem spaceBounded_le_natCast_iff {s : ℕ} {x : List Bool} {k : ℕ} :
    spaceBounded s x ≤ k ↔
      ∃ p : List Bool, p.length ≤ k ∧
        ∃ t : ℕ, simSpace (decodeDesc (unframe p)) ((dropFrame p).map eBit) t ≤ s ∧
          x ∈ universalTMRunFor p t := by
  simp only [spaceBounded, ecomplexity_le_natCast_iff, spaceUniversalTM_produces_iff]

/-- Threshold characterization of `condSpaceBounded`: `C^s(x | y) ≤ k` iff some program of length
at most `k` outputs `x` given `y` while visiting at most `s` work-tape cells. -/
theorem condSpaceBounded_le_natCast_iff {s : ℕ} {x y : List Bool} {k : ℕ} :
    condSpaceBounded s x y ≤ k ↔
      ∃ p : List Bool, p.length ≤ k ∧
        ∃ t : ℕ,
          simSpace (decodeDesc (unframe (condUniversalTMProgram p y)))
            ((dropFrame (condUniversalTMProgram p y)).map eBit) t ≤ s ∧
          x ∈ condUniversalTMRunFor p y t := by
  simp only [condSpaceBounded, ecomplexity_le_natCast_iff, condSpaceUniversalTM_produces_iff]

/-- Antitonicity of `spaceBounded` in the space budget `s`. -/
theorem spaceBounded_antitone (x : List Bool) : Antitone (spaceBounded · x) := by
  intro s₁ s₂ hs
  refine le_iInf₂ fun p hp => ecomplexity_le_length ?_
  obtain ⟨t, ht⟩ := produces_iff_exists_mem_runFor.mp hp
  exact produces_iff_exists_mem_runFor.mpr ⟨t, universalTMRunForSpace_mono_space hs p t ht⟩

/-- Antitonicity of `condSpaceBounded` in the space budget `s`. -/
theorem condSpaceBounded_antitone (x y : List Bool) : Antitone (condSpaceBounded · x y) := by
  intro s₁ s₂ hs
  refine le_iInf₂ fun p hp => ecomplexity_le_length ?_
  obtain ⟨t, ht⟩ := produces_iff_exists_mem_runFor.mp hp
  exact produces_iff_exists_mem_runFor.mpr
    ⟨t, universalTMRunForSpace_mono_space hs (condUniversalTMProgram p y) t ht⟩

/-- Dropping the space budget cannot increase unconditional complexity: `C(x) ≤ C^s(x)`. -/
theorem plain_le_spaceBounded (s : ℕ) (x : List Bool) : plain x ≤ spaceBounded s x := by
  refine le_iInf₂ fun p hp => ecomplexity_le_length ?_
  obtain ⟨t, -, hrun⟩ := spaceUniversalTM_produces_iff.mp hp
  exact produces_iff_exists_mem_runFor.mpr ⟨t, hrun⟩

/-- Dropping the space budget cannot increase conditional complexity: `C(x | y) ≤ C^s(x | y)`. -/
theorem condPlain_le_condSpaceBounded (s : ℕ) (x y : List Bool) :
    condPlain x y ≤ condSpaceBounded s x y := by
  refine le_iInf₂ fun p hp => ecomplexity_le_length ?_
  obtain ⟨t, -, hrun⟩ := condSpaceUniversalTM_produces_iff.mp hp
  exact produces_iff_exists_mem_runFor.mpr ⟨t, hrun⟩

/-- A sufficiently large space budget attains the plain conditional complexity. -/
theorem exists_condSpaceBounded_eq_condPlain (x y : List Bool) :
    ∃ s : ℕ, condSpaceBounded s x y = condPlain x y := by
  obtain ⟨p, hprod, hlen⟩ := exists_length_eq_ecomplexity (condPlain_ne_top x y)
  obtain ⟨t, ht⟩ := produces_iff_exists_mem_runFor.mp hprod
  let s := simSpace (decodeDesc (unframe (condUniversalTMProgram p y)))
    ((dropFrame (condUniversalTMProgram p y)).map eBit) t
  refine ⟨s, le_antisymm ?_ (condPlain_le_condSpaceBounded s x y)⟩
  rw [condPlain, ← hlen]
  exact ecomplexity_le_length (condSpaceUniversalTM_produces_iff.mpr ⟨t, le_rfl, ht⟩)

/-- Plain conditional complexity is the infimum of conditional space-bounded complexities. -/
theorem iInf_condSpaceBounded (x y : List Bool) :
    (⨅ s : ℕ, condSpaceBounded s x y) = condPlain x y := by
  obtain ⟨s, hs⟩ := exists_condSpaceBounded_eq_condPlain x y
  exact le_antisymm (hs ▸ iInf_le _ s) (le_iInf (condPlain_le_condSpaceBounded · x y))

/-- **Space-bounded conditional invariance for `ComputableInSpace`:** if
`F : List Bool × List Bool → List Bool` is computable in space `O(S)`, then there exist constants
`c_s` and `c_p` such that for all `w` and `y`,
`C^{c_s (S (w, y) + 1)}(F (w, y) | y) ≤ |w| + c_p`. -/
theorem exists_condSpaceBounded_le_of_computableInSpace
    {F : List Bool × List Bool → List Bool} {S : List Bool × List Bool → ℕ}
    (hF : ComputableInSpace F (encPair encBits encBits) encBits S) :
    ∃ (c_s c_p : ℕ), ∀ (w y : List Bool),
      condSpaceBounded (c_s * (S (w, y) + 1)) (F (w, y)) y ≤ (w.length + c_p : ℕ) := by
  obtain ⟨tF, c_s, ⟨k, State, hfin, tm, htm⟩, _⟩ := hF
  obtain ⟨c_p, hsim⟩ := exists_ecomplexity_condSpaceUniversalTM_le_ofMultiTapeTM tm
  exact ⟨c_s, c_p, fun w y => hsim (tF (w, y)) (c_s * (S (w, y) + 1)) w y (F (w, y)) (htm (w, y))⟩

/-- **Zero-space unconditional upper bound:** every binary string `x` can be printed with zero
visited work-tape cells by a program of length at most `|x| + O(1)`. -/
theorem exists_spaceBounded_zero_le_length_add :
    ∃ c : ℕ, ∀ x : List Bool, spaceBounded 0 x ≤ (x.length + c : ℕ) := by
  obtain ⟨k, State, hfin, tm, htm⟩ :=
    MultiTapeTM.computableInTimeAndSpace_id (enc := Function.Embedding.refl (List Bool))
  obtain ⟨c, hsim⟩ := exists_ecomplexity_spaceUniversalTM_le_ofMultiTapeTM tm
  exact ⟨c, fun x => hsim (x.length + 1) 0 x x (htm x)⟩

/-- **Space-bounded self-conditioning (`C^{O(|y|)}(y | y) ≤ O(1)`):** every string has constant
conditional complexity given itself within linear work space. -/
theorem exists_condSpaceBounded_self_le :
    ∃ (c_s c_p : ℕ), ∀ y : List Bool,
      condSpaceBounded (c_s * (y.length + 2)) y y ≤ c_p := by
  obtain ⟨c_s, c_p, hbound⟩ :=
    exists_condSpaceBounded_le_of_computableInSpace (ComputableInSpace.snd encBits encBits)
  refine ⟨c_s, c_p, fun y => ?_⟩
  have hlen : (encPair encBits encBits ([], y)).length = y.length + 1 := by simp
  simpa [hlen, add_assoc] using hbound [] y

/-- **Space-bounded trivial upper bound (`C^{O(|x| + |y|)}(x | y) ≤ |x| + O(1)`):** every string
`x` is described given `y` within linear work space by a program of length at most `|x| + O(1)`. -/
theorem exists_condSpaceBounded_le_length_add :
    ∃ (c_s c_p : ℕ), ∀ x y : List Bool,
      condSpaceBounded (c_s * (2 * x.length + y.length + 2)) x y ≤ (x.length + c_p : ℕ) := by
  obtain ⟨c_s, c_p, hbound⟩ :=
    exists_condSpaceBounded_le_of_computableInSpace (ComputableInSpace.fst encBits encBits)
  refine ⟨c_s, c_p, fun x y => ?_⟩
  have hlen : (encPair encBits encBits (x, y)).length + 1 = 2 * x.length + y.length + 2 := by
    simp
    omega
  rw [← hlen]
  exact hbound x y

/-- Fewer than `2 ^ r` strings of length `n` have `condSpaceBounded s x y < r`. -/
theorem encard_setOf_condSpaceBounded_lt (s : ℕ) (y : List Bool) (n r : ℕ) :
    {x : List Bool | x.length = n ∧ condSpaceBounded s x y < r}.encard < 2 ^ r :=
  lt_of_le_of_lt (Set.encard_le_encard fun _ hx => hx.2)
    ((condSpaceUniversalTM s y).encard_setOf_ecomplexity_lt r)

/-- For every condition `y` and length `n`, there exists a string `x` of length `n` that is
incompressible under every space budget `s`. -/
theorem exists_length_eq_forall_le_condSpaceBounded (y : List Bool) (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ ∀ s : ℕ, (n : ℕ∞) ≤ condSpaceBounded s x y := by
  obtain ⟨x, hx, hall⟩ := exists_length_eq_forall_le_condTimeBoundedAt y n
  refine ⟨x, hx, fun s => ?_⟩
  have hplain : (n : ℕ∞) ≤ condPlain x y := by
    rw [← iInf_condTimeBoundedAt]
    exact le_iInf hall
  exact hplain.trans (condPlain_le_condSpaceBounded s x y)

/-- Computable enumeration of all binary strings of exact length `n`. -/
def bitListsOfLen : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let prev := bitListsOfLen n
    prev.map (false :: ·) ++ prev.map (true :: ·)

private theorem mem_bitListsOfLen {n : ℕ} {p : List Bool} :
    p ∈ bitListsOfLen n ↔ p.length = n := by
  induction n generalizing p with
  | zero => simp [bitListsOfLen]
  | succ n ih =>
    cases p with
    | nil => simp [bitListsOfLen]
    | cons b bs =>
      cases b <;> simp [bitListsOfLen, ih]

/-- Computable enumeration of all binary strings of length at most `k`. -/
def shortBitLists : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => shortBitLists k ++ bitListsOfLen (k + 1)

private theorem mem_shortBitLists {k : ℕ} {p : List Bool} :
    p ∈ shortBitLists k ↔ p.length ≤ k := by
  induction k with
  | zero => simp [shortBitLists]
  | succ k ih =>
    simp only [shortBitLists, List.mem_append, ih, mem_bitListsOfLen]
    omega

/-- Explicit computable enumeration of all `n`-bit strings with `condSpaceBounded s x y ≤ k`,
constructed by running every binary program of length at most `k` up to its configuration-count
clock `spaceClock`. -/
def condSpaceTargetSet (s k : ℕ) (y : List Bool) (n : ℕ) : Finset (BitString n) :=
  (shortBitLists k).toFinset.biUnion fun p =>
    match universalTMRunForSpace s (condUniversalTMProgram p y)
        (spaceClock s (condUniversalTMProgram p y)) with
    | none => ∅
    | some out =>
      if h : out.length = n then {fun i : Fin n => out[i.val]'(h.symm ▸ i.isLt)} else ∅

/-- Membership in `condSpaceTargetSet s k y n` is exact: it consists precisely of those `n`-bit
strings `x` satisfying `condSpaceBounded s (List.ofFn x) y ≤ k`. -/
theorem mem_condSpaceTargetSet_iff {s k n : ℕ} {y : List Bool} {x : BitString n} :
    x ∈ condSpaceTargetSet s k y n ↔ condSpaceBounded s (List.ofFn x) y ≤ k := by
  classical
  rw [condSpaceTargetSet, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hx⟩
    have hplen : p.length ≤ k := mem_shortBitLists.mp (List.mem_toFinset.mp hp)
    cases hrun : universalTMRunForSpace s (condUniversalTMProgram p y)
        (spaceClock s (condUniversalTMProgram p y)) with
    | none => simp [hrun] at hx
    | some out =>
      simp only [hrun] at hx
      split_ifs at hx with hlen
      · simp only [Finset.mem_singleton] at hx
        have hout : List.ofFn x = out := by
          apply List.ext_getElem
          · simp [hlen]
          · intro i hi₁ hi₂
            simp [hx]
        rw [hout]
        refine ecomplexity_le_natCast_iff.mpr ⟨p, hplen, ?_⟩
        exact condSpaceUniversalTM_produces_iff_spaceClock.mpr (by simp [hrun])
      · simp at hx
  · intro hle
    obtain ⟨p, hplen, hprod⟩ := ecomplexity_le_natCast_iff.mp hle
    have hrun : List.ofFn x ∈ universalTMRunForSpace s (condUniversalTMProgram p y)
        (spaceClock s (condUniversalTMProgram p y)) :=
      condSpaceUniversalTM_produces_iff_spaceClock.mp hprod
    refine ⟨p, List.mem_toFinset.mpr (mem_shortBitLists.mpr hplen), ?_⟩
    rw [Option.mem_def.mp hrun]
    simp only [List.length_ofFn, ↓reduceDIte, Finset.mem_singleton]
    funext i
    simp

/-- The computable space-bounded conditional target set has cardinality strictly less than
`2 ^ (k + 1)`. -/
theorem card_condSpaceTargetSet_lt (s k : ℕ) (y : List Bool) (n : ℕ) :
    (condSpaceTargetSet s k y n).card < 2 ^ (k + 1) := by
  have hinj : Function.Injective (List.ofFn : BitString n → List Bool) :=
    fun _ _ h => List.ofFn_inj.mp h
  have henc := (condSpaceUniversalTM s y).encard_setOf_ecomplexity_le_lt hinj k
  have hset : (condSpaceTargetSet s k y n : Set (BitString n)) =
      {x : BitString n | (condSpaceUniversalTM s y).ecomplexity (List.ofFn x) ≤ k} := by
    ext x
    exact mem_condSpaceTargetSet_iff
  rw [← hset, Set.encard_coe_eq_coe_finsetCard] at henc
  exact_mod_cast henc

end Cslib.Kolmogorov
