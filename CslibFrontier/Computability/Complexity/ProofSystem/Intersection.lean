module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.ProofSystem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Intersection of Cook–Reckhow Proof Systems

Given two Cook–Reckhow proof systems `P` and `Q` for the same set `L`, their **intersection**
`inter P Q` accepts a framed pair `(ζ, ξ)` as a proof of `P ζ` whenever `P ζ = Q ξ` (and defaults
to a fixed element `P [] ∈ L` otherwise). It acts as the meet of `P` and `Q` in the p-simulation
preorder: both `P` and `Q` p-simulate `inter P Q`, and any proof system p-simulated by both `P` and
`Q` is p-simulated by `inter P Q`.

## Main definitions

* `CslibFrontier.Computability.Complexity.ProofSystem.PEquivalent`: mutual p-simulation of two
  Cook–Reckhow proof systems.
* `CslibFrontier.Computability.Complexity.ProofSystem.inter`: the intersection of two
  Cook–Reckhow proof systems for the same language.

## Main results

* `CslibFrontier.Computability.Complexity.ProofSystem.inter_frame_append`: a framed pair of
  matching proofs proves their common target in `inter P Q`.
* `CslibFrontier.Computability.Complexity.ProofSystem.pSimulates_inter_left`,
  `CslibFrontier.Computability.Complexity.ProofSystem.pSimulates_inter_right`: both `P` and `Q`
  p-simulate `inter P Q`.
* `CslibFrontier.Computability.Complexity.ProofSystem.inter_pSimulates`: universal property of the
  intersection under p-simulation.
-/

@[expose] public section

namespace CslibFrontier.Computability.Complexity.ProofSystem

open Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool} {L : Set α}

/-- Two Cook–Reckhow proof systems are **p-equivalent** when each p-simulates the other. -/
def PEquivalent (P Q : ProofSystem enc L) : Prop :=
  P.PSimulates Q ∧ Q.PSimulates P

/-- p-equivalence is reflexive. -/
theorem PEquivalent.refl (P : ProofSystem enc L) : PEquivalent P P :=
  ⟨.refl, .refl⟩

/-- p-equivalence is symmetric. -/
theorem PEquivalent.symm {P Q : ProofSystem enc L} (h : PEquivalent P Q) : PEquivalent Q P :=
  ⟨h.2, h.1⟩

/-- p-equivalence is transitive. -/
theorem PEquivalent.trans {P Q R : ProofSystem enc L}
    (hPQ : PEquivalent P Q) (hQR : PEquivalent Q R) : PEquivalent P R :=
  ⟨hPQ.1.trans hQR.1, hQR.2.trans hPQ.2⟩

/-- The **intersection** of two Cook–Reckhow proof systems `P` and `Q` for the same set `L`. A
proof word encodes a pair `(ζ, ξ)` via `frame ζ ++ ξ`; if `P ζ = Q ξ` then it proves that common
element of `L`, and otherwise it defaults to `P [] ∈ L`. -/
noncomputable def inter [DecidableEq α] (P Q : ProofSystem enc L) : ProofSystem enc L where
  toFun π := if decide (P (unframe π) = Q (dropFrame π)) then P (unframe π) else P []
  computable := by
    have hP : ComputableInPolyTime (fun π => P (unframe π)) encBits enc :=
      P.computable.comp unframe
    have hQ : ComputableInPolyTime (fun π => Q (dropFrame π)) encBits enc :=
      Q.computable.comp dropFrame
    have hcond : ComputableInPolyTime
        (fun π => decide (P (unframe π) = Q (dropFrame π))) encBits encBool :=
      decide_eq' hP hQ
    exact hcond.ite' hP (const (P []))
  range_eq := by
    refine Set.Subset.antisymm ?_ fun a ha => ?_
    · rintro _ ⟨π, rfl⟩
      dsimp only
      split_ifs
      · exact P.mem _
      · exact P.mem _
    · obtain ⟨ζ, hζ⟩ := P.exists_eq ha
      obtain ⟨ξ, hξ⟩ := Q.exists_eq ha
      refine ⟨frame ζ ++ ξ, ?_⟩
      simp [unframe_frame_append, dropFrame_frame_append, hζ, hξ]

/-- A framed pair of matching proofs `ζ` (in `P`) and `ξ` (in `Q`) proves their common target in
`inter P Q`. -/
theorem inter_frame_append [DecidableEq α] (P Q : ProofSystem enc L)
    {ζ ξ : List Bool} {a : α} (hζ : P ζ = a) (hξ : Q ξ = a) :
    inter P Q (frame ζ ++ ξ) = a := by
  change (if decide (P (unframe (frame ζ ++ ξ)) = Q (dropFrame (frame ζ ++ ξ))) then _ else _) = a
  simp [unframe_frame_append, dropFrame_frame_append, hζ, hξ]

/-- `P` p-simulates `inter P Q`. -/
theorem pSimulates_inter_left [DecidableEq α] (P Q : ProofSystem enc L) :
    P.PSimulates (inter P Q) := by
  refine ⟨fun π => if decide (P (unframe π) = Q (dropFrame π)) then unframe π else [],
    ?_, fun π => ?_⟩
  · have hP : ComputableInPolyTime (fun π => P (unframe π)) encBits enc :=
      P.computable.comp unframe
    have hQ : ComputableInPolyTime (fun π => Q (dropFrame π)) encBits enc :=
      Q.computable.comp dropFrame
    have hcond : ComputableInPolyTime
        (fun π => decide (P (unframe π) = Q (dropFrame π))) encBits encBool :=
      decide_eq' hP hQ
    exact hcond.ite' unframe (const [])
  · change P (if decide (P (unframe π) = Q (dropFrame π)) then unframe π else []) =
      if decide (P (unframe π) = Q (dropFrame π)) then P (unframe π) else P []
    split_ifs <;> rfl

/-- `Q` p-simulates `inter P Q`. -/
theorem pSimulates_inter_right [DecidableEq α] (P Q : ProofSystem enc L) :
    Q.PSimulates (inter P Q) := by
  obtain ⟨ξ₀, hξ₀⟩ := Q.exists_eq (P.mem [])
  refine ⟨fun π => if decide (P (unframe π) = Q (dropFrame π)) then dropFrame π else ξ₀,
    ?_, fun π => ?_⟩
  · have hP : ComputableInPolyTime (fun π => P (unframe π)) encBits enc :=
      P.computable.comp unframe
    have hQ : ComputableInPolyTime (fun π => Q (dropFrame π)) encBits enc :=
      Q.computable.comp dropFrame
    have hcond : ComputableInPolyTime
        (fun π => decide (P (unframe π) = Q (dropFrame π))) encBits encBool :=
      decide_eq' hP hQ
    exact hcond.ite' dropFrame (const ξ₀)
  · change Q (if decide (P (unframe π) = Q (dropFrame π)) then dropFrame π else ξ₀) =
      if decide (P (unframe π) = Q (dropFrame π)) then P (unframe π) else P []
    split_ifs with h
    · exact (of_decide_eq_true h).symm
    · exact hξ₀

/-- Universal property of proof system intersection: if both `P` and `Q` p-simulate `R`, then
`inter P Q` p-simulates `R`. -/
theorem inter_pSimulates [DecidableEq α] {P Q R : ProofSystem enc L}
    (hPR : P.PSimulates R) (hQR : Q.PSimulates R) :
    (inter P Q).PSimulates R := by
  obtain ⟨tP, htP, hP⟩ := hPR
  obtain ⟨tQ, htQ, hQ⟩ := hQR
  refine ⟨fun π => frame (tP π) ++ tQ π, ?_, fun π => ?_⟩
  · have hpair : ComputableInPolyTime (fun π => (tP π, tQ π)) encBits (encPair encBits encBits) :=
      htP.prod htQ
    exact encoding_comp hpair
  · exact inter_frame_append P Q (hP π) (hQ π)

/-- Self-intersection is p-equivalent to the original proof system. -/
theorem pEquivalent_inter_self [DecidableEq α] (P : ProofSystem enc L) :
    PEquivalent (inter P P) P :=
  ⟨inter_pSimulates .refl .refl, pSimulates_inter_left P P⟩

end CslibFrontier.Computability.Complexity.ProofSystem
