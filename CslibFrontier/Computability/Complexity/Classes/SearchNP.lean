module

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.TFNP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-!
# Nondeterministic Polynomial-Time Search Problems (`SearchNP`)

This module defines the complexity class `SearchNP` of search problems solvable by a
nondeterministic polynomial-time transducer whose accepting branches always output valid solutions,
proves the inclusion `FNP ⊆ SearchNP`, and establishes that `P ≠ NP` implies the existence of a
total search problem in `SearchNP \ FNP`.

## Main definitions

* `CslibFrontier.Computability.Complexity.SolvesSearchNondet`: semantics of a nondeterministic
  polynomial-time transducer solving a search relation `R : α → List Bool → Prop`.
* `CslibFrontier.Computability.Complexity.SearchNP`: the class of search problems solvable by a
  nondeterministic polynomial-time transducer.

## Main results

* `CslibFrontier.Computability.Complexity.fnp_subset_searchNP`: every `FNP` search problem belongs
  to `SearchNP`.
* `CslibFrontier.Computability.Complexity.exists_total_searchNP_not_fnp_of_P_ne_NP`: if `P ≠ NP`,
  there exists a total search problem in `SearchNP \ FNP`.
-/

public section

namespace CslibFrontier.Computability.Complexity

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- Nondeterministic branch transducer solving a search problem `R : α → List Bool → Prop` with
choice length `p`: on instances in `searchDomain R`, at least one choice string `w` of length
`p(|enc a|)` accepts and every accepting choice outputs a valid solution `R a y`; on instances
outside `searchDomain R`, no choice of length `p(|enc a|)` accepts. -/
@[expose] def SolvesSearchNondet {α : Type} (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (M : α × List Bool → Option (List Bool)) (R : α → List Bool → Prop) : Prop :=
  ∀ a : α,
    (a ∈ searchDomain R →
      (∃ w : List Bool, w.length = p.eval (enc a).length ∧ (M (a, w)).isSome = true) ∧
      (∀ w y : List Bool, w.length = p.eval (enc a).length → M (a, w) = some y → R a y)) ∧
    (a ∉ searchDomain R →
      ∀ w : List Bool, w.length = p.eval (enc a).length → M (a, w) = none)

/-- The class `SearchNP` of search problems solvable by a nondeterministic polynomial-time
transducer. -/
@[expose] def SearchNP {α : Type} (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  {R | ∃ (p : Polynomial ℕ) (M : α × List Bool → Option (List Bool)),
    ComputableInPolyTime M (encPair enc encBits) (encOption encBits) ∧
    SolvesSearchNondet enc p M R}

private def natToWord (m : ℕ) : List Bool :=
  (encNat m).take ((encNat m).length - 1)

private theorem natToWord_ofBits_snoc_true (w : List Bool) :
    natToWord (ofBits (w ++ [true])) = w := by
  have hbits : encNat (ofBits (w ++ [true])) = w ++ [true] := by
    rw [encNat_apply, bits_ofBits, List.rdropWhile_concat]
    simp
  simp [natToWord, hbits]

private theorem computableInPolyTime_natToWord :
    ComputableInPolyTime natToWord encNat encBits := by
  have henc : ComputableInPolyTime (fun m : ℕ ↦ encNat m) encNat encBits :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hlen : ComputableInPolyTime (fun m : ℕ ↦ (encNat m).length - 1) encNat encUnary :=
    ComputableInPolyTime.unary_sub' (ComputableInPolyTime.encoding_length encNat)
      (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.bitsTakeWithInput henc hlen

/-- Every `FNP` search problem is solvable in `SearchNP`. -/
theorem fnp_subset_searchNP {α : Type} (enc : α ↪ List Bool) :
    FNP enc ⊆ SearchNP enc := by
  intro R hR
  obtain ⟨p, V, hVc, hV⟩ := Cslib.Complexity.mem_FNP_iff_exists_bounded.1 hR
  let q : Polynomial ℕ := p + 1
  let decodeW (u : List Bool) : List Bool := natToWord (ofBits u)
  let M (x : α × List Bool) : Option (List Bool) :=
    let w := decodeW x.2
    if decide (w.length ≤ p.eval (enc x.1).length) && V (x.1, w) then some w else none
  have hdec : ComputableInPolyTime decodeW encBits encBits :=
    computableInPolyTime_natToWord.comp ComputableInPolyTime.bitsToNat
  have hMc : ComputableInPolyTime M (encPair enc encBits) (encOption encBits) := by
    have hx1 := ComputableInPolyTime.fst enc encBits
    have hx2 := ComputableInPolyTime.snd enc encBits
    have hw := hdec.comp hx2
    have hlenW := (ComputableInPolyTime.encoding_length encBits).comp hw
    have hpL := (ComputableInPolyTime.unary_eval p).comp
      ((ComputableInPolyTime.encoding_length enc).comp hx1)
    have hcond := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_le' hlenW hpL)
      (hVc.comp (hx1.prod hw))
    exact ComputableInPolyTime.ite' hcond
      ((ComputableInPolyTime.optionSome encBits).comp hw)
      (ComputableInPolyTime.const none)
  refine ⟨q, M, hMc, fun a ↦ ⟨fun ha ↦ ⟨?_, ?_⟩, fun ha w _ ↦ ?_⟩⟩
  · rcases ha with ⟨w₀, hw₀⟩
    have ⟨hlen₀, hV₀⟩ := (hV a w₀).1 hw₀
    let u := List.ofFn (BitString.ofList (q.eval (enc a).length) (w₀ ++ [true]))
    have hulen : u.length = q.eval (enc a).length := List.length_ofFn
    have hdecU : decodeW u = w₀ := by
      dsimp only [decodeW, u]
      have hfit : (w₀ ++ [true]).length ≤ q.eval (enc a).length := by
        simp [q]
        omega
      rw [Turing.MultiTapeTM.ofBits_ofFn_ofList _ _ hfit]
      exact natToWord_ofBits_snoc_true w₀
    refine ⟨u, hulen, ?_⟩
    simp [M, hdecU, hlen₀, hV₀]
  · intro u y _ hM
    dsimp only [M] at hM
    split_ifs at hM with hc
    cases hM
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact (hV a (decodeW u)).2 hc
  · dsimp only [M]
    split_ifs with hc
    · exfalso
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ha ⟨decodeW w, (hV a (decodeW w)).2 hc⟩
    · rfl

/-- Total search problem associated with a language `L`: `[false]` is always valid, while `[true]`
is valid if and only if the input lies in `L`. -/
@[expose] def decisionFlagSearch (L : Set (List Bool)) (x y : List Bool) : Prop :=
  y = [false] ∨ (y = [true] ∧ x ∈ L)

/-- Every language in `P enc` also lies in `NP enc`. -/
theorem P_subset_NP {α : Type} (enc : α ↪ List Bool) : P enc ⊆ NP enc := by
  intro L hL
  obtain ⟨f, hfc, hf⟩ := Cslib.Complexity.mem_P.1 hL
  refine Cslib.Complexity.mem_NP.2 ⟨0, fun x ↦ f x.1, hfc.comp (ComputableInPolyTime.fst _ _), ?_⟩
  intro a
  simp only [Polynomial.eval_zero, List.length_eq_zero_iff, exists_eq_left, hf a]

/-- If `P ≠ NP`, there exists a total search problem in `SearchNP \ FNP`. -/
theorem exists_total_searchNP_not_fnp_of_P_ne_NP (hPneNP : P encBits ≠ NP encBits) :
    ∃ R : List Bool → List Bool → Prop,
      IsTotalSearch R ∧ R ∈ SearchNP encBits ∧ R ∉ FNP encBits := by
  have hnotSub : ¬ NP encBits ⊆ P encBits := fun hSub ↦
    hPneNP (Set.Subset.antisymm (P_subset_NP encBits) hSub)
  rw [Set.not_subset] at hnotSub
  obtain ⟨L, hLNP, hLnotP⟩ := hnotSub
  obtain ⟨p, V, hVc, hVer⟩ := Cslib.Complexity.mem_NP.1 hLNP
  refine ⟨decisionFlagSearch L, fun x ↦ ⟨[false], Or.inl rfl⟩, ?_, ?_⟩
  · let M (xw : List Bool × List Bool) : Option (List Bool) :=
      some (if V xw then [true] else [false])
    have hMc : ComputableInPolyTime M (encPair encBits encBits) (encOption encBits) :=
      (ComputableInPolyTime.optionSome encBits).comp
        (ComputableInPolyTime.ite' hVc (ComputableInPolyTime.const [true])
          (ComputableInPolyTime.const [false]))
    refine ⟨p, M, hMc, fun x ↦ ⟨fun _ ↦ ⟨?_, ?_⟩, fun hnot ↦ False.elim (hnot ⟨[false],
      Or.inl rfl⟩)⟩⟩
    · refine ⟨List.replicate (p.eval (encBits x).length) false, List.length_replicate, ?_⟩
      simp [M]
    · intro w y hwlen hM
      dsimp only [M] at hM
      cases hM
      split_ifs with hv
      · exact Or.inr ⟨rfl, (hVer x).2 ⟨w, hwlen, hv⟩⟩
      · exact Or.inl rfl
  · intro hFNP
    obtain ⟨_, W, hWc, hW⟩ := Cslib.Complexity.mem_FNP.1 hFNP
    apply hLnotP
    refine Cslib.Complexity.mem_P.2 ⟨fun x ↦ W (x, [true]),
      hWc.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const [true])), fun x ↦ ?_⟩
    rw [← hW x [true]]
    simp [decisionFlagSearch]

end CslibFrontier.Computability.Complexity
