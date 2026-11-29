module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Nondeterministic.PartitionCover
import CslibFrontier.Computability.Communication.Operations
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Quadratic deterministic communication upper bound from partition covers

This module proves that every Boolean function `f : X → Y → Bool` admitting a disjoint
`z`-monochromatic rectangle cover (`IsPartitionCover z`) of size `S` has deterministic
communication complexity at most `(Nat.log 2 S + 1) * (Nat.clog 2 S + 3)`.

The protocol implements the recursive degree-halving strategy on the row-intersection graph of
the `S` monochromatic rectangles: at each round, Alice and Bob check whether one of them holds a
rectangle whose row-intersection (or column-disjointness) neighborhood contains at most half of
the remaining active rectangles, send its `⌈log₂ S⌉`-bit index, test membership on the other
side, and otherwise halve the active set of candidate rectangles. Because distinct rectangles in
a partition cover cannot share both a row and a column, whenever a valid rectangle exists at
least one of the two parties has a halving move.

## Main results

- `CslibFrontier.Communication.Nondeterministic.ecomplexityFun_le_of_isPartitionCover`:
  deterministic communication complexity bound from an explicit `Fin S`-indexed partition cover.
- `CslibFrontier.Communication.Nondeterministic.ecomplexityFun_le_of_partitionCoverNumberFun_le`:
  corollary stated directly in terms of `partitionCoverNumberFun`.
-/

open Cslib
open Cslib.Communication
open Cslib.Communication.Nondeterministic

namespace CslibFrontier.Communication.Nondeterministic

public section

/-- Every Boolean function `f : X → Y → Bool` admitting a disjoint `z`-monochromatic rectangle
cover of size `S` has deterministic communication complexity at most
`(Nat.log 2 S + 1) * (Nat.clog 2 S + 3)`. -/
theorem ecomplexityFun_le_of_isPartitionCover {X Y : Type*} {z : Bool}
    {f : X → Y → Bool} {S : ℕ} {C : Fin S → Set X × Set Y}
    (hC : IsPartitionCover z (fun x y b => f x y = b) Set.univ Set.univ C) :
    Protocol.ecomplexityFun f ≤ ((Nat.log 2 S + 1) * (Nat.clog 2 S + 3) : ℕ) := by
  classical
  cases S with
  | zero =>
    refine (Protocol.ecomplexityFun_le_depth (p := Protocol.output (!z)) ?_).trans (by simp)
    funext x y
    cases hfz : (f x y == z) with
    | false =>
      cases z <;> cases hf : f x y <;> simp_all
    | true =>
      have hf : f x y = z := beq_iff_eq.mp hfz
      have hne : f x y ≠ !z := by rw [hf]; cases z <;> decide
      obtain ⟨r, _, _⟩ := hC.2 x trivial y trivial hne
      exact Fin.elim0 r
  | succ S' =>
    let S := S' + 1
    have hS_pos : 0 < S := Nat.succ_pos S'
    have : Nonempty (Fin S) := ⟨⟨0, hS_pos⟩⟩
    let kbits : ℕ := Nat.clog 2 S
    obtain ⟨enc⟩ : Nonempty (Fin S ↪ BitString kbits) :=
      Function.Embedding.nonempty_of_card_le (by
        rw [Fintype.card_fin, BitString.card]
        exact Nat.le_pow_clog one_lt_two S)
    let dec : BitString kbits → Fin S := Function.invFun enc
    have hdec : ∀ r : Fin S, dec (enc r) = r := Function.leftInverse_invFun enc.injective
    let rowAdj (r r' : Fin S) : Prop := ∃ x : X, x ∈ (C r).1 ∧ x ∈ (C r').1
    let rowNbr (U : Finset (Fin S)) (r : Fin S) : Finset (Fin S) :=
      U.filter fun r' => rowAdj r r'
    let nonRowNbr (U : Finset (Fin S)) (r : Fin S) : Finset (Fin S) :=
      U.filter fun r' => ¬ rowAdj r r'
    have hsum_deg : ∀ U r, (rowNbr U r).card + (nonRowNbr U r).card = U.card := fun U r =>
      Finset.card_filter_add_card_filter_not (s := U) (p := fun r' => rowAdj r r')
    have hdisj_col : ∀ r r' y, y ∈ (C r).2 → y ∈ (C r').2 → r' ≠ r → ¬ rowAdj r r' := by
      rintro r r' y hy hy' hne ⟨x, hx, hx'⟩
      have hfz : f x y = z := hC.1 r x trivial hx y trivial hy
      have hnez : f x y ≠ !z := by rw [hfz]; cases z <;> decide
      obtain ⟨w, _, huniq⟩ := hC.2 x trivial y trivial hnez
      have h1 : r = w := huniq r ⟨hx, hy⟩
      have h2 : r' = w := huniq r' ⟨hx', hy'⟩
      exact hne (h2.trans h1.symm)
    have hrec : ∀ (n : ℕ) (U : Finset (Fin S)), U.card ≤ n →
        ∃ p : Protocol X Y Bool,
          (∀ x y, p.run x y = z ↔ ∃ r ∈ U, x ∈ (C r).1 ∧ y ∈ (C r).2) ∧
          p.depth ≤ if U.card = 0 then 0 else (Nat.log 2 U.card + 1) * (kbits + 3) := by
      intro n
      induction n with
      | zero =>
        intro U hU
        have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hU)
        refine ⟨Protocol.output (!z), fun x y => ?_, by simp [hU0, Protocol.depth]⟩
        simp only [Protocol.run, hU0, Finset.notMem_empty, false_and, exists_false, iff_false]
        cases z <;> decide
      | succ n ih =>
        intro U hU
        by_cases hU0 : U.card = 0
        · have hUe : U = ∅ := Finset.card_eq_zero.mp hU0
          refine ⟨Protocol.output (!z), fun x y => ?_, by simp [hU0, Protocol.depth]⟩
          simp only [Protocol.run, hUe, Finset.notMem_empty, false_and, exists_false, iff_false]
          cases z <;> decide
        · have hU_pos : 1 ≤ U.card := Nat.pos_of_ne_zero hU0
          let aliceHas (x : X) : Prop :=
            ∃ r ∈ U, x ∈ (C r).1 ∧ (rowNbr U r).card ≤ U.card / 2
          let bobHas (y : Y) : Prop :=
            ∃ r ∈ U, y ∈ (C r).2 ∧ (nonRowNbr U r).card ≤ U.card / 2
          let alicePick (x : X) : Fin S :=
            if h : aliceHas x then Classical.choose h else ⟨0, hS_pos⟩
          let bobPick (y : Y) : Fin S :=
            if h : bobHas y then Classical.choose h else ⟨0, hS_pos⟩
          have haliceSub : ∀ r : Fin S, (rowNbr U r).card ≤ U.card / 2 →
              ∃ p : Protocol X Y Bool,
                (∀ x y, p.run x y = z ↔ ∃ r' ∈ rowNbr U r, x ∈ (C r').1 ∧ y ∈ (C r').2) ∧
                p.depth ≤ (if (rowNbr U r).card = 0 then 0
                  else (Nat.log 2 (rowNbr U r).card + 1) * (kbits + 3)) :=
            fun r hr => ih (rowNbr U r) (by omega)
          have hbobSub : ∀ r : Fin S, (nonRowNbr U r).card ≤ U.card / 2 →
              ∃ p : Protocol X Y Bool,
                (∀ x y, p.run x y = z ↔ ∃ r' ∈ nonRowNbr U r, x ∈ (C r').1 ∧ y ∈ (C r').2) ∧
                p.depth ≤ (if (nonRowNbr U r).card = 0 then 0
                  else (Nat.log 2 (nonRowNbr U r).card + 1) * (kbits + 3)) :=
            fun r hr => ih (nonRowNbr U r) (by omega)
          let pAliceCont (m : BitString kbits) : Protocol X Y Bool :=
            let r := dec m
            Protocol.bob (fun y => decide (y ∈ (C r).2))
              (if h : (rowNbr U r).card ≤ U.card / 2 then Classical.choose (haliceSub r h)
                else Protocol.output (!z))
              (Protocol.output z)
          let pBobCont (m : BitString kbits) : Protocol X Y Bool :=
            let r := dec m
            Protocol.alice (fun x => decide (x ∈ (C r).1))
              (if h : (nonRowNbr U r).card ≤ U.card / 2 then Classical.choose (hbobSub r h)
                else Protocol.output (!z))
              (Protocol.output z)
          let pA : Protocol X Y Bool :=
            Protocol.aliceSend kbits (fun x => enc (alicePick x)) pAliceCont
          let pB : Protocol X Y Bool :=
            Protocol.bob (fun y => decide (bobHas y))
              (Protocol.output (!z))
              (Protocol.bobSend kbits (fun y => enc (bobPick y)) pBobCont)
          let p : Protocol X Y Bool :=
            Protocol.alice (fun x => decide (aliceHas x)) pB pA
          have hhalf_bound : ∀ c : ℕ, c ≤ U.card / 2 →
              (if c = 0 then 0 else (Nat.log 2 c + 1) * (kbits + 3)) + (kbits + 3) ≤
                (Nat.log 2 U.card + 1) * (kbits + 3) := by
            intro c hc
            split_ifs with hc0
            · simp only [zero_add]
              exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
            · have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc0
              have hU2 : 2 ≤ U.card := by omega
              have hlog_le : Nat.log 2 c ≤ Nat.log 2 (U.card / 2) := Nat.log_mono_right hc
              have hlog_div : Nat.log 2 (U.card / 2) + 1 = Nat.log 2 U.card := by
                have h1 : 1 ≤ Nat.log 2 U.card := by
                  rw [Nat.le_log_iff_pow_le one_lt_two (by omega)]; omega
                rw [Nat.log_div_base]; omega
              have hstep : Nat.log 2 c + 2 ≤ Nat.log 2 U.card + 1 := by omega
              calc (Nat.log 2 c + 1) * (kbits + 3) + (kbits + 3)
                  = (Nat.log 2 c + 2) * (kbits + 3) := by ring
                _ ≤ (Nat.log 2 U.card + 1) * (kbits + 3) := Nat.mul_le_mul_right _ hstep
          refine ⟨p, fun x y => ?_, ?_⟩
          · dsimp only [p]
            rw [Protocol.run]
            by_cases hA : aliceHas x
            · simp only [decide_eq_true hA, Bool.cond_true, pA, Protocol.run_aliceSend, pAliceCont,
                hdec]
              rw [Protocol.run]
              have hrA := Classical.choose_spec hA
              have hpick : alicePick x = Classical.choose hA := by
                simp only [alicePick, hA, ↓reduceDIte]
              rw [hpick]
              set r := Classical.choose hA
              rcases hrA with ⟨hrU, hxr, hdeg⟩
              by_cases hyr : y ∈ (C r).2
              · simp only [decide_eq_true hyr, Bool.cond_true, Protocol.run, true_iff]
                exact ⟨r, hrU, hxr, hyr⟩
              · simp only [decide_eq_false hyr, Bool.cond_false, hdeg, ↓reduceDIte]
                rw [(Classical.choose_spec (haliceSub r hdeg)).1 x y]
                constructor
                · rintro ⟨r', hr', hxr', hyr'⟩
                  exact ⟨r', (Finset.mem_filter.mp hr').1, hxr', hyr'⟩
                · rintro ⟨r', hr'U, hxr', hyr'⟩
                  exact ⟨r', Finset.mem_filter.mpr ⟨hr'U, ⟨x, hxr, hxr'⟩⟩, hxr', hyr'⟩
            · simp only [decide_eq_false hA, Bool.cond_false, pB, Protocol.run]
              by_cases hB : bobHas y
              · simp only [decide_eq_true hB, Bool.cond_true, Protocol.run_bobSend, pBobCont, hdec,
                  Protocol.run]
                have hrB := Classical.choose_spec hB
                have hpick : bobPick y = Classical.choose hB := by
                  simp only [bobPick, hB, ↓reduceDIte]
                rw [hpick]
                set r := Classical.choose hB
                rcases hrB with ⟨hrU, hyr, hdeg⟩
                by_cases hxr : x ∈ (C r).1
                · simp only [decide_eq_true hxr, Bool.cond_true, true_iff]
                  exact ⟨r, hrU, hxr, hyr⟩
                · simp only [decide_eq_false hxr, Bool.cond_false, hdeg, ↓reduceDIte]
                  rw [(Classical.choose_spec (hbobSub r hdeg)).1 x y]
                  constructor
                  · rintro ⟨r', hr', hxr', hyr'⟩
                    exact ⟨r', (Finset.mem_filter.mp hr').1, hxr', hyr'⟩
                  · rintro ⟨r', hr'U, hxr', hyr'⟩
                    have hne : r' ≠ r := fun heq => hxr (heq ▸ hxr')
                    exact ⟨r', Finset.mem_filter.mpr ⟨hr'U, hdisj_col r r' y hyr hyr' hne⟩,
                      hxr', hyr'⟩
              · simp only [decide_eq_false hB, Bool.cond_false]
                have hnez : (!z) ≠ z := by cases z <;> decide
                simp only [hnez, false_iff]
                rintro ⟨r, hrU, hxr, hyr⟩
                have hsum := hsum_deg U r
                have hgtA : ¬ (rowNbr U r).card ≤ U.card / 2 := fun hle => hA ⟨r, hrU, hxr, hle⟩
                have hgtB : ¬ (nonRowNbr U r).card ≤ U.card / 2 := fun hle => hB ⟨r, hrU, hyr, hle⟩
                omega
          · simp only [hU0, ↓reduceIte]
            dsimp only [p, Protocol.depth]
            have hbase : kbits + 3 ≤ (Nat.log 2 U.card + 1) * (kbits + 3) :=
              Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
            have hpA : pA.depth + 1 ≤ (Nat.log 2 U.card + 1) * (kbits + 3) := by
              have hcont : ∀ m : BitString kbits,
                  (pAliceCont m).depth ≤
                    ((Nat.log 2 U.card + 1) * (kbits + 3) - (kbits + 1)) := by
                intro m
                by_cases hdeg : (rowNbr U (dec m)).card ≤ U.card / 2
                · simp only [pAliceCont, hdeg, ↓reduceDIte, Protocol.depth]
                  have hsub := (Classical.choose_spec (haliceSub (dec m) hdeg)).2
                  have hb := hhalf_bound (rowNbr U (dec m)).card hdeg
                  omega
                · simp only [pAliceCont, hdeg, ↓reduceDIte, Protocol.depth]
                  omega
              have h1 : pA.depth ≤ kbits + ((Nat.log 2 U.card + 1) * (kbits + 3) - (kbits + 1)) :=
                Protocol.depth_aliceSend_le (msg := fun x => enc (alicePick x)) hcont
              omega
            have hpB : pB.depth + 1 ≤ (Nat.log 2 U.card + 1) * (kbits + 3) := by
              dsimp only [pB, Protocol.depth]
              have hcont : ∀ m : BitString kbits,
                  (pBobCont m).depth ≤
                    ((Nat.log 2 U.card + 1) * (kbits + 3) - (kbits + 2)) := by
                intro m
                by_cases hdeg : (nonRowNbr U (dec m)).card ≤ U.card / 2
                · simp only [pBobCont, hdeg, ↓reduceDIte, Protocol.depth]
                  have hsub := (Classical.choose_spec (hbobSub (dec m) hdeg)).2
                  have hb := hhalf_bound (nonRowNbr U (dec m)).card hdeg
                  omega
                · simp only [pBobCont, hdeg, ↓reduceDIte, Protocol.depth]
                  omega
              have h1 := Protocol.depth_bobSend_le (msg := fun y => enc (bobPick y)) hcont
              omega
            omega
    obtain ⟨p, hp_run, hp_dep⟩ := hrec S Finset.univ (by simp [S])
    have hrun : p.run = f := by
      funext x y
      have hiff : p.run x y = z ↔ f x y = z := by
        rw [hp_run x y]
        constructor
        · rintro ⟨r, _, hxr, hyr⟩
          exact hC.1 r x trivial hxr y trivial hyr
        · intro hf
          have hne : f x y ≠ !z := by rw [hf]; cases z <;> decide
          obtain ⟨r, ⟨hxr, hyr⟩, _⟩ := hC.2 x trivial y trivial hne
          exact ⟨r, Finset.mem_univ r, hxr, hyr⟩
      cases z <;> cases hp' : p.run x y <;> cases hf' : f x y <;> simp_all
    refine (Protocol.ecomplexityFun_le_depth hrun).trans ?_
    have hcard : (Finset.univ : Finset (Fin S)).card = S := by simp
    simp only [hcard, show S ≠ 0 by omega, ↓reduceIte] at hp_dep
    exact Nat.cast_le.mpr hp_dep

/-- Corollary of `ecomplexityFun_le_of_isPartitionCover` stated directly via
`partitionCoverNumberFun`. -/
theorem ecomplexityFun_le_of_partitionCoverNumberFun_le {X Y : Type*} {z : Bool}
    {f : X → Y → Bool} {S : ℕ}
    (hS : partitionCoverNumberFun z f Set.univ Set.univ ≤ S) :
    Protocol.ecomplexityFun f ≤ ((Nat.log 2 S + 1) * (Nat.clog 2 S + 3) : ℕ) := by
  obtain ⟨C, hC⟩ := partitionCoverNumber_le_iff.mp hS
  exact ecomplexityFun_le_of_isPartitionCover hC

end

end CslibFrontier.Communication.Nondeterministic
