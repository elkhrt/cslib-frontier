/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Classes.Defs
public import CslibFrontier.Computability.Communication.Classes.Inclusions
public import CslibFrontier.Computability.Communication.Classes.LowerBounds
public import CslibFrontier.Computability.Communication.Classes.CorruptionSeparations
public import CslibFrontier.Computability.Communication.Classes.LiftingTransfer

/-!
# Structural landscape of communication complexity classes between `P^cc` and `NP^cc`

This module is the top-level synthesis for the structural landscape of two-party communication
complexity classes between `P^cc` and `NP^cc`, together with surrounding randomized, counting,
postselected, alternating, and total-search classes. It re-exports and combines:

* **Class definitions and library bridges** (`Classes.Defs`): `P^cc`, `NP^cc`, `coNP^cc`, `UP^cc`,
  `FewP_a^cc`, `US^cc`, `⊕P^cc`, `DP^cc`, `coDP^cc`, `P^{NP[1],cc}`, `ZPP^{NP[1],cc}`, `ZPP^cc`,
  `RP^cc`, `coRP^cc`, `BPP^cc`, `MA^cc`, `AM^cc`, `SBP^cc`, `PostBPP^cc`, `UPostBPP_□^cc`,
  `PP^cc`, `UPP_□^cc`, `S_2^cc`, and `TFNP^cc`, composed with `Cslib.Communication.Protocol`,
  `Nondeterministic.HasCover`, `Nondeterministic.IsPartitionCover`, and `PublicCoin`.
* **Structural inclusions** (`Classes.Inclusions`): deterministic, unambiguous, bounded-ambiguity,
  difference, oracle, randomized, Arthur–Merlin, `SBP^cc`, postselection, symmetric-alternation,
  and `TFNP^cc` inclusions, including the total-function collapse `NP^cc ∩ coNP^cc = P^cc`.
* **Fooling-set, matrix-rank, discrepancy, and unbiased-rectangle lower bounds**
  (`Classes.LowerBounds`): unconditional separations on equality, non-equality, set intersection,
  set disjointness, pair non-equality, partial `Which-EQ`, inner product modulo 2, and composed
  majority `MAJ ∘ IP`.
* **Combined corruption + `1`-monochromatic lower bounds** (`Classes.CorruptionSeparations`):
  bridge to `Cslib.Communication.Corrupted`, necessity of both halves, and exponential separations
  `US^cc ⊈ ZPP^{NP[1],cc} ∪ coDP^cc` (`Unique-Inter`) and `MA^cc ⊈ ZPP^{NP[1],cc}` (`Block-EQ`).
* **Query-to-communication lifting transfers** (`Classes.LiftingTransfer`): inner-product and
  index-gadget lifting of deterministic decision trees, randomized decision trees, and query
  certificate covers, yielding lifted separations `OR_n ∘ IP_b^n ∈ NP^cc \ P^cc`,
  `AND_n ∘ IP_b^n ∈ coNP^cc \ P^cc`, `PHP_k ∘ IP_b ∈ TFNP^cc \ P^cc`,
  `OR_n ∘ IND_m^n ∈ NP^cc \ BPP^cc`, and `PARITY_n ∘ IP_b^n ∈ ⊕P^cc \ (PP^cc ∪ BPP^cc)`.

## Main results

* `Cslib.Communication.Classes.communication_inclusion_landscape`: unified summary of structural
  inclusions across all formalized communication complexity classes.
* `Cslib.Communication.Classes.communication_separation_landscape`: unified summary of
  unconditional quantitative class separations.
* `Cslib.Communication.Classes.communication_lifting_landscape`: unified summary of deterministic
  and randomized query-to-communication lifting transfers and lifted class separations.
* `Cslib.Communication.Classes.landscape_concrete_nonvacuity_witnesses`: concrete instantiated
  witnesses establishing non-vacuity across all benchmark families and lower-bound interfaces.
-/

@[expose] public section

namespace Cslib.Communication.Classes

open Cslib.Communication

/-- **Unified structural inclusion landscape** for communication complexity classes between `P^cc`
and `NP^cc` and their surrounding randomized, counting, postselected, alternating, and total-search
classes. -/
theorem communication_inclusion_landscape :
    -- Deterministic, unambiguous, bounded-ambiguity, parity, and unique-witness hierarchy
    (∀ {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
        (P : Protocol X Y Bool) (F : CommProb X Y),
      ComputesDet P F → ComputesUP (detToRectFamily P) F) ∧
    (∀ {X Y : Type} [DecidableEq X] [DecidableEq Y] {a k : ℕ}
        (PiFam : RectFamily X Y k) (F : CommProb X Y),
      1 ≤ a → ComputesUP PiFam F → ComputesFewP a PiFam F) ∧
    (∀ {X Y : Type} [DecidableEq X] [DecidableEq Y] {a k : ℕ}
        (PiFam : RectFamily X Y k) (F : CommProb X Y),
      ComputesFewP a PiFam F → ComputesNP PiFam F) ∧
    (∀ {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
        (PiFam : RectFamily X Y k) (F : CommProb X Y),
      ComputesUP PiFam F → ComputesUS PiFam F ∧ ComputesParityP PiFam F) ∧
    -- Total-function collapse `NP^cc ∩ coNP^cc ⊆ P^cc`
    (∀ {X Y : Type} [DecidableEq X] [DecidableEq Y]
        {k₁ k₀ : ℕ} (PiFam1 : RectFamily X Y k₁) (PiFam0 : RectFamily X Y k₀)
        (F : X → Y → Bool),
      ComputesNP PiFam1 (CommProb.ofTotal F) →
      ComputesCoNP PiFam0 (CommProb.ofTotal F) →
      ∃ P : Protocol X Y Bool,
        P.depth ≤ (k₀ + 1) * (k₁ + 2) ∧ ComputesDet P (CommProb.ofTotal F)) ∧
    -- Difference, single-oracle, postselection, `SBP^cc`, `AM^cc`, and `S_2^cc` inclusions
    (∀ {X Y : Type} {r s c : ℕ}
        {PiFam : Fin (2 ^ r) → Protocol X Y Bool} {F : CommProb X Y},
      (∀ ω, (PiFam ω).depth ≤ c) →
      ComputesSBP (unifCoinWeight r) PiFam F ((1 : ℝ) / (2 ^ s : ℝ)) →
      ∃ PiFamPost : Fin (2 ^ (3 * r + 3 * s + 4)) → Protocol X Y TernaryOut,
        (∀ ω, (PiFamPost ω).depth ≤ 3 * c) ∧ ComputesPostBPP PiFamPost F) ∧
    (∀ {X Y : Type} [DecidableEq X] [DecidableEq Y] {R k c : ℕ}
        (PiFam : Fin (2 ^ R) → PNP1Protocol X Y TernaryOut k) (F : CommProb X Y),
      (∀ r, (PiFam r).base.depth ≤ c) →
      ComputesZPPNP1 (unifCoinWeight R) PiFam F (1 / 4 : ℝ) →
      ∃ PiFamPost : Fin (2 ^ (R + k + 3)) → Protocol X Y TernaryOut,
        (∀ ω, (PiFamPost ω).depth ≤ c + 2) ∧ ComputesPostBPP PiFamPost F) ∧
    (∀ {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {r c : ℕ}
        (PiFam : Fin (2 ^ r) → Protocol X Y TernaryOut) (F : CommProb X Y),
      (∀ ω, (PiFam ω).depth ≤ c) → ComputesPostBPP PiFam F →
      ∃ (w : Fin (2 ^ (r + c)) → ℝ) (L : LabeledRectFamily X Y (r + c)),
        ComputesUPostBPPRect w L F) ∧
    (∀ {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {k : ℕ}
        (PiFam : DPProtocol X Y k) (F : CommProb X Y),
      ComputesDP PiFam F →
      ∃ (w : Fin (2 ^ (k + 2)) → ℝ) (L : LabeledRectFamily X Y (k + 2)),
        ComputesUPostBPPRect w L F) ∧
    (∀ {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {r b c : ℕ},
      1 ≤ r →
      ∀ (PiFam : BitString r → Protocol X Y Bool) (F : CommProb X Y),
        8 * (r + 1) * b ≤ 2 ^ r →
        (∀ v, (PiFam v).depth ≤ c) →
        (∀ x y, F.dom x y = true →
          (Finset.univ.filter fun v => (PiFam v).run x y ≠ F.val x y).card ≤ b) →
        (∀ coin, (bppToZPPNP1 (c := c) PiFam coin).base.depth ≤ c) ∧
        ComputesZPPNP1 (unifCoinWeight ((r + 1) * r))
          (bppToZPPNP1 (c := c) PiFam) F (1 / 4 : ℝ)) ∧
    -- Total search `TFNP^cc` inclusions
    (∀ {X Y O : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
        (P : Protocol X Y O) (R : X → Y → O → Prop) (defaultOut : O),
      (∀ x y, R x y (P.run x y)) → ComputesTFNP (detToTFNP P defaultOut) R) ∧
    (∀ {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
        (PiFam : TFNPProtocol X Y Bool k) (F : X → Y → Bool),
      ComputesTFNP PiFam (fun x y b => b = F x y) →
      ∃ PiFam1 PiFam0 : RectFamily X Y k,
        ComputesNP PiFam1 (CommProb.ofTotal F) ∧ ComputesCoNP PiFam0 (CommProb.ofTotal F)) := by
  refine ⟨fun P F h => det_to_up h, fun PiFam F ha h => up_to_fewP ha h,
    fun PiFam F h => (fewP_to_np_and_sharpness PiFam F).1 h,
    fun PiFam F h => up_to_us_and_parityP h,
    fun _ _ _ h1 h0 => total_np_inter_conp_to_det h1 h0,
    fun hd h => sbp_to_postBPP hd h,
    fun PiFam F hd h => zppNP1_to_postBPP PiFam F hd h,
    fun PiFam F hd h => ⟨_, _, postBPP_to_upostBPPRect PiFam F hd h⟩,
    fun _ _ h => ⟨_, _, dp_to_upostBPPRect h⟩,
    fun hr PiFam F hrb hd hBPP => bpp_to_zppNP1 hr PiFam F hrb hd hBPP,
    fun _ _ defaultOut h => det_to_tfnp (fun x _ y _ => h x y) defaultOut,
    fun _ _ h => ⟨_, _, tfnp_to_np_and_conp h⟩⟩

/-- **Unified unconditional separation landscape** for communication complexity classes:
1. Fooling-set and matrix-rank separations on `EQ_n`, `NEQ_n`, `INTER_n`, `DISJ_n`, `PairNEQ_m`,
   and partial `Which-EQ_m` (`NP^cc ≠ coNP^cc`, `RP^cc ⊈ coNP^cc ∪ ⊕P^cc ∪ US^cc`,
   `FewP_2^cc ⊈ UP^cc`, `ZPP^cc ∩ NP^cc ∩ coNP^cc ⊈ ⊕P^cc ∪ UP^cc`);
2. Discrepancy and unbiased-rectangle separations on `IP_n`
   (`⊕P^cc ⊈ PP^cc ∪ BPP^cc ∪ UPostBPP_□^cc`);
3. Corruption + `1`-monochromatic separations on `Unique-Inter` and `Block-EQ`
   (`US^cc ⊈ ZPP^{NP[1],cc} ∪ coDP^cc` and `MA^cc ⊈ ZPP^{NP[1],cc}`). -/
theorem communication_separation_landscape :
    -- (1) `EQ_n` / `NEQ_n` fooling-set and `RP^cc` vs `coNP^cc`, `⊕P^cc`, `US^cc`
    (∀ n : ℕ, 1 ≤ n →
      (∀ ω, (neqRPProto n ω).depth ≤ 2) ∧
      ComputesRP (unifCoinWeight n) (neqRPProto n) (CommProb.ofTotal (neqFunc n)) ∧
      (∀ {k : ℕ} (PiFam : RectFamily (BitString n) (BitString n) k),
        ComputesCoNP PiFam (CommProb.ofTotal (neqFunc n)) → 2 ^ n ≤ 2 ^ k) ∧
      (∀ {k : ℕ} (PiFam : RectFamily (BitString n) (BitString n) k),
        ComputesParityP PiFam (CommProb.ofTotal (neqFunc n)) → 2 ^ n ≤ 2 ^ k) ∧
      (∀ {k : ℕ} (PiFam : RectFamily (BitString n) (BitString n) k),
        ComputesUS PiFam (CommProb.ofTotal (neqFunc n)) → 2 ^ n - 1 ≤ 2 ^ k)) ∧
    -- (2) Constant-ambiguity `FewP_2^cc ⊈ UP^cc` with quadratic rank converse
    ((∀ {m k : ℕ} (hk : m ≤ 2 ^ k),
        ComputesFewP 2 (pairNeqFewP2Family hk) (CommProb.ofTotal (pairNeqFunc m))) ∧
     (∀ {m k' : ℕ}, 3 ≤ m →
        ∀ PiFam : RectFamily (PairSub m) (PairSub m) k',
          ComputesUP PiFam (CommProb.ofTotal (pairNeqFunc m)) → Nat.choose m 2 ≤ 2 ^ k')) ∧
    -- (3) Partial-problem separation `ZPP^cc ∩ NP^cc ∩ coNP^cc ⊈ ⊕P^cc ∪ UP^cc`
    (∀ m : ℕ, 1 ≤ m →
      (∃ (w : (Fin (2 ^ m) × Fin (2 ^ m)) × (Fin (2 ^ m) × Fin (2 ^ m)) → ℝ)
          (PiFam : (Fin (2 ^ m) × Fin (2 ^ m)) × (Fin (2 ^ m) × Fin (2 ^ m)) →
            Protocol (BitString m × BitString m) (BitString m × BitString m) TernaryOut),
        (∀ c, (PiFam c).depth ≤ 8) ∧ ComputesZPP w PiFam (whichEqProb m)) ∧
      (∀ {k : ℕ} (PiFam : RectFamily (BitString m × BitString m) (BitString m × BitString m) k),
        (ComputesParityP PiFam (whichEqProb m) ∨ ComputesUP PiFam (whichEqProb m)) →
        2 ^ (m - 1) - 1 ≤ 2 ^ k)) ∧
    -- (4) `⊕P^cc ⊈ PP^cc ∪ BPP^cc ∪ UPostBPP_□^cc` via `IP_{2m}`
    (∀ m : ℕ,
      (∀ {k : ℕ} (hk : 2 * m ≤ 2 ^ k),
        ComputesParityP (interRectFamily hk) (CommProb.ofTotal (ip2Func (2 * m)))) ∧
      (∀ {Ω : Type} [Fintype Ω] {c : ℕ} (w : Ω → ℝ)
          (PiFam : Ω → Protocol (BitString (2 * m)) (BitString (2 * m)) Bool),
        (∀ ω, (PiFam ω).depth ≤ c) →
        ComputesBPP w PiFam (CommProb.ofTotal (ip2Func (2 * m))) →
        2 * m ≤ 2 * (c + 1)) ∧
      (∀ {r c : ℕ} (PiFam : Fin (2 ^ r) → Protocol (BitString (2 * m)) (BitString (2 * m)) Bool),
        (∀ ω, (PiFam ω).depth ≤ c) →
        ComputesPP PiFam (CommProb.ofTotal (ip2Func (2 * m))) →
        2 * m ≤ 2 * (r + c)) ∧
      (∀ {k : ℕ} (w : Fin (2 ^ k) → ℝ) (PiFam : LabeledRectFamily (BitString (2 * m))
          (BitString (2 * m)) k),
        ComputesUPostBPPRect w PiFam (CommProb.ofTotal (ip2Func (2 * m))) →
        2 ^ m < 12 * 4 ^ k ∧ m ≤ 2 * k + 3)) ∧
    -- (5) `US^cc ⊈ ZPP^{NP[1],cc} ∪ coDP^cc` via `Unique-Inter`
    (∀ s : ℕ, 1 ≤ s →
      (∀ {k : ℕ} (hk : 128 * s - 1 ≤ 2 ^ k),
        ComputesUS (interRectFamily hk) (CommProb.ofTotal (uniqueInterFunc (128 * s - 1)))) ∧
      (∀ {Ω : Type} [Fintype Ω] {k c : ℕ} (w : Ω → ℝ)
          (PiFam : Ω → PNP1Protocol (BitString (128 * s - 1))
            (BitString (128 * s - 1)) TernaryOut k),
        (∀ ω, (PiFam ω).base.depth ≤ c) →
        ComputesZPPNP1 w PiFam (CommProb.ofTotal (uniqueInterFunc (128 * s - 1)))
          (1 / 2050 : ℝ) →
        2 ^ s ≤ 73872000 * s ^ 2 * 2 ^ (c + k)) ∧
      (∀ {k : ℕ} (PiFam : DPProtocol (BitString (128 * s - 1)) (BitString (128 * s - 1)) k),
        ComputesCoDP PiFam (CommProb.ofTotal (uniqueInterFunc (128 * s - 1))) →
        2 ^ s ≤ 36900000 * s ^ 2 * 4 ^ k)) ∧
    -- (6) `MA^cc ⊈ ZPP^{NP[1],cc}` via `Block-EQ`
    (∀ s : ℕ, 1 ≤ s →
      let m := 128 * s - 1
      let b := 8 + s
      (∀ {k : ℕ}, m ≤ 2 ^ k →
        ∃ (w : Fin (2 ^ b) × Fin (2 ^ b) → ℝ)
          (PiFam : Fin (2 ^ k) → Fin (2 ^ b) × Fin (2 ^ b) →
            Protocol (Fin m → BitString b) (Fin m → BitString b) Bool),
          (∀ idx coin, (PiFam idx coin).depth ≤ 4) ∧
          ComputesMA w PiFam (CommProb.ofTotal (blockEqFunc m b))) ∧
      (∀ {Ω : Type} [Fintype Ω] {k c : ℕ} (w : Ω → ℝ)
          (PiFam : Ω → PNP1Protocol (Fin m → BitString b) (Fin m → BitString b) TernaryOut k),
        (∀ ω, (PiFam ω).base.depth ≤ c) →
        ComputesZPPNP1 w PiFam (CommProb.ofTotal (blockEqFunc m b)) (1 / 2050 : ℝ) →
        2 ^ s ≤ 73872000 * s ^ 2 * 2 ^ (c + k))) := by
  refine ⟨fun n hn => ?_, ⟨fewP2_vs_up_separation_and_quadratic_converse.1,
      fewP2_vs_up_separation_and_quadratic_converse.2.1⟩,
    fun m hm => ⟨(whichEq_zpp_vs_parityP_and_up m hm).1, (whichEq_zpp_vs_parityP_and_up m hm).2.2⟩,
    fun m => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · have hrp := neq_rp_two_bits n
    have hf := eq_and_disj_fooling_sets n
    have hflb := foolingSet_np_conp_det_lb (CommProb.ofTotal (neqFunc n))
    refine ⟨hrp.1, hrp.2, fun PiFam hCo => ?_, fun PiFam hPar => ?_, fun PiFam hUS => ?_⟩
    · have hle := hflb.2.1 PiFam _ hf.2.2.1 hCo
      rwa [hf.1] at hle
    · have hrk := (up_and_parityP_rank_lb PiFam (neqFunc n)).2 hPar
      have hfull := (neqMatrix_full_rank_rat_and_zmod2.2 n hn).2
      omega
    · exact us_neq_rank_lb PiFam hUS
  · have hip := ip2_discrepancy_and_parityP_vs_pp_separation (2 * m)
    have hupost := ip2_parityP_vs_upostBPPRect_separation m
    exact ⟨hip.1, hip.2.2.2, hip.2.2.1, hupost.2⟩
  · exact ⟨fun hk => us_not_sub_zppNP1_and_coDP.1 hk,
      (us_not_sub_zppNP1_and_coDP.2 s hs).1, (us_not_sub_zppNP1_and_coDP.2 s hs).2⟩
  · exact ⟨fun hk => ma_not_sub_zppNP1.1 (by omega) hk, (ma_not_sub_zppNP1.2 s hs).2.2⟩

/-- **Unified query-to-communication lifting landscape**:
1. Deterministic `IP_b` lifting transfers for `OR_n` (`NP^cc \ P^cc`), `AND_n` (`coNP^cc \ P^cc`),
   and `PHP_k` (`TFNP^cc \ P^cc`);
2. Randomized `IND_m` lifting upper bound (`BPP^dt → BPP^cc`) and lifted separations
   `OR_n ∘ IND_m^n ∈ NP^cc \ BPP^cc` and `PARITY_n ∘ IP_b^n ∈ ⊕P^cc \ (PP^cc ∪ BPP^cc)`. -/
theorem communication_lifting_landscape :
    -- (1) `OR_n ∘ IP_b^n ∈ NP^cc \ P^cc`
    ((∀ {n b k : ℕ}, 1 ≤ n → n ≤ 2 ^ k →
        ∃ PiFam : RectFamily (Fin n → BitString b) (Fin n → BitString b) (k + b),
          ComputesNP PiFam (CommProb.ofTotal (ipLiftFunc (b := b) (orQueryFunc n)))) ∧
     (∀ {n b : ℕ}, 2 ≤ n → n ^ 2048 ≤ 2 ^ b →
        ∀ P : Protocol (Fin n → BitString b) (Fin n → BitString b) Bool,
          ComputesDet P (CommProb.ofTotal (ipLiftFunc (b := b) (orQueryFunc n))) →
          n * b ≤ 768 * P.depth)) ∧
    -- (2) `AND_n ∘ IP_b^n ∈ coNP^cc \ P^cc`
    ((∀ {n b k : ℕ}, 1 ≤ n → n ≤ 2 ^ k →
        ∃ PiFam : RectFamily (Fin n → BitString b) (Fin n → BitString b) (k + b),
          ComputesCoNP PiFam (CommProb.ofTotal (ipLiftFunc (b := b) (andQueryFunc n)))) ∧
     (∀ {n b : ℕ}, 2 ≤ n → n ^ 2048 ≤ 2 ^ b →
        ∀ P : Protocol (Fin n → BitString b) (Fin n → BitString b) Bool,
          ComputesDet P (CommProb.ofTotal (ipLiftFunc (b := b) (andQueryFunc n))) →
          n * b ≤ 768 * P.depth)) ∧
    -- (3) `PHP_k ∘ IP_b ∈ TFNP^cc \ P^cc`
    (∀ {k b : ℕ}, 1 ≤ k →
      (∃ PiFam : TFNPProtocol (Fin ((2 ^ k + 1) * k) → BitString b)
          (Fin ((2 ^ k + 1) * k) → BitString b)
          (Fin (2 ^ k + 1) × Fin (2 ^ k + 1)) ((3 * k + 2) + 2 * k * b),
        ComputesTFNP PiFam (ipLiftRel (b := b) (phpRel k))) ∧
      (((2 ^ k + 1) * k) ^ 2048 ≤ 2 ^ b →
        ∀ P : Protocol (Fin ((2 ^ k + 1) * k) → BitString b)
          (Fin ((2 ^ k + 1) * k) → BitString b) (Fin (2 ^ k + 1) × Fin (2 ^ k + 1)),
          (∀ x y, ipLiftRel (b := b) (phpRel k) x y (P.run x y)) →
          (2 ^ k + 1) * b ≤ 768 * P.depth)) ∧
    -- (4) `OR_n ∘ IND_m^n ∈ NP^cc \ BPP^cc`
    ((∀ {n m k : ℕ}, 1 ≤ n → n ≤ 2 ^ k →
        ∃ PiFam : RectFamily (Fin n → Fin m) (Fin n → Fin m → Bool) (k + Nat.clog 2 m),
          ComputesNP PiFam (CommProb.ofTotal fun x y => orQueryFunc n (Lifting.ind x y))) ∧
     (∀ {n m c : ℕ} {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
          (PiFam : Ω → Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) Bool),
        2 ≤ m →
        (∀ ω, (PiFam ω).depth ≤ c) →
        ComputesBPP w PiFam (CommProb.ofTotal fun x y => orQueryFunc n (Lifting.ind x y)) →
        n ≤ 2 ^ 16 * c + 2 ^ 12)) ∧
    -- (5) `PARITY_n ∘ IP_b^n ∈ ⊕P^cc \ (PP^cc ∪ BPP^cc)`
    (∀ n b : ℕ,
      (∀ {k : ℕ}, n * b ≤ 2 ^ k →
        ∃ PiFam : RectFamily (Fin n → BitString b) (Fin n → BitString b) k,
          ComputesParityP PiFam (CommProb.ofTotal (ipLiftFunc (b := b) (Cslib.parity n)))) ∧
      (∀ {Ω : Type} [Fintype Ω] {c : ℕ} (w : Ω → ℝ)
          (PiFam : Ω → Protocol (Fin n → BitString b) (Fin n → BitString b) Bool),
        (∀ ω, (PiFam ω).depth ≤ c) →
        ComputesBPP w PiFam (CommProb.ofTotal (ipLiftFunc (b := b) (Cslib.parity n))) →
        n * b ≤ 2 * (c + 1)) ∧
      (∀ {r c : ℕ}
          (PiFam : Fin (2 ^ r) → Protocol (Fin n → BitString b) (Fin n → BitString b) Bool),
        (∀ ω, (PiFam ω).depth ≤ c) →
        ComputesPP PiFam (CommProb.ofTotal (ipLiftFunc (b := b) (Cslib.parity n))) →
        n * b ≤ 2 * (r + c))) :=
  ⟨liftedOr_np_vs_det, liftedAnd_conp_vs_det, fun hk => liftedPHP_tfnp_vs_det hk,
    liftedOr_ind_np_vs_bpp, liftedParity_ip_parityP_vs_bpp_pp⟩

/-- **Concrete non-vacuity witnesses** instantiating major benchmarks and lower-bound interfaces
(`PairNEQ_8`, `Unique-Inter_127`, `Block-EQ_{127, 9}`, `MAJ_1 ∘ IP_4`, and `PHP_1 ∘ IP_1`) with
explicit finite parameters. -/
theorem landscape_concrete_nonvacuity_witnesses :
    -- (1) Concrete `FewP_2^cc` vs `UP^cc` gap at `m = 8` (`k = 3` vs `k' ≥ 5`)
    ((∃ PiFam : RectFamily (PairSub 8) (PairSub 8) 3,
        ComputesFewP 2 PiFam (CommProb.ofTotal (pairNeqFunc 8))) ∧
      ∀ PiFam' : RectFamily (PairSub 8) (PairSub 8) 4,
        ¬ComputesUP PiFam' (CommProb.ofTotal (pairNeqFunc 8))) ∧
    -- (2) Concrete `HasCorrMonoBound` + `Cslib.Communication.Corrupted` witness at `s = 1`
    (∃ ν : PMF (BitString 127 × BitString 127),
      (ν.toOuterMeasure {q | uniqueInterFunc 127 q.1 q.2 = false}).toReal = 1 / 2 ∧
      Corrupted ν (uniqueInterFunc 127) false (1 / 1024 : ℝ) ((18000 : ℝ) / 2048)) ∧
    -- (3) Concrete `Block-EQ_{127, 9}` `MA^cc` protocol (`k = 7`, depth `≤ 4`)
    (∃ (w : Fin (2 ^ 9) × Fin (2 ^ 9) → ℝ)
        (PiFam : Fin (2 ^ 7) → Fin (2 ^ 9) × Fin (2 ^ 9) →
          Protocol (Fin 127 → BitString 9) (Fin 127 → BitString 9) Bool),
      (∀ idx coin, (PiFam idx coin).depth ≤ 4) ∧
      ComputesMA w PiFam (CommProb.ofTotal (blockEqFunc 127 9))) ∧
    -- (4) Concrete `HasBalancedSubrectPacking` witness for `MAJ_1 ∘ IP_4` (`t = 0, s = 2`)
    (∃ (μ : (Fin 1 → BitString 4) × (Fin 1 → BitString 4) → ℝ)
        (ρ : (Fin 1 → BitString 4) → ℝ),
      IsProbWeight μ ∧ IsProbWeight ρ ∧
      HasBalancedSubrectPacking (CommProb.ofTotal (confMajFunc 1 4)) μ ρ ρ ((5 : ℝ) / 4)) ∧
    -- (5) Concrete `PHP_1 ∘ IP_1` `TFNP^cc` protocol witness (`cost = 7`)
    (∃ PiFam : TFNPProtocol (Fin 3 → BitString 1) (Fin 3 → BitString 1) (Fin 3 × Fin 3) 7,
      ComputesTFNP PiFam (ipLiftRel (b := 1) (phpRel 1))) := by
  refine ⟨fewP2_vs_up_separation_and_quadratic_converse.2.2.1, ?_, ?_, ?_, ?_⟩
  · have hcm := uniqueInter_corr_and_mono 1 le_rfl
    have hcorr := hasCorrMonoBound_to_corrupted hcm
    rcases hcorr with ⟨ν, hmass, hc⟩
    refine ⟨ν, hmass, ?_⟩
    convert hc using 1
    norm_num
  · exact ma_not_sub_zppNP1.1 (by omega) (by decide : 127 ≤ 2 ^ 7)
  · rcases confMaj_t0_unconditional_packing_witness 2 with ⟨hμ, hρ, hpack, _⟩
    refine ⟨_, _, hμ, hρ, ?_⟩
    convert hpack using 1
    norm_num
  · exact (liftedPHP_tfnp_vs_det (k := 1) (b := 1) le_rfl).1

end Cslib.Communication.Classes
