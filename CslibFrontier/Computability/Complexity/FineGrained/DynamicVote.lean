/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.FineGrained.Randomized
public import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Probability.MajorityVote

/-!
# Dynamic Majority-Vote Amplification Over Fixed Block Width

This module implements `voteRun`, a uniform majority-vote amplifier over fixed random-bit block
width `Q` and `2 * R` trials, together with its exponential error decay `(8 / 9) ^ R` and
multi-tape `ComputableInO` time/space bounds.

## Main definitions

- `CslibFrontier.Computability.Complexity.FineGrained.voteRun`: run `2 * R` independent trials of a
  randomized verifier `V`
  using `Q`-bit slices of the seed and output the strict majority decision.

## Main results

- `CslibFrontier.Computability.Complexity.FineGrained.voteRun_err_bound`: failure probability at
  most `(8 / 9) ^ R`.
- `CslibFrontier.Computability.Complexity.FineGrained.exists_computableInO_voteRun`: explicit
  `ComputableInO` runtime bound
  for `voteRun`.
-/

public section

namespace CslibFrontier.Computability.Complexity.FineGrained

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped List

/-- Pad or truncate a seed `w` to exact length `ℓ ψ` using ones. -/
private def padTakeCNF (ℓ : CNF ℕ → ℕ) (p : CNF ℕ × List Bool) : List Bool :=
  (p.2 ++ List.replicate (ℓ p.1) true).take (ℓ p.1)

private theorem length_padTakeCNF (ℓ : CNF ℕ → ℕ) (p : CNF ℕ × List Bool) :
    (padTakeCNF ℓ p).length = ℓ p.1 := by simp [padTakeCNF]

private theorem padTakeCNF_of_le (ℓ : CNF ℕ → ℕ) (ψ : CNF ℕ) {w : List Bool}
    (hw : ℓ ψ ≤ w.length) : padTakeCNF ℓ (ψ, w) = w.take (ℓ ψ) := by
  simp [padTakeCNF, List.take_append_of_le_length hw]

private theorem computableInO_padTakeCNF {ℓ : CNF ℕ → ℕ} {Tℓ Sℓ : CNF ℕ → ℕ}
    (hℓ : ComputableInO ℓ encCNF encUnary Tℓ Sℓ) :
    ∃ Tpad Spad : CNF ℕ × List Bool → ℕ,
      ComputableInO (padTakeCNF ℓ) (encPair encCNF encBits) encBits Tpad Spad ∧
      (∀ p, Tpad p ≤ 4 * (encPair encCNF encBits p).length + 2 * Tℓ p.1) ∧
      (∀ p, Spad p ≤ 4 * (encPair encCNF encBits p).length + 2 * Sℓ p.1) := by
  have hℓ_fst := hℓ.comp (ComputableInO.fst encCNF encBits)
  have happ : ComputableInO (fun p : CNF ℕ × List Bool => p.2 ++ List.replicate (ℓ p.1) true)
      (encPair encCNF encBits) encBits _ _ :=
    (ComputableInO.snd encCNF encBits).append hℓ_fst fun _ => rfl
  have htake := (ComputableInO.of_linear ComputableInDegree.bitsTake).comp_linear
    (happ.prod hℓ_fst)
  refine ⟨_, _, htake, fun p => ?_, fun p => ?_⟩ <;> omega

private abbrev VoteState : Type := (CNF ℕ × ℕ) × (List Bool × ℕ)

private abbrev encVoteState : VoteState ↪ List Bool :=
  encPair (encPair encCNF encUnary) (encPair encBits encNat)

private def voteStep (ℓ : CNF ℕ → ℕ) (V : CNF ℕ × List Bool → Bool) (s : VoteState) : VoteState :=
  (s.1, (s.2.1.drop s.1.2,
    if V (s.1.1, padTakeCNF ℓ (s.1.1, s.2.1.take s.1.2)) then s.2.2 + 1 else s.2.2))

/-- Run `2 * R` majority-vote trials of `V` on `ψ`, consuming `Q`-bit blocks from `w`. -/
def voteRun (ℓ : CNF ℕ → ℕ) (V : CNF ℕ × List Bool → Bool)
    (p : (CNF ℕ × ℕ) × (List Bool × ℕ)) : Bool :=
  decide (p.2.2 < ((voteStep ℓ V)^[2 * p.2.2] (p.1, (p.2.1, 0))).2.2)

private theorem iterate_voteStep (ℓ : CNF ℕ → ℕ) (V : CNF ℕ × List Bool → Bool)
    (ψ : CNF ℕ) (Q : ℕ) :
    ∀ (k : ℕ) (u : List Bool) (cnt : ℕ), k * Q ≤ u.length →
      (voteStep ℓ V)^[k] ((ψ, Q), (u, cnt)) =
        ((ψ, Q), (u.drop (k * Q),
          cnt + ((BitString.listRows k Q u).map
            fun row => V (ψ, padTakeCNF ℓ (ψ, row))).countP id)) := by
  intro k; induction k with
  | zero => intro u cnt _; simp [BitString.listRows]
  | succ k ih =>
    intro u cnt hu
    have hQle : Q ≤ u.length := (Nat.le_mul_of_pos_left Q (Nat.succ_pos k)).trans hu
    have htake : (u.take Q).length = Q := List.length_take_of_le hQle
    have hdrop : k * Q ≤ (u.drop Q).length := by rw [List.length_drop, Nat.succ_mul] at *; omega
    rw [Function.iterate_succ_apply, voteStep]; dsimp only
    rw [ih (u.drop Q) (if V (ψ, padTakeCNF ℓ (ψ, u.take Q)) = true then cnt + 1 else cnt) hdrop]
    have hrows : BitString.listRows (k + 1) Q u =
      u.take Q :: BitString.listRows k Q (u.drop Q) := by
      conv_lhs => rw [← List.take_append_drop Q u]
      exact BitString.listRows_succ_append k Q htake (u.drop Q)
    rw [hrows, List.map_cons, List.countP_cons, List.drop_drop, Nat.succ_mul,
      Nat.add_comm (k * Q) Q]
    congr 1; congr 1
    cases V (ψ, padTakeCNF ℓ (ψ, u.take Q)) with
    | false => simp
    | true => simp; omega

private theorem voteRun_ofFn (ℓ : CNF ℕ → ℕ) (V : CNF ℕ × List Bool → Bool)
    (ψ : CNF ℕ) {Q R : ℕ} (hℓQ : ℓ ψ ≤ Q) (x : BitString ((2 * R) * Q)) :
    voteRun ℓ V ((ψ, Q), (List.ofFn x, R)) =
      decide (R < (Finset.univ.filter fun i : Fin (2 * R) =>
        V (ψ, (List.ofFn (BitString.block x i)).take (ℓ ψ)) = true).card) := by
  unfold voteRun
  rw [iterate_voteStep ℓ V ψ Q (2 * R) (List.ofFn x) 0 (by simp)]
  dsimp only
  rw [Nat.zero_add, BitString.listRows_ofFn, List.map_ofFn, List.countP_ofFn]
  congr 1; congr 1; congr 1
  refine Finset.filter_congr fun i _ => ?_
  simp only [Function.comp_apply, id_eq]
  rw [padTakeCNF_of_le ℓ ψ (by simp [hℓQ])]

/-- Number of `Q`-bit words whose `ℓ ψ`-prefix satisfies `P`. -/
private theorem card_filter_take_eq {P : List Bool → Bool} {l Q : ℕ} (hlQ : l ≤ Q) :
    (Finset.univ.filter fun u : Fin Q → Bool => P ((List.ofFn u).take l) = true).card =
      (Finset.univ.filter fun v : Fin l → Bool => P (List.ofFn v) = true).card *
        2 ^ (Q - l) := by
  have hsplit : Q = l + (Q - l) := (Nat.add_sub_of_le hlQ).symm
  let W : Unit × List Bool → Bool := fun p => P (p.2.take l)
  have h1 : (Finset.univ.filter fun u : Fin Q → Bool => P ((List.ofFn u).take l) = true).card =
      acceptCount W () Q := rfl
  rw [h1]
  conv_lhs => rw [hsplit, acceptCount_add]
  have h2 : ∀ v : Fin l → Bool,
      acceptCount (fun x => W (x.1, List.ofFn v ++ x.2)) () (Q - l) =
        if P (List.ofFn v) = true then 2 ^ (Q - l) else 0 := by
    intro v
    rw [acceptCount_congr (W := fun _ => P (List.ofFn v)) (fun rest => by
      simp only [W, List.take_append_of_le_length (by simp : l ≤ (List.ofFn v).length),
        List.take_of_length_le (by simp : (List.ofFn v).length ≤ l)])]
    cases P (List.ofFn v) <;> simp
  simp_rw [h2]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

/-- Per-instance failure probability bound for `voteRun`: at most `(8 / 9) ^ R`. -/
theorem voteRun_err_bound {ℓ : CNF ℕ → ℕ} {V : CNF ℕ × List Bool → Bool}
    {ψ : CNF ℕ} {b : Bool} {Q R : ℕ} (hℓQ : ℓ ψ ≤ Q)
    (herr : (acceptCount (fun p => V p != b) ψ (ℓ ψ) : ℝ) ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ ℓ ψ) :
    ((Finset.univ.filter fun x : Fin ((2 * R) * Q) → Bool =>
        voteRun ℓ V ((ψ, Q), (List.ofFn x, R)) ≠ b).card : ℝ) ≤
      (8 / 9 : ℝ) ^ R * (2 : ℝ) ^ ((2 * R) * Q) := by
  let G : Finset (Fin Q → Bool) :=
    Finset.univ.filter fun u : Fin Q → Bool => V (ψ, (List.ofFn u).take (ℓ ψ)) = b
  have hGcard : (2 / 3 : ℝ) * (Fintype.card (Fin Q → Bool) : ℝ) ≤ G.card := by
    have hcard_eq : G.card =
        (Finset.univ.filter fun v : Fin (ℓ ψ) → Bool => V (ψ, List.ofFn v) = b).card *
          2 ^ (Q - ℓ ψ) := by
      simpa only [G, beq_iff_eq] using
        card_filter_take_eq (P := fun w => V (ψ, w) == b) hℓQ
    have hsum : (Finset.univ.filter fun v : Fin (ℓ ψ) → Bool => V (ψ, List.ofFn v) = b).card +
        acceptCount (fun p => V p != b) ψ (ℓ ψ) = 2 ^ ℓ ψ := by
      have := Finset.card_filter_add_card_filter_not (s :=
        (Finset.univ : Finset (Fin (ℓ ψ) → Bool)))
        (fun v => V (ψ, List.ofFn v) = b)
      simpa only [acceptCount, bne_iff_ne, ne_eq, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin] using this
    have hgood : (2 / 3 : ℝ) * (2 : ℝ) ^ ℓ ψ ≤
        ((Finset.univ.filter fun v : Fin (ℓ ψ) → Bool => V (ψ, List.ofFn v) = b).card : ℝ) := by
      have hsumR : ((Finset.univ.filter fun v : Fin (ℓ ψ) → Bool =>
          V (ψ, List.ofFn v) = b).card : ℝ) +
          acceptCount (fun p => V p != b) ψ (ℓ ψ) = (2 : ℝ) ^ ℓ ψ := by exact_mod_cast hsum
      linarith
    have hQpow : (Fintype.card (Fin Q → Bool) : ℝ) = (2 : ℝ) ^ ℓ ψ * (2 : ℝ) ^ (Q - ℓ ψ) := by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat]
      rw [← pow_add, Nat.add_sub_of_le hℓQ]
    rw [hcard_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hQpow]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (Q - ℓ ψ) by positivity]
  have hmaj := card_filter_card_filter_le_of_err_lt_half G (ε := 1 / 3) (by norm_num) (by norm_num)
    (by convert hGcard using 2; norm_num) R
  have hconst : 4 * (1 / 3 : ℝ) * (1 - 1 / 3) = 8 / 9 := by norm_num
  have hpow : (Fintype.card (Fin Q → Bool) : ℝ) ^ (2 * R) = (2 : ℝ) ^ ((2 * R) * Q) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, ← pow_mul, mul_comm Q (2 * R)]
  rw [hconst, hpow] at hmaj
  have hbad_le : (Finset.univ.filter fun x : Fin ((2 * R) * Q) → Bool =>
      voteRun ℓ V ((ψ, Q), (List.ofFn x, R)) ≠ b).card ≤
      (Finset.univ.filter fun ω : Fin (2 * R) → (Fin Q → Bool) =>
        (Finset.univ.filter fun i => ω i ∈ G).card ≤ R).card := by
    rw [← Finset.card_map BitString.blocksEquiv.toEmbedding]
    refine Finset.card_le_card fun ω hω => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, voteRun_ofFn ℓ V ψ hℓQ x] at hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    cases b with
    | true =>
      have hnot : ¬ R < (Finset.univ.filter fun i : Fin (2 * R) =>
          V (ψ, (List.ofFn (BitString.block x i)).take (ℓ ψ)) = true).card := by
        intro hgt; exact hx (decide_eq_true hgt)
      have heq : (Finset.univ.filter fun i : Fin (2 * R) =>
          BitString.blocksEquiv.toEmbedding x i ∈ G) =
          Finset.univ.filter fun i : Fin (2 * R) =>
            V (ψ, (List.ofFn (BitString.block x i)).take (ℓ ψ)) = true := by
        ext i; simp [G, BitString.blocksEquiv_apply]
      rw [heq]; omega
    | false =>
      have hgt : R < (Finset.univ.filter fun i : Fin (2 * R) =>
          V (ψ, (List.ofFn (BitString.block x i)).take (ℓ ψ)) = true).card := by
        by_contra hle; exact hx (decide_eq_false hle)
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * R))))
        (fun i => V (ψ, (List.ofFn (BitString.block x i)).take (ℓ ψ)) = true)
      simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at hpart
      have heq : (Finset.univ.filter fun i : Fin (2 * R) =>
          BitString.blocksEquiv.toEmbedding x i ∈ G) =
          Finset.univ.filter fun i : Fin (2 * R) =>
            V (ψ, (List.ofFn (BitString.block x i)).take (ℓ ψ)) = false := by
        ext i; simp [G, BitString.blocksEquiv_apply]
      rw [heq]; omega
  exact (by exact_mod_cast hbad_le : _ ≤ _).trans hmaj

/-- Complexity of `voteRun`: time bound depends only on `Tℓ` and `Tv` (linear in `Q` and `|w|`),
plus `2 * R + 1` calls to `ℓ` and `V`. -/
theorem exists_computableInO_voteRun {ℓ : CNF ℕ → ℕ} {V : CNF ℕ × List Bool → Bool}
    {Tℓ Sℓ : CNF ℕ → ℕ} {Tv Sv : CNF ℕ × List Bool → ℕ}
    (hℓ : ComputableInO ℓ encCNF encUnary Tℓ Sℓ)
    (hV : ComputableInO V (encPair encCNF encBits) encBool Tv Sv) :
    ∃ (C_v d_v : ℕ) (Tv_run Sv_run : (CNF ℕ × ℕ) × (List Bool × ℕ) → ℕ),
      ComputableInO (voteRun ℓ V)
        (encPair (encPair encCNF encUnary) (encPair encBits encNat)) encBool Tv_run Sv_run ∧
      ∀ (ψ : CNF ℕ) (Q R : ℕ) (w : List Bool) (B : ℕ),
        (∀ u, u.length = ℓ ψ → Tv (ψ, u) ≤ B) →
        Tv_run ((ψ, Q), (w, R)) ≤
          C_v * (2 * R + 1) * ((encCNF ψ).length + Q + w.length +
            ((encNat (2 * R)).length + 1) ^ d_v + Tℓ ψ + B + 1) := by
  obtain ⟨Tpad, Spad, hpadO, hTpad, hSpad⟩ := computableInO_padTakeCNF hℓ
  obtain ⟨dsucc, _, hsucc⟩ := (show ComputableInPolyTime (fun n : ℕ => n + 1) encNat encNat by
    fun_prop).exists_degree
  obtain ⟨dlt, _, hlt⟩ := (show ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))
    (encPair encNat encNat) encBool by fun_prop).exists_degree
  obtain ⟨dmul2, _, hmul2⟩ := (show ComputableInPolyTime (fun n : ℕ => 2 * n) encNat encNat by
    fun_prop).exists_degree
  set d_v := max (max dsucc dlt) (max dmul2 2)
  have hfst := ComputableInO.fst (encPair encCNF encUnary) (encPair encBits encNat)
  have hsnd := ComputableInO.snd (encPair encCNF encUnary) (encPair encBits encNat)
  have hψ := (ComputableInO.fst encCNF encUnary).comp_linear hfst
  have hQ := (ComputableInO.snd encCNF encUnary).comp_linear hfst
  have hw := (ComputableInO.fst encBits encNat).comp_linear hsnd
  have hcnt := (ComputableInO.snd encBits encNat).comp_linear hsnd
  have htake := (ComputableInO.of_linear ComputableInDegree.bitsTake).comp_linear (hw.prod hQ)
  have hdrop := (ComputableInO.of_linear ComputableInDegree.bitsDrop).comp_linear (hw.prod hQ)
  have hpad := hpadO.comp (hψ.prod htake)
  have hval := hV.comp (hψ.prod hpad)
  have hsucc_cnt := hsucc.inO.comp hcnt
  have hnew_cnt := hval.ite hsucc_cnt hcnt
  have hstepO : ComputableInO (voteStep ℓ V) encVoteState encVoteState _ _ :=
    hfst.prod (hdrop.prod hnew_cnt)
  let encIn := encPair (encPair encCNF encUnary) (encPair encBits encNat)
  have hnO := hmul2.inO.comp
    ((ComputableInO.snd encBits encNat).comp_linear
      (ComputableInO.snd (encPair encCNF encUnary) (encPair encBits encNat)))
  have hinitO : ComputableInO (fun p : (CNF ℕ × ℕ) × (List Bool × ℕ) => (p.1, (p.2.1, 0)))
      encIn encVoteState _ _ :=
    (ComputableInO.fst _ _).prod
      (((ComputableInO.fst encBits encNat).comp_linear (ComputableInO.snd _ _)).prod
        (ComputableInO.const 0))
  let R_t (p : (CNF ℕ × ℕ) × (List Bool × ℕ)) : ℕ :=
    256 * ((encCNF p.1.1).length + p.1.2 + p.2.1.length + ((encNat (2 * p.2.2)).length + 1) ^ d_v +
      Tℓ p.1.1 + (Finset.Iic (2 * p.2.2)).sup (fun k =>
        Tv (p.1.1, padTakeCNF ℓ (p.1.1, (p.2.1.drop (k * p.1.2)).take p.1.2))) + 1)
  let R_s (p : (CNF ℕ × ℕ) × (List Bool × ℕ)) : ℕ :=
    256 * ((encCNF p.1.1).length + p.1.2 + p.2.1.length + ((encNat (2 * p.2.2)).length + 1) ^ d_v +
      Sℓ p.1.1 + (Finset.Iic (2 * p.2.2)).sup (fun k =>
        Sv (p.1.1, padTakeCNF ℓ (p.1.1, (p.2.1.drop (k * p.1.2)).take p.1.2))) + 1)
  let R_b (p : (CNF ℕ × ℕ) × (List Bool × ℕ)) : ℕ :=
    16 * ((encCNF p.1.1).length + p.1.2 + p.2.1.length + (encNat (2 * p.2.2)).length + 1)
  have htraj : ∀ (p : (CNF ℕ × ℕ) × (List Bool × ℕ)) (k : ℕ),
      ((voteStep ℓ V)^[k] (p.1, (p.2.1, 0))).1 = p.1 ∧
      ((voteStep ℓ V)^[k] (p.1, (p.2.1, 0))).2.1 = p.2.1.drop (k * p.1.2) ∧
      ((voteStep ℓ V)^[k] (p.1, (p.2.1, 0))).2.2 ≤ k := by
    intro p k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', voteStep]
      dsimp only
      refine ⟨ih.1, ?_, ?_⟩
      · rw [ih.1, ih.2.1, List.drop_drop, Nat.succ_mul, Nat.add_comm]
      · split_ifs <;> omega
  have hencNat_mono : ∀ a b : ℕ, a ≤ b → (encNat a).length ≤ (encNat b).length :=
    fun _ _ h => length_encNat_mono h
  have hstate_le : ∀ p, ∀ k ≤ 2 * p.2.2,
      (encVoteState ((voteStep ℓ V)^[k] (p.1, (p.2.1, 0)))).length ≤ R_b p := by
    intro p k hk
    obtain ⟨h1, h2, h3⟩ := htraj p k
    have hlen_w : (p.2.1.drop (k * p.1.2)).length ≤ p.2.1.length := by simp
    have hlen_c : (encNat ((voteStep ℓ V)^[k] (p.1, (p.2.1, 0))).2.2).length ≤
        (encNat (2 * p.2.2)).length := hencNat_mono _ _ (h3.trans hk)
    simp only [encVoteState, length_encPair, encUnary_apply, List.length_replicate, encBits_apply,
      h1, h2, R_b]
    omega
  have hround_gen : ∀ (Pfn : CNF ℕ × List Bool → ℕ) (Lfn : CNF ℕ → ℕ) (Vfn : CNF ℕ × List Bool → ℕ),
      (∀ q, Pfn q ≤ 4 * (encPair encCNF encBits q).length + 2 * Lfn q.1) →
      ∀ (p : (CNF ℕ × ℕ) × (List Bool × ℕ)), ∀ k ≤ 2 * p.2.2,
      (fun s : VoteState =>
        (encVoteState s).length +
          (((encVoteState s).length + (encVoteState s).length) +
            ((((encVoteState s).length +
              (((encVoteState s).length + ((encVoteState s).length + (encVoteState s).length)) +
                Pfn (s.1.1, s.2.1.take s.1.2))) +
              Vfn (s.1.1, padTakeCNF ℓ (s.1.1, s.2.1.take s.1.2))) +
              if V (s.1.1, padTakeCNF ℓ (s.1.1, s.2.1.take s.1.2)) = true then
                (encVoteState s).length + ((encNat s.2.2).length + 1) ^ dsucc
              else (encVoteState s).length)))
        ((voteStep ℓ V)^[k] (p.1, (p.2.1, 0))) ≤
      256 * ((encCNF p.1.1).length + p.1.2 + p.2.1.length + ((encNat (2 * p.2.2)).length + 1) ^ d_v
        + Lfn p.1.1 + (Finset.Iic (2 * p.2.2)).sup (fun j =>
          Vfn (p.1.1, padTakeCNF ℓ (p.1.1, (p.2.1.drop (j * p.1.2)).take p.1.2))) + 1) := by
    intro Pfn Lfn Vfn hPfn p k hk
    set s := (voteStep ℓ V)^[k] (p.1, (p.2.1, 0))
    obtain ⟨h1, h2, h3⟩ := htraj p k
    have h11 : s.1.1 = p.1.1 := congrArg Prod.fst h1
    have h12 : s.1.2 = p.1.2 := congrArg Prod.snd h1
    have hs_len : (encVoteState s).length ≤ R_b p := hstate_le p k hk
    have hlen_w : s.2.1.length ≤ p.2.1.length := by rw [h2]; simp
    have hlen_take : (s.2.1.take s.1.2).length ≤ p.2.1.length :=
      (by simp : (s.2.1.take s.1.2).length ≤ s.2.1.length).trans hlen_w
    have htp : Pfn (s.1.1, s.2.1.take s.1.2) ≤
        4 * (2 * (encCNF p.1.1).length + p.2.1.length + 2) + 2 * Lfn p.1.1 := by
      have := hPfn (s.1.1, s.2.1.take s.1.2)
      rw [h11] at this ⊢; simp only [length_encPair, encBits_apply] at this; omega
    have htv_le : Vfn (s.1.1, padTakeCNF ℓ (s.1.1, s.2.1.take s.1.2)) ≤
        (Finset.Iic (2 * p.2.2)).sup (fun j =>
          Vfn (p.1.1, padTakeCNF ℓ (p.1.1, (p.2.1.drop (j * p.1.2)).take p.1.2))) := by
      rw [h11, h12, h2]
      exact Finset.le_sup
        (f := fun j => Vfn (p.1.1, padTakeCNF ℓ (p.1.1, (p.2.1.drop (j * p.1.2)).take p.1.2)))
        (Finset.mem_Iic.mpr hk)
    have hcn_le : ((encNat s.2.2).length + 1) ^ dsucc ≤ ((encNat (2 * p.2.2)).length + 1) ^ d_v :=
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hencNat_mono _ _ (h3.trans hk)) 1) dsucc).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_left dsucc dlt).trans (le_max_left _ _)))
    have hcn_lin : (encNat (2 * p.2.2)).length ≤ ((encNat (2 * p.2.2)).length + 1) ^ d_v := by
      have hd1 : 1 ≤ d_v := le_trans (by decide : 1 ≤ 2) ((le_max_right dmul2 2).trans
        (le_max_right _ _))
      exact (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
    dsimp only [R_b] at hs_len
    dsimp only
    split_ifs <;> omega
  have hiter := ComputableInO.iterate hnO hinitO hstepO (R := R_t) (Q := R_s)
    (hround_gen Tpad Tℓ Tv hTpad) (hround_gen Spad Sℓ Sv hSpad) hstate_le
  have hcnt_fin := (ComputableInO.snd encBits encNat).comp_linear
    ((ComputableInO.snd (encPair encCNF encUnary) (encPair encBits encNat)).comp_linear hiter)
  have hR_in := (ComputableInO.snd encBits encNat).comp_linear
    (ComputableInO.snd (encPair encCNF encUnary) (encPair encBits encNat))
  have hrun := hlt.inO.comp (hR_in.prod hcnt_fin)
  refine ⟨4 ^ dlt + 512, d_v, _, _, hrun, fun ψ Q R w B hB => ?_⟩
  dsimp only [Function.comp_apply]
  have hR_le_2R : (encNat R).length ≤ (encNat (2 * R)).length := hencNat_mono R (2 * R) (by omega)
  have hfin_le : (encNat ((voteStep ℓ V)^[2 * R] ((ψ, Q), (w, 0))).2.2).length ≤
      (encNat (2 * R)).length :=
    hencNat_mono _ _ (htraj ((ψ, Q), (w, 0)) (2 * R)).2.2
  have hsupT : (Finset.Iic (2 * R)).sup (fun j =>
      Tv (ψ, padTakeCNF ℓ (ψ, (w.drop (j * Q)).take Q))) ≤ B :=
    Finset.sup_le fun j _ => hB _ (length_padTakeCNF ℓ _)
  have hpow2 : ((encNat (2 * R)).length + 1) ^ 2 ≤ ((encNat (2 * R)).length + 1) ^ d_v :=
    Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_right dmul2 2).trans (le_max_right _ _))
  have hpowm : ((encNat R).length + 1) ^ dmul2 ≤ ((encNat (2 * R)).length + 1) ^ d_v :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right hR_le_2R 1) dmul2).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_left dmul2 2).trans (le_max_right _ _)))
  have hpowl : ((encPair encNat encNat (R, ((voteStep ℓ V)^[2 * R] ((ψ, Q), (w, 0))).2.2)).length +
      1) ^ dlt ≤ 4 ^ dlt * ((encNat (2 * R)).length + 1) ^ d_v := by
    have hlen : (encPair encNat encNat (R, ((voteStep ℓ V)^[2 * R] ((ψ, Q), (w, 0))).2.2)).length +
        1 ≤ 4 * ((encNat (2 * R)).length + 1) := by
      simp only [length_encPair]; omega
    calc _ ≤ (4 * ((encNat (2 * R)).length + 1)) ^ dlt := Nat.pow_le_pow_left hlen dlt
      _ = 4 ^ dlt * ((encNat (2 * R)).length + 1) ^ dlt := Nat.mul_pow _ _ _
      _ ≤ 4 ^ dlt * ((encNat (2 * R)).length + 1) ^ d_v :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _)
            ((le_max_right dsucc dlt).trans (le_max_left _ _)))
  have hcn_lin : (encNat (2 * R)).length ≤ ((encNat (2 * R)).length + 1) ^ d_v := by
    have hd1 : 1 ≤ d_v := le_trans (by decide : 1 ≤ 2) ((le_max_right dmul2 2).trans
      (le_max_right _ _))
    exact (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
  set L0 := (encCNF ψ).length + Q + w.length + ((encNat (2 * R)).length + 1) ^ d_v +
    Tℓ ψ + B + 1
  have hRt_le : R_t ((ψ, Q), (w, R)) ≤ 256 * L0 := by dsimp only [R_t, L0]; omega
  have hRb_le : R_b ((ψ, Q), (w, R)) ≤ 16 * L0 := by dsimp only [R_b, L0]; omega
  have hencIn_le : (encIn ((ψ, Q), (w, R))).length ≤ 16 * L0 := by
    simp only [encIn, length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
    dsimp only [L0]; omega
  have hL0_pos : 1 ≤ L0 := by dsimp only [L0]; omega
  have hcn_L0 : ((encNat (2 * R)).length + 1) ^ d_v ≤ L0 := by dsimp only [L0]; omega
  have h1 : (2 * R + 1) * (R_t ((ψ, Q), (w, R)) + R_b ((ψ, Q), (w, R)) +
      ((encNat (2 * R)).length + 1) ^ 2) ≤ 273 * ((2 * R + 1) * L0) := by
    calc (2 * R + 1) * (R_t ((ψ, Q), (w, R)) + R_b ((ψ, Q), (w, R)) +
          ((encNat (2 * R)).length + 1) ^ 2)
        ≤ (2 * R + 1) * (273 * L0) := Nat.mul_le_mul_left _ (by omega)
      _ = 273 * ((2 * R + 1) * L0) := by ring
  have h2 : (4 ^ dlt) * ((encNat (2 * R)).length + 1) ^ d_v ≤ (4 ^ dlt) * ((2 * R + 1) * L0) :=
    Nat.mul_le_mul_left _ (hcn_L0.trans (Nat.le_mul_of_pos_left L0 (Nat.succ_pos _)))
  have h3 : (encIn ((ψ, Q), (w, R))).length + (((encIn ((ψ, Q), (w, R))).length +
      ((encNat R).length + 1) ^ dmul2) + ((encIn ((ψ, Q), (w, R))).length +
      ((encIn ((ψ, Q), (w, R))).length + (encIn ((ψ, Q), (w, R))).length))) ≤
      85 * L0 := by omega
  have h4 : 85 * L0 ≤ 85 * ((2 * R + 1) * L0) :=
    Nat.mul_le_mul_left 85 (Nat.le_mul_of_pos_left L0 (Nat.succ_pos _))
  have h5 : (4 ^ dlt + 512) * (2 * R + 1) * L0 =
      4 ^ dlt * ((2 * R + 1) * L0) + 512 * ((2 * R + 1) * L0) := by ring
  dsimp only [encIn] at hencIn_le h3
  omega

end CslibFrontier.Computability.Complexity.FineGrained
