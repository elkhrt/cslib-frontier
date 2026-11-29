module

public import CslibFrontier.Computability.Kolmogorov.TimeBounded
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedComplexity
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logarithmic-Overhead Universal Multi-Tape Turing Machine Simulation

This module packages the `O(t log t)` divide-and-conquer windowed universal simulator of
`CslibFrontier` (`Turing.MultiTapeTM.Universal.computableInO_universal_nlogn`) into a direct
`ComputableInO` certificate for the clocked binary universal description evaluator
`Cslib.Kolmogorov.DescriptionMethod.universalTMRunFor` with binary program `p` and binary step
budget `t`.

## Main results

* `CslibFrontier.Computability.Universal.hennie_stearns_universal_simulation`: evaluating
  `universalTMRunFor p t`
  on `(p, t)` encoded via `encPair encBits encNat` is computable in time
  `O((|p| + 2)^c * (t + 1) * (⌈log₂(t + 2)⌉ + 1)^2)` and space
  `O((|p| + 2)^c * (t + 1) * (⌈log₂(t + 2)⌉ + 1))`.
-/

public section

namespace CslibFrontier.Computability.Universal

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- Two-state transducer mapping `encList encUnary l` directly to `l.map (· != 0)` in linear time
and space: each framed unary integer `frame (replicate n true)` is `true^(2 n) ++ [false]`, so the
first bit of each frame determines `n != 0`. -/
private def neZeroT : Transducer Bool Bool where
  q₀ := false
  step
    | false, false => (false, [false])
    | false, true => (true, [true])
    | true, true => (true, [])
    | true, false => (false, [])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private theorem neZeroT_run_frame_unary (n : ℕ) (rest : List Bool) :
    neZeroT.run false (frame (encUnary n) ++ rest) = (n != 0) :: neZeroT.run false rest := by
  cases n with
  | zero =>
    change neZeroT.run false (false :: rest) = false :: neZeroT.run false rest
    rw [Transducer.run_cons]
    rfl
  | succ m =>
    have hframe : frame (encUnary (m + 1)) =
        true :: (List.replicate (2 * m + 1) true ++ [false]) := by
      have hrep : ∀ k : ℕ, frame (List.replicate k true) =
          List.replicate (2 * k) true ++ [false] := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          change true :: true :: frame (List.replicate k true) = _
          rw [ih]
          have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
          rw [h2, List.replicate_succ, List.replicate_succ]
          rfl
      have h1 := hrep (m + 1)
      have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h2, List.replicate_succ] at h1
      exact h1
    rw [hframe, List.cons_append, Transducer.run_cons]
    change true :: neZeroT.run true ((List.replicate (2 * m + 1) true ++ [false]) ++ rest) =
      true :: neZeroT.run false rest
    congr 1
    rw [List.append_assoc]
    have hrun_trues : ∀ (k : ℕ) (w : List Bool),
        neZeroT.run true (List.replicate k true ++ w) = neZeroT.run true w := by
      intro k w
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ, List.cons_append, Transducer.run_cons]
        exact ih
    rw [hrun_trues, List.singleton_append, Transducer.run_cons]
    rfl

private theorem neZeroT_run (l : List ℕ) :
    neZeroT.run false (encList encUnary l) = l.map (· != 0) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [encList_cons, neZeroT_run_frame_unary, ih, List.map_cons]

private theorem computableInO_map_ne_zero :
    ComputableInO (fun l : List ℕ => l.map (· != 0)) (encList encUnary) encBits
      (fun l => (encList encUnary l).length) (fun l => (encList encUnary l).length) :=
  ComputableInO.of_linear
    (ComputableInDegree.of_transducer (encIn := encList encUnary) (encMid := encBits) neZeroT
      fun l => (neZeroT_run l).symm)

private theorem computableInO_post_universalTMRunFor :
    ComputableInO
      (fun r : List ℕ × Bool => if r.2 then some (r.1.map (· != 0)) else none)
      eOut (encOption encBits)
      (fun r => (eOut r).length) (fun r => (eOut r).length) := by
  have hfst : ComputableInO (fun r : List ℕ × Bool => r.1) eOut (encList encUnary)
      (fun r => (eOut r).length) (fun r => (eOut r).length) :=
    ComputableInO.fst (encList encUnary) encBool
  have hsnd : ComputableInO (fun r : List ℕ × Bool => r.2) eOut encBool
      (fun r => (eOut r).length) (fun r => (eOut r).length) :=
    ComputableInO.snd (encList encUnary) encBool
  have hbits := computableInO_map_ne_zero.comp_linear hfst
  have hsome : ComputableInO (fun w : List Bool => (some w : Option (List Bool)))
      encBits (encOption encBits) (fun w => (encBits w).length) (fun w => (encBits w).length) :=
    ComputableInO.of_linear (ComputableInDegree.optionSome (enc₁ := encBits))
  have hthen := hsome.comp_linear hbits
  have helse : ComputableInO (fun _ : List ℕ × Bool => (none : Option (List Bool)))
      eOut (encOption encBits) (fun r => (eOut r).length) (fun r => (eOut r).length) :=
    ComputableInO.const none
  refine (hsnd.ite hthen helse).mono 4 (fun r => ?_) (fun r => ?_)
  all_goals
    split_ifs <;> omega

private theorem listMax_map_eBit_le_one (w : List Bool) :
    listMax id (w.map eBit) ≤ 1 := by
  apply listMax_le
  intro a ha
  rcases List.mem_map.mp ha with ⟨b, _, rfl⟩
  cases b <;> decide

private theorem length_encNat_le_clog (t : ℕ) : (encNat t).length ≤ Nat.clog 2 (t + 2) + 1 := by
  have hpow : 2 ^ (encNat t).length ≤ 2 * (t + 1) := two_pow_length_encNat_le t
  have hlog : (encNat t).length ≤ Nat.log 2 (t + 1) + 1 := by
    have h1 := Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ (encNat t).length ≤ (t + 1) * 2)
    rwa [Nat.log_mul_base one_lt_two (by omega)] at h1
  have h2 : Nat.log 2 (t + 1) ≤ Nat.clog 2 (t + 2) :=
    (Nat.log_le_clog 2 (t + 1)).trans (Nat.clog_mono_right 2 (Nat.le_succ _))
  omega

private theorem length_encList_map_eBit_le (w : List Bool) :
    (encList encUnary (w.map eBit)).length ≤ 3 * w.length := by
  induction w with
  | nil => simp
  | cons b w ih =>
    simp only [List.map_cons, encList_cons, List.length_append, List.length_cons]
    have hb : (frame (encUnary (eBit b))).length ≤ 3 := by cases b <;> decide
    omega

private theorem universalTMRunFor_eq_post (p : List Bool) (t : ℕ) :
    universalTMRunFor p t =
      let r := Universal.universal (decodeDesc (unframe p), (dropFrame p).map eBit, t)
      if r.2 then some (r.1.map (· != 0)) else none := by
  unfold universalTMRunFor Desc.runFor Universal.universal
  dsimp only
  cases (simulate (decodeDesc (unframe p)) ((dropFrame p).map eBit) t).2 <;> rfl

private theorem univSim_arith_bound
    {pLen uLen t dD eD c K_out descL mMax pairLen eInLen : ℕ}
    (hc1 : 1 ≤ c) (hc_ge : 6 * dD + 6 * eD + 8 ≤ c)
    (huLen : uLen ≤ pLen) (hmMax : mMax ≤ 1)
    (hpair : pairLen ≤ 2 * pLen + 2 + Nat.clog 2 (t + 2))
    (hdesc : descL ≤ K_out * ((uLen + 1) ^ dD + 1))
    (heIn : eInLen ≤ 2 * descL + 6 * pLen + Nat.clog 2 (t + 2) + 4) :
    let K := 64 * (2 * K_out + 4) ^ 6 + 64
    let M := (pLen + 2) ^ c * (t + 1) * (Nat.clog 2 (t + 2) + 1)
    pairLen + (uLen + 1) ^ dD + (pairLen + pairLen) +
        (eInLen + (descL + mMax + 2) ^ 6 * ((t + 1) * (Nat.log 2 (t + 1) + 1))) ≤
      K * ((pLen + 2) ^ c * (t + 1) * (Nat.clog 2 (t + 2) + 1) ^ 2 + 1) ∧
    pairLen + (uLen + 1) ^ eD + (pairLen + pairLen) +
        (eInLen + (descL + mMax + 2) ^ 6 * ((t + 1) * (Nat.log 2 (t + 1) + 1))) ≤
      K * (M + 1) := by
  intro K M
  have hlog : Nat.log 2 (t + 1) ≤ Nat.clog 2 (t + 2) :=
    (Nat.log_le_clog 2 (t + 1)).trans (Nat.clog_mono_right 2 (Nat.le_succ _))
  set B := (pLen + 2) ^ c
  set Q := (t + 1) * (Nat.clog 2 (t + 2) + 1)
  have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  have hQ1 : 1 ≤ Q := Nat.mul_pos (Nat.succ_pos t) (Nat.succ_pos _)
  have hM_eq : M = B * Q := by dsimp only [M, B, Q]; ring
  have h1M : 1 ≤ M := by rw [hM_eq]; exact Nat.mul_pos hB1 hQ1
  have hBM : B ≤ M := by rw [hM_eq]; exact Nat.le_mul_of_pos_right B hQ1
  have hclogM : Nat.clog 2 (t + 2) + 1 ≤ M := by
    rw [hM_eq]
    exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos t)).trans (Nat.le_mul_of_pos_left Q hB1)
  have hp_le_B : pLen ≤ B :=
    (by omega : pLen ≤ pLen + 2).trans (Nat.le_self_pow (by omega) _)
  have hu_d : (uLen + 1) ^ dD ≤ (pLen + 2) ^ dD := Nat.pow_le_pow_left (by omega) dD
  have hu_e : (uLen + 1) ^ eD ≤ (pLen + 2) ^ eD := Nat.pow_le_pow_left (by omega) eD
  have hpow_d : (pLen + 2) ^ dD ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_e : (pLen + 2) ^ eD ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_6d : (pLen + 2) ^ (6 * dD) ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_d1 : 1 ≤ (pLen + 2) ^ dD := Nat.one_le_pow _ _ (by omega)
  have hdesc_le : descL ≤ 2 * K_out * (pLen + 2) ^ dD := by
    calc descL ≤ K_out * ((uLen + 1) ^ dD + 1) := hdesc
      _ ≤ K_out * ((pLen + 2) ^ dD + (pLen + 2) ^ dD) := Nat.mul_le_mul_left K_out (by omega)
      _ = 2 * K_out * (pLen + 2) ^ dD := by ring
  have hbase : descL + mMax + 2 ≤ (2 * K_out + 4) * (pLen + 2) ^ dD := by
    have h4 : 4 ≤ 4 * (pLen + 2) ^ dD := Nat.le_mul_of_pos_right 4 hpow_d1
    have hexp : (2 * K_out + 4) * (pLen + 2) ^ dD =
        2 * K_out * (pLen + 2) ^ dD + 4 * (pLen + 2) ^ dD := by ring
    omega
  set C6 := (2 * K_out + 4) ^ 6
  have hC6_ge : 4 * K_out ≤ C6 := by
    have h1 : 2 * K_out + 4 ≤ (2 * K_out + 4) ^ 2 := Nat.le_self_pow (by norm_num) _
    have h2 : (2 * K_out + 4) ^ 2 ≤ C6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    nlinarith only [h1, h2]
  have h6 : (descL + mMax + 2) ^ 6 ≤ C6 * B := by
    calc (descL + mMax + 2) ^ 6 ≤ ((2 * K_out + 4) * (pLen + 2) ^ dD) ^ 6 :=
          Nat.pow_le_pow_left hbase 6
      _ = C6 * (pLen + 2) ^ (6 * dD) := by dsimp only [C6]; rw [mul_pow, ← pow_mul, mul_comm dD 6]
      _ ≤ C6 * B := Nat.mul_le_mul_left C6 hpow_6d
  have hsim : (descL + mMax + 2) ^ 6 * ((t + 1) * (Nat.log 2 (t + 1) + 1)) ≤ C6 * M := by
    have hQle : (t + 1) * (Nat.log 2 (t + 1) + 1) ≤ Q :=
      Nat.mul_le_mul_left (t + 1) (by omega)
    calc _ ≤ (C6 * B) * Q := Nat.mul_le_mul h6 hQle
      _ = C6 * M := by rw [hM_eq, mul_assoc]
  have heIn_le : eInLen ≤ C6 * M + 12 * M := by
    have h2desc : 2 * descL ≤ C6 * M := by
      calc 2 * descL ≤ 2 * (2 * K_out * (pLen + 2) ^ dD) := Nat.mul_le_mul_left 2 hdesc_le
        _ = (4 * K_out) * (pLen + 2) ^ dD := by ring
        _ ≤ C6 * M := Nat.mul_le_mul hC6_ge (hpow_d.trans hBM)
    omega
  have hpair_le : pairLen ≤ 4 * M := by omega
  have hK_M : (2 * C6 + 26) * M ≤ K * M := by
    have hle : 2 * C6 + 26 ≤ K := by dsimp only [K, C6]; omega
    exact Nat.mul_le_mul_right M hle
  have hexp : (2 * C6 + 26) * M = C6 * M + C6 * M + 26 * M := by ring
  have h1 : pairLen + (uLen + 1) ^ dD + (pairLen + pairLen) +
      (eInLen + (descL + mMax + 2) ^ 6 * ((t + 1) * (Nat.log 2 (t + 1) + 1))) ≤ K * M := by
    have huM : (uLen + 1) ^ dD ≤ M := hu_d.trans (hpow_d.trans hBM)
    omega
  have h2 : pairLen + (uLen + 1) ^ eD + (pairLen + pairLen) +
      (eInLen + (descL + mMax + 2) ^ 6 * ((t + 1) * (Nat.log 2 (t + 1) + 1))) ≤ K * M := by
    have huM : (uLen + 1) ^ eD ≤ M := hu_e.trans (hpow_e.trans hBM)
    omega
  have hM_sq : M ≤ (pLen + 2) ^ c * (t + 1) * (Nat.clog 2 (t + 2) + 1) ^ 2 := by
    dsimp only [M]
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
  exact ⟨h1.trans (Nat.mul_le_mul_left K (hM_sq.trans (Nat.le_add_right _ 1))),
    h2.trans (Nat.mul_le_mul_left K (Nat.le_add_right M 1))⟩

/-- **Logarithmic-overhead universal multi-tape Turing machine simulation (standard Lean axioms):**
evaluating `universalTMRunFor p t` on binary program `p` and binary step budget `t` is computable
in time `O((|p| + 2)^c * (t + 1) * (⌈log₂(t + 2)⌉ + 1)^2)` and space
`O((|p| + 2)^c * (t + 1) * (⌈log₂(t + 2)⌉ + 1))`. -/
theorem hennie_stearns_universal_simulation :
    ∃ c : ℕ, 1 ≤ c ∧
      ComputableInO (fun pt : List Bool × ℕ => universalTMRunFor pt.1 pt.2)
        (encPair encBits encNat) (encOption encBits)
        (fun pt =>
          (pt.1.length + 2) ^ c * (pt.2 + 1) * (Nat.clog 2 (pt.2 + 2) + 1) ^ 2)
        (fun pt =>
          (pt.1.length + 2) ^ c * (pt.2 + 1) * (Nat.clog 2 (pt.2 + 2) + 1)) := by
  obtain ⟨dD, eD, hdecD⟩ := exists_computableInDegree_decodeDesc
  obtain ⟨K_out, hK_out⟩ := hdecD.inO.length_le_time
  have hp : ComputableInO (fun pt : List Bool × ℕ => pt.1) (encPair encBits encNat) encBits
      (fun pt => (encPair encBits encNat pt).length)
      (fun pt => (encPair encBits encNat pt).length) :=
    ComputableInO.fst encBits encNat
  have ht : ComputableInO (fun pt : List Bool × ℕ => pt.2) (encPair encBits encNat) encNat
      (fun pt => (encPair encBits encNat pt).length)
      (fun pt => (encPair encBits encNat pt).length) :=
    ComputableInO.snd encBits encNat
  have hunf : ComputableInO (fun pt : List Bool × ℕ => unframe pt.1)
      (encPair encBits encNat) encBits
      (fun pt => (encPair encBits encNat pt).length)
      (fun pt => (encPair encBits encNat pt).length) :=
    (ComputableInO.of_linear (.of_unframe fun _ => rfl)).comp_linear hp
  have hdrp : ComputableInO (fun pt : List Bool × ℕ => dropFrame pt.1)
      (encPair encBits encNat) encBits
      (fun pt => (encPair encBits encNat pt).length)
      (fun pt => (encPair encBits encNat pt).length) :=
    (ComputableInO.of_linear (.of_dropFrame fun _ => rfl)).comp_linear hp
  have hd := hdecD.inO.comp hunf
  have hw := computableInO_map_eBit.comp_linear hdrp
  have hprep := hd.prod (hw.prod ht)
  have hsim := computableInO_universal_nlogn.comp hprep
  have hfull := computableInO_post_universalTMRunFor.comp_linear hsim
  let c : ℕ := max 1 (12 * dD + 6 * eD + 8)
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc_ge : 6 * dD + 6 * eD + 8 ≤ c := by dsimp only [c]; omega
  have hc_ge' : 6 * dD + 6 * dD + 8 ≤ c := by dsimp only [c]; omega
  let K : ℕ := 64 * (2 * K_out + 4) ^ 6 + 64
  refine ⟨c, hc1, ?_⟩
  refine (hfull.of_enc_eq (g := fun pt : List Bool × ℕ => universalTMRunFor pt.1 pt.2)
    fun ⟨p, t⟩ => congrArg (encOption encBits) (universalTMRunFor_eq_post p t)).mono K
    (fun ⟨p, t⟩ => ?_) (fun ⟨p, t⟩ => ?_)
  · have hsplit := length_unframe_add_dropFrame_le p
    have huLen : (unframe p).length ≤ p.length := by omega
    have hdLen : (dropFrame p).length ≤ p.length := by omega
    have ht_enc := length_encNat_le_clog t
    have hpair : (encPair encBits encNat (p, t)).length ≤
        2 * p.length + 2 + Nat.clog 2 (t + 2) := by
      simp only [length_encPair, encBits_apply]; omega
    have hdesc : descLen (decodeDesc (unframe p)) ≤
        K_out * (((unframe p).length + 1) ^ dD + 1) :=
      hK_out (unframe p)
    have hmap : (encList encUnary ((dropFrame p).map eBit)).length ≤ 3 * p.length :=
      (length_encList_map_eBit_le (dropFrame p)).trans (Nat.mul_le_mul_left 3 hdLen)
    have heIn : (eIn (decodeDesc (unframe p), (dropFrame p).map eBit, t)).length ≤
        2 * descLen (decodeDesc (unframe p)) + 6 * p.length + Nat.clog 2 (t + 2) + 4 := by
      simp only [eIn, length_encPair]
      have hdl : (eDesc (decodeDesc (unframe p))).length = descLen (decodeDesc (unframe p)) := rfl
      rw [hdl]; omega
    have h1 := (univSim_arith_bound hc1 hc_ge huLen (listMax_map_eBit_le_one (dropFrame p))
      hpair hdesc heIn).1
    simp only [Function.comp_apply, encBits_apply, K] at h1 ⊢
    omega
  · have hsplit := length_unframe_add_dropFrame_le p
    have huLen : (unframe p).length ≤ p.length := by omega
    have hdLen : (dropFrame p).length ≤ p.length := by omega
    have ht_enc := length_encNat_le_clog t
    have hpair : (encPair encBits encNat (p, t)).length ≤
        2 * p.length + 2 + Nat.clog 2 (t + 2) := by
      simp only [length_encPair, encBits_apply]; omega
    have hdesc : descLen (decodeDesc (unframe p)) ≤
        K_out * (((unframe p).length + 1) ^ dD + 1) :=
      hK_out (unframe p)
    have hmap : (encList encUnary ((dropFrame p).map eBit)).length ≤ 3 * p.length :=
      (length_encList_map_eBit_le (dropFrame p)).trans (Nat.mul_le_mul_left 3 hdLen)
    have heIn : (eIn (decodeDesc (unframe p), (dropFrame p).map eBit, t)).length ≤
        2 * descLen (decodeDesc (unframe p)) + 6 * p.length + Nat.clog 2 (t + 2) + 4 := by
      simp only [eIn, length_encPair]
      have hdl : (eDesc (decodeDesc (unframe p))).length = descLen (decodeDesc (unframe p)) := rfl
      rw [hdl]; omega
    have h2 := (univSim_arith_bound (eD := dD) hc1 hc_ge' huLen
      (listMax_map_eBit_le_one (dropFrame p)) hpair hdesc heIn).2
    simp only [Function.comp_apply, encBits_apply, K] at h2 ⊢
    omega

end CslibFrontier.Computability.Universal
