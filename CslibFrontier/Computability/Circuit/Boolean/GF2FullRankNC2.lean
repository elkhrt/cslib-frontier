module
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Depth
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import Mathlib.LinearAlgebra.Matrix.Rank
import Cslib.Computability.Circuit.Composition
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Berkowitz
import CslibFrontier.Computability.Circuit.Boolean.BinaryFieldArithmetic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `NC²` Bounded Fan-In Boolean Circuits for `𝔽₂` Full-Rank Testing

Constructs explicit bounded fan-in De Morgan Boolean circuits
(`Cslib.Circuits.Circuit Boolean.signature`, fan-in at most `2` with `and`, `or`, `not`, `const`
gates) deciding whether an `m × 2 m` matrix over `𝔽₂` has full row rank `m`, with depth
`O((log m)²)` and polynomial size in `m`.

The construction reduces full row-rank testing over `𝔽₂` to parallel determinant evaluations over
`BinaryField d` (`2^d > 2 m²`) via the univariate Cauchy–Binet criterion and the
Samuelson–Berkowitz characteristic-polynomial algorithm.

## Main results

* `CslibFrontier.GF2RankCircuits.exists_fullRank_circuit`: for every `m ≥ 1` and `n ≥ 2 m²`,
  there is a bounded fan-in De Morgan circuit on `n` bits deciding whether the `m × 2 m` `𝔽₂`
  matrix formed by the first `2 m` length-`m` blocks has rank `m`, with depth
  `≤ 120 * (Nat.log 2 m + 1) ^ 2` and size `≤ 500000 * (m + 1) ^ 12`.
-/

public section

namespace CslibFrontier.GF2RankCircuits

open CslibFrontier.LinearAlgebra CslibFrontier.BinaryFieldCircuits

open Finset Matrix Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open scoped BigOperators

/-! ### Decoding the first `2 m` blocks of `x : BitString n` into an `m × 2 m` matrix over `𝔽₂` -/

/-- Arrange the first `2 m` consecutive length-`m` blocks of `x : BitString n` (where `2 m² ≤ n`)
as the `2 m` columns of an `m × 2 m` matrix over `𝔽₂`. -/
def bitsToMatrix (m n : ℕ) (hn : 2 * m * m ≤ n) (x : BitString n) :
    Matrix (Fin m) (Fin (2 * m)) (ZMod 2) :=
  Matrix.of fun r c =>
    bitEquiv.symm (x ⟨c.val * m + r.val, by
      have hc : c.val + 1 ≤ 2 * m := c.isLt
      have hr : r.val < m := r.isLt
      nlinarith⟩)

/-- Entry formula for `bitsToMatrix`. -/
theorem bitsToMatrix_apply (m n : ℕ) (hn : 2 * m * m ≤ n) (x : BitString n)
    (r : Fin m) (c : Fin (2 * m)) :
    bitsToMatrix m n hn x r c =
      bitEquiv.symm (x ⟨c.val * m + r.val, by
        have hc : c.val + 1 ≤ 2 * m := c.isLt
        have hr : r.val < m := r.isLt
        nlinarith⟩) := by
  rfl

/-! ### Berkowitz determinant circuit over `BinaryField d` -/

section BerkowitzCircuits

variable {d : ℕ} (hd : d ≠ 0)

/-- Circuit computing `berkowitzTerm A k e` from `matEncode m hd A`. -/
private noncomputable def berkowitzTermCircuit (m d : ℕ) (hd : d ≠ 0) (k : Fin m) (e : ℕ) :
    Circuit signature (m * m * d) d :=
  let tailCopies : Circuit signature (m * m * d) (e * (m * m * d)) :=
    Circuit.pi fun idx : Fin (e * (m * m * d)) =>
      let q := finProdFinEquiv.symm idx
      let p := finProdFinEquiv.symm q.2
      let uv := finProdFinEquiv.symm p.1
      if k < uv.1 ∧ k < uv.2 then
        Circuit.wiring signature fun _ => q.2
      else
        constBitCircuit (m * m * d) false
  let powAndA : Circuit signature (m * m * d) (m * m * d + m * m * d) :=
    ((matProdListCircuit e m d hd).comp tailCopies).append (Circuit.id signature (m * m * d))
  let tripleCircuit (uvIdx : Fin (m * m)) : Circuit signature (m * m * d + m * m * d) d :=
    let uv := finProdFinEquiv.symm uvIdx
    let u := uv.1
    let v := uv.2
    if k < u ∧ k < v then
      let rAndP : Circuit signature (m * m * d + m * m * d) (2 * d) :=
        Circuit.pi fun idx : Fin (2 * d) =>
          let q := finProdFinEquiv.symm idx
          if q.1 = 0 then
            Circuit.wiring signature fun _ =>
              Fin.natAdd (m * m * d) (finProdFinEquiv (finProdFinEquiv (k, u), q.2))
          else
            Circuit.wiring signature fun _ =>
              Fin.castAdd (m * m * d) (finProdFinEquiv (finProdFinEquiv (u, v), q.2))
      let rp : Circuit signature (m * m * d + m * m * d) d := (bfMulCircuit d hd).comp rAndP
      let cWire : Circuit signature (m * m * d + m * m * d) d :=
        Circuit.wiring signature fun b =>
          Fin.natAdd (m * m * d) (finProdFinEquiv (finProdFinEquiv (v, k), b))
      ((bfMulCircuit d hd).mapInputs (finCongr (two_mul d))).comp (rp.append cWire)
    else
      Circuit.pi fun _ => constBitCircuit (m * m * d + m * m * d) false
  ((bfSumCircuit (m * m) d).comp (piBlock tripleCircuit)).comp powAndA

private theorem eval_berkowitzTermCircuit {m : ℕ} (k : Fin m) (e : ℕ)
    (A : Matrix (Fin m) (Fin m) (BinaryField d)) :
    (berkowitzTermCircuit m d hd k e).eval interpretation (matEncode m hd A) =
      BinaryField.equivBits hd (berkowitzTerm A k e) := by
  have htail :
      (Circuit.pi fun idx : Fin (e * (m * m * d)) =>
        if k < (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).1).1 ∧
            k < (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).1).2
        then Circuit.wiring signature fun _ => (finProdFinEquiv.symm idx).2
        else constBitCircuit (m * m * d) false).eval interpretation (matEncode m hd A) =
      encodeVec (matEncode m hd) (fun _ : Fin e => berkowitzTail A k) := by
    funext idx
    obtain ⟨⟨t, idx2⟩, rfl⟩ := finProdFinEquiv.surjective idx
    obtain ⟨⟨uv, b⟩, rfl⟩ := finProdFinEquiv.surjective idx2
    obtain ⟨⟨u, v⟩, rfl⟩ := finProdFinEquiv.surjective uv
    rw [Circuit.eval_pi]
    simp only [Equiv.symm_apply_apply, encodeVec_finProd, matEncode_apply, berkowitzTail_apply]
    split_ifs with h
    · rw [Circuit.eval_wiring, Function.comp_apply, matEncode_apply]
    · rw [eval_constBitCircuit, map_zero]; rfl
  have hprod : (List.ofFn (fun _ : Fin e => berkowitzTail A k)).prod = berkowitzTail A k ^ e := by
    rw [List.ofFn_const, List.prod_replicate]
  have hid : (Circuit.id signature (m * m * d)).eval interpretation (matEncode m hd A) =
      matEncode m hd A := rfl
  rw [berkowitzTermCircuit, Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_append,
    Circuit.eval_comp, htail, eval_matProdListCircuit hd e m, hprod, hid]
  trans (bfSumCircuit (m * m) d).eval interpretation
      (encodeVec (BinaryField.equivBits hd) fun uvIdx : Fin (m * m) =>
        let uv := finProdFinEquiv.symm uvIdx
        berkowitzRow A k uv.1 * (berkowitzTail A k ^ e) uv.1 uv.2 * berkowitzCol A k uv.2)
  · congr 1
    funext idx
    obtain ⟨⟨uvIdx, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
    obtain ⟨⟨u, v⟩, rfl⟩ := finProdFinEquiv.surjective uvIdx
    rw [eval_piBlock, encodeVec_finProd]
    dsimp only
    simp only [Equiv.symm_apply_apply]
    split_ifs with h
    · rw [Circuit.eval_comp, Circuit.eval_mapInputs, Circuit.eval_append, Circuit.eval_comp]
      trans (bfMulCircuit d hd).eval interpretation
          (encodeVec (BinaryField.equivBits hd)
            ![A k u * (berkowitzTail A k ^ e) u v, A v k]) b
      · congr 1
        funext idx2
        obtain ⟨⟨c, b2⟩, rfl⟩ := finProdFinEquiv.surjective idx2
        have hrp :
            (bfMulCircuit d hd).eval interpretation
              ((Circuit.pi fun idx : Fin (2 * d) =>
                let q := finProdFinEquiv.symm idx
                if q.1 = 0 then
                  Circuit.wiring signature fun _ =>
                    Fin.natAdd (m * m * d) (finProdFinEquiv (finProdFinEquiv (k, u), q.2))
                else
                  Circuit.wiring signature fun _ =>
                    Fin.castAdd (m * m * d) (finProdFinEquiv (finProdFinEquiv (u, v), q.2))).eval
                interpretation
                (Fin.append (matEncode m hd (berkowitzTail A k ^ e)) (matEncode m hd A))) =
              BinaryField.equivBits hd (A k u * (berkowitzTail A k ^ e) u v) := by
          trans (bfMulCircuit d hd).eval interpretation
              (encodeVec (BinaryField.equivBits hd) ![A k u, (berkowitzTail A k ^ e) u v])
          · congr 1
            funext idx3
            obtain ⟨⟨c3, b3⟩, rfl⟩ := finProdFinEquiv.surjective idx3
            rw [Circuit.eval_pi]
            dsimp only
            simp only [Equiv.symm_apply_apply]
            fin_cases c3 <;> split_ifs with hc
            · rw [Circuit.eval_wiring, Function.comp_apply, Fin.append_right,
                matEncode_apply, encodeVec_finProd]; rfl
            · exact absurd rfl hc
            · exact absurd hc (by decide)
            · rw [Circuit.eval_wiring, Function.comp_apply, Fin.append_left,
                matEncode_apply, encodeVec_finProd]; rfl
          · exact eval_bfMulCircuit hd _ _
        rw [hrp]
        fin_cases c
        · change Fin.append _ _ ((finCongr (two_mul d)) (finProdFinEquiv (0, b2))) =
            encodeVec _ _ (finProdFinEquiv (0, b2))
          have hpt : finCongr (two_mul d) (finProdFinEquiv (0, b2)) = Fin.castAdd d b2 := by
            ext; simp [finProdFinEquiv]
          rw [hpt, Fin.append_left, encodeVec_finProd]; rfl
        · change Fin.append _ _ ((finCongr (two_mul d)) (finProdFinEquiv (1, b2))) =
            encodeVec _ _ (finProdFinEquiv (1, b2))
          have hpt : finCongr (two_mul d) (finProdFinEquiv (1, b2)) = Fin.natAdd d b2 := by
            ext; simp [finProdFinEquiv]
          rw [hpt, Fin.append_right, Circuit.eval_wiring, Function.comp_apply, Fin.append_right,
            matEncode_apply, encodeVec_finProd]; rfl
      · rw [eval_bfMulCircuit hd]
        simp [berkowitzRow_apply, berkowitzCol_apply, h.1, h.2]
    · rw [Circuit.eval_pi]
      dsimp only
      rw [eval_constBitCircuit]
      have h0 : berkowitzRow A k u * (berkowitzTail A k ^ e) u v * berkowitzCol A k v = 0 := by
        by_cases hu : k < u
        · have hv : ¬ k < v := fun hv => h ⟨hu, hv⟩
          simp [berkowitzCol_apply, hv]
        · simp [berkowitzRow_apply, hu]
      rw [h0, map_zero]; rfl
  · rw [eval_bfSumCircuit hd]
    congr 1
    rw [berkowitzTerm_eq_sum, ← Fintype.sum_prod_type', ← Fintype.sum_equiv finProdFinEquiv.symm _ _
      (fun _ => rfl)]

private theorem size_berkowitzTermCircuit_le {m : ℕ} (hm : 1 ≤ m) (k : Fin m) {e : ℕ}
    (he : e ≤ m) :
    (berkowitzTermCircuit m d hd k e).size ≤ 100 * m ^ 4 * d ^ 3 := by
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
  have hm_max : max 1 m = m := max_eq_right hm
  have he_max : max 1 e ≤ m := max_le hm he
  have hmm1 : 1 ≤ m * m := Nat.mul_pos hm hm
  rw [berkowitzTermCircuit, Circuit.size_comp, Circuit.size_comp, Circuit.size_append,
    Circuit.size_comp, Circuit.size_wiring, add_zero, size_piBlock, Circuit.size_pi]
  have h2 : (matProdListCircuit e m d hd).size ≤ 54 * m ^ 4 * d ^ 3 := by
    calc (matProdListCircuit e m d hd).size
        ≤ 54 * max 1 e * max 1 m ^ 3 * d ^ 3 := size_matProdListCircuit_le e m d hd
      _ ≤ 54 * m * m ^ 3 * d ^ 3 := by rw [hm_max]; gcongr
      _ = 54 * m ^ 4 * d ^ 3 := by ring
  have h4 : (bfSumCircuit (m * m) d).size ≤ 12 * m ^ 2 * d := by
    have h := size_bfSumCircuit_le (m * m) d
    rw [max_eq_right hmm1] at h
    calc (bfSumCircuit (m * m) d).size ≤ 12 * (m * m) * d := h
      _ = 12 * m ^ 2 * d := by ring
  refine (Nat.add_le_add
    (Nat.add_le_add (?_ : _ ≤ m ^ 3 * d) h2)
    (Nat.add_le_add (?_ : _ ≤ 28 * m ^ 2 * d ^ 3) h4)).trans ?_
  · calc ∑ idx : Fin (e * (m * m * d)),
            (let q := finProdFinEquiv.symm idx
            let p := finProdFinEquiv.symm q.2
            let uv := finProdFinEquiv.symm p.1
            if k < uv.1 ∧ k < uv.2 then Circuit.wiring signature fun _ => q.2
            else constBitCircuit (m * m * d) false).size
        ≤ ∑ _idx : Fin (e * (m * m * d)), 1 :=
          Finset.sum_le_sum fun _ _ => by dsimp only; split_ifs <;> simp [size_constBitCircuit]
      _ = e * (m * m * d) := by simp
      _ ≤ m * (m * m * d) := Nat.mul_le_mul_right _ he
      _ = m ^ 3 * d := by ring
  · refine (Finset.sum_le_sum fun uv _ => (?_ : _ ≤ 28 * d ^ 3)).trans ?_
    · dsimp only
      split_ifs
      · have hsm : ∀ {a b c : ℕ} (f : Fin a → Fin b) (C : Circuit signature a c),
            (C.mapInputs f).size = C.size := fun _ _ => rfl
        rw [Circuit.size_comp, hsm, Circuit.size_append, Circuit.size_comp,
          Circuit.size_wiring, add_zero, Circuit.size_pi,
          Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp, zero_add]
        have hmul := size_bfMulCircuit_le d hd
        omega
      · rw [Circuit.size_pi]
        simp only [size_constBitCircuit, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
        have hd3 : d ≤ d ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) d
        omega
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact le_of_eq (by ring)
  · have hpow_m2 : m ^ 2 ≤ m ^ 4 := by nlinarith
    have hpow_m3 : m ^ 3 ≤ m ^ 4 := by nlinarith
    have hpow_d : d ≤ d ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) d
    nlinarith

private theorem depth_berkowitzTermCircuit_le {m : ℕ} (hm : 1 ≤ m) (k : Fin m) {e : ℕ}
    (he : e ≤ m) :
    (berkowitzTermCircuit m d hd k e).depth ≤
      Nat.clog 2 m * (6 * Nat.clog 2 d + 3 * Nat.clog 2 m + 4) +
        12 * Nat.clog 2 d + 6 * Nat.clog 2 m + 9 := by
  have hm_max : max 1 m = m := max_eq_right hm
  have he_max : max 1 e ≤ m := max_le hm he
  have hmm1 : 1 ≤ m * m := Nat.mul_pos hm hm
  rw [berkowitzTermCircuit]
  refine (Circuit.depth_comp_le _ _).trans ?_
  refine (Nat.add_le_add (?_ : _ ≤ 12 * Nat.clog 2 d + 6 * Nat.clog 2 m + 7)
    (?_ : _ ≤ Nat.clog 2 m * (6 * Nat.clog 2 d + 3 * Nat.clog 2 m + 4) + 2)).trans (by omega)
  · refine (Circuit.depth_comp_le _ _).trans ?_
    have hs := depth_bfSumCircuit_le (m * m) d
    rw [max_eq_right hmm1] at hs
    have hclog_mm : Nat.clog 2 (m * m) ≤ 2 * Nat.clog 2 m := by
      refine Nat.clog_le_of_le_pow ?_
      calc m * m ≤ 2 ^ Nat.clog 2 m * 2 ^ Nat.clog 2 m :=
            Nat.mul_le_mul (Nat.le_pow_clog (by decide) m) (Nat.le_pow_clog (by decide) m)
        _ = 2 ^ (2 * Nat.clog 2 m) := by rw [← pow_add, two_mul]
    refine (Nat.add_le_add hs (depth_piBlock_le _ (D := 12 * Nat.clog 2 d + 6) fun uv => ?_)).trans
      (by omega)
    dsimp only
    split_ifs
    · refine (Circuit.depth_comp_le _ _).trans ?_
      refine (Nat.add_le_add ((depth_mapInputs_le _ _).trans (depth_bfMulCircuit_le d hd))
        ((Circuit.depth_append_le _ _).trans
          (max_le (?_ : _ ≤ 6 * Nat.clog 2 d + 3) (by simp)))).trans (by omega)
      refine (Circuit.depth_comp_le _ _).trans ?_
      refine (Nat.add_le_add (depth_bfMulCircuit_le d hd)
        (Circuit.depth_pi_le _ (D := 0) fun _ => by split_ifs <;> simp)).trans (by omega)
    · exact (Circuit.depth_pi_le _ (D := 1) fun _ => by rw [depth_constBitCircuit]).trans (by omega)
  · refine (Circuit.depth_append_le _ _).trans (max_le ?_ (by simp))
    refine (Circuit.depth_comp_le _ _).trans ?_
    have hp := depth_matProdListCircuit_le e m d hd
    rw [hm_max] at hp
    have hclog : Nat.clog 2 (max 1 e) ≤ Nat.clog 2 m := Nat.clog_mono_right 2 he_max
    refine (Nat.add_le_add hp (Circuit.depth_pi_le _ (D := 1) fun _ => by
      dsimp only; split_ifs <;> simp [depth_constBitCircuit])).trans ?_
    nlinarith

/-- Berkowitz determinant circuit computing `A.det` over `BinaryField d` (`CharP = 2`). -/
private noncomputable def berkowitzDetCircuit (m d : ℕ) (hd : d ≠ 0) :
    Circuit signature (m * m * d) d :=
  let toeplitzEntry (k : Fin m) (ij : Fin ((m + 1) * (m + 1))) :
      Circuit signature (m * m * d) d :=
    let p := finProdFinEquiv.symm ij
    let i := p.1
    let j := p.2
    if i.val ≤ m - k.val ∧ j.val < m - k.val then
      if i.val = j.val then
        Circuit.pi fun b => constBitCircuit (m * m * d) (BinaryField.equivBits hd 1 b)
      else if i.val = j.val + 1 then
        Circuit.wiring signature fun b => finProdFinEquiv (finProdFinEquiv (k, k), b)
      else if j.val + 2 ≤ i.val then
        berkowitzTermCircuit m d hd k (i.val - j.val - 2)
      else
        Circuit.pi fun _ => constBitCircuit (m * m * d) false
    else
      Circuit.pi fun _ => constBitCircuit (m * m * d) false
  let allToeplitz : Circuit signature (m * m * d) (m * ((m + 1) * (m + 1) * d)) :=
    piBlock fun k : Fin m => piBlock (toeplitzEntry k)
  let prodMat : Circuit signature (m * m * d) ((m + 1) * (m + 1) * d) :=
    (matProdListCircuit m (m + 1) d hd).comp allToeplitz
  prodMat.comapOutputs fun b : Fin d => finProdFinEquiv (finProdFinEquiv (Fin.last m, 0), b)

private theorem eval_berkowitzDetCircuit (m : ℕ) (A : Matrix (Fin m) (Fin m) (BinaryField d)) :
    (berkowitzDetCircuit m d hd).eval interpretation (matEncode m hd A) =
      BinaryField.equivBits hd A.det := by
  have hneg : ∀ x : BinaryField d, -x = x := fun x => by
    have h2 : (2 : BinaryField d) = 0 := CharP.cast_eq_zero (BinaryField d) 2
    have hxx : x + x = 0 := by rw [← two_mul, h2, zero_mul]
    exact neg_eq_iff_add_eq_zero.mpr hxx
  funext b
  rw [berkowitzDetCircuit, Circuit.eval_comapOutputs, Function.comp_apply, Circuit.eval_comp]
  trans (matProdListCircuit m (m + 1) d hd).eval interpretation
      (encodeVec (matEncode (m + 1) hd) (berkowitzToeplitz A))
      (finProdFinEquiv (finProdFinEquiv (Fin.last m, 0), b))
  · congr 1
    funext idx
    obtain ⟨⟨k, idx2⟩, rfl⟩ := finProdFinEquiv.surjective idx
    obtain ⟨⟨ij, b2⟩, rfl⟩ := finProdFinEquiv.surjective idx2
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective ij
    rw [eval_piBlock, eval_piBlock, encodeVec_finProd, matEncode_apply, berkowitzToeplitz_apply]
    dsimp only
    simp only [Equiv.symm_apply_apply]
    split_ifs with h1 h2 h3 h4
    · rw [Circuit.eval_pi]; dsimp only; rw [eval_constBitCircuit]
    · rw [Circuit.eval_wiring, Function.comp_apply, matEncode_apply, hneg]
    · rw [eval_berkowitzTermCircuit hd, hneg]
    · rw [Circuit.eval_pi]; dsimp only; rw [eval_constBitCircuit, map_zero]; rfl
    · rw [Circuit.eval_pi]; dsimp only; rw [eval_constBitCircuit, map_zero]; rfl
  · rw [eval_matProdListCircuit hd m (m + 1), matEncode_apply,
      berkowitz_det_eq_prod_entry_charTwo]

private theorem size_berkowitzDetCircuit_le {m : ℕ} (hm : 1 ≤ m) :
    (berkowitzDetCircuit m d hd).size ≤ 200 * (m + 1) ^ 7 * d ^ 3 := by
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
  have hm_max : max 1 m = m := max_eq_right hm
  have hm1_max : max 1 (m + 1) = m + 1 := max_eq_right (by omega)
  have hprod : (matProdListCircuit m (m + 1) d hd).size ≤ 54 * (m + 1) ^ 4 * d ^ 3 := by
    have h := size_matProdListCircuit_le m (m + 1) d hd
    rw [hm_max, hm1_max] at h
    calc (matProdListCircuit m (m + 1) d hd).size
        ≤ 54 * m * (m + 1) ^ 3 * d ^ 3 := h
      _ ≤ 54 * (m + 1) * (m + 1) ^ 3 * d ^ 3 := by gcongr; omega
      _ = 54 * (m + 1) ^ 4 * d ^ 3 := by ring
  have hsc : ∀ {a b c : ℕ} (f : Fin c → Fin b) (C : Circuit signature a b),
      (C.comapOutputs f).size = C.size := fun _ _ => rfl
  rw [berkowitzDetCircuit, hsc, Circuit.size_comp, size_piBlock]
  refine (Nat.add_le_add (?_ : _ ≤ 100 * (m + 1) ^ 7 * d ^ 3) hprod).trans ?_
  · refine (Finset.sum_le_sum fun k _ => (?_ : _ ≤ 100 * (m + 1) ^ 6 * d ^ 3)).trans ?_
    · rw [size_piBlock]
      refine (Finset.sum_le_sum fun ij _ => (?_ : _ ≤ 100 * m ^ 4 * d ^ 3)).trans ?_
      · dsimp only
        have hm4_1 : 1 ≤ m ^ 4 := Nat.one_le_pow 4 m hm
        have hd3 : d ≤ d ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) d
        split_ifs with h1 h2 h3 h4
        · rw [Circuit.size_pi]
          simp only [size_constBitCircuit, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
          nlinarith
        · rw [Circuit.size_wiring]; exact Nat.zero_le _
        · exact size_berkowitzTermCircuit_le hd hm k (by omega)
        · rw [Circuit.size_pi]
          simp only [size_constBitCircuit, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
          nlinarith
        · rw [Circuit.size_pi]
          simp only [size_constBitCircuit, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
          nlinarith
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hm4 : m ^ 4 ≤ (m + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ m) 4
        calc (m + 1) * (m + 1) * (100 * m ^ 4 * d ^ 3)
            ≤ (m + 1) * (m + 1) * (100 * (m + 1) ^ 4 * d ^ 3) := by gcongr
          _ = 100 * (m + 1) ^ 6 * d ^ 3 := by ring
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      calc m * (100 * (m + 1) ^ 6 * d ^ 3)
          ≤ (m + 1) * (100 * (m + 1) ^ 6 * d ^ 3) := by gcongr; omega
        _ = 100 * (m + 1) ^ 7 * d ^ 3 := by ring
  · have h47 : (m + 1) ^ 4 ≤ (m + 1) ^ 7 := Nat.pow_le_pow_right (by omega) (by decide)
    have h54 : 54 * (m + 1) ^ 4 * d ^ 3 ≤ 54 * (m + 1) ^ 7 * d ^ 3 := by gcongr
    have h154 : 100 * (m + 1) ^ 7 * d ^ 3 + 54 * (m + 1) ^ 7 * d ^ 3 =
        154 * ((m + 1) ^ 7 * d ^ 3) := by ring
    have h200 : 200 * (m + 1) ^ 7 * d ^ 3 = 200 * ((m + 1) ^ 7 * d ^ 3) := by ring
    omega

private theorem depth_berkowitzDetCircuit_le {m : ℕ} (hm : 1 ≤ m) :
    (berkowitzDetCircuit m d hd).depth ≤
      2 * Nat.clog 2 m * (6 * Nat.clog 2 d + 3 * Nat.clog 2 (m + 1) + 4) +
        12 * Nat.clog 2 d + 6 * Nat.clog 2 m + 10 := by
  have hm_max : max 1 m = m := max_eq_right hm
  have hm1_max : max 1 (m + 1) = m + 1 := max_eq_right (by omega)
  have hclog_le : Nat.clog 2 m ≤ Nat.clog 2 (m + 1) := Nat.clog_mono_right 2 (Nat.le_succ m)
  rw [berkowitzDetCircuit]
  refine (depth_comapOutputs_le _ _).trans ((Circuit.depth_comp_le _ _).trans ?_)
  have hprod := depth_matProdListCircuit_le m (m + 1) d hd
  rw [hm_max, hm1_max] at hprod
  refine (Nat.add_le_add hprod (depth_piBlock_le _
      (D := Nat.clog 2 m * (6 * Nat.clog 2 d + 3 * Nat.clog 2 (m + 1) + 4) +
        12 * Nat.clog 2 d + 6 * Nat.clog 2 m + 9)
      fun k => depth_piBlock_le _ fun ij => ?_)).trans (by nlinarith)
  dsimp only
  split_ifs with h1 h2 h3 h4
  · exact (Circuit.depth_pi_le _ (D := 1) fun _ => by rw [depth_constBitCircuit]).trans (by omega)
  · rw [Circuit.depth_wiring]; exact Nat.zero_le _
  · have ht := depth_berkowitzTermCircuit_le hd hm k
      (e := (finProdFinEquiv.symm ij).1.val - (finProdFinEquiv.symm ij).2.val - 2) (by omega)
    have hmul_le : Nat.clog 2 m * (6 * Nat.clog 2 d + 3 * Nat.clog 2 m + 4) ≤
        Nat.clog 2 m * (6 * Nat.clog 2 d + 3 * Nat.clog 2 (m + 1) + 4) := by gcongr
    omega
  · exact (Circuit.depth_pi_le _ (D := 1) fun _ => by rw [depth_constBitCircuit]).trans (by omega)
  · exact (Circuit.depth_pi_le _ (D := 1) fun _ => by rw [depth_constBitCircuit]).trans (by omega)

/-! ### Gram matrix evaluation circuit at fixed `α ∈ BinaryField d` -/

private theorem evalGramMatrix_bit {m n : ℕ} (hn : 2 * m * m ≤ n) (x : BitString n)
    (α : BinaryField d) (i j : Fin m) (b : Fin d) :
    BinaryField.equivBits hd (evalGramMatrix (bitsToMatrix m n hn x) α i j) b =
      ∑ ℓ : Fin (2 * m),
        if BinaryField.equivBits hd (α ^ ℓ.val) b then
          (x ⟨ℓ.val * m + i.val, by have := ℓ.isLt; have := i.isLt; nlinarith⟩ &&
            x ⟨ℓ.val * m + j.val, by have := ℓ.isLt; have := j.isLt; nlinarith⟩)
        else false := by
  rw [evalGramMatrix_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [bitsToMatrix_apply]
  cases hx1 : x ⟨ℓ.val * m + i.val, by have := ℓ.isLt; have := i.isLt; nlinarith⟩ <;>
    cases hx2 : x ⟨ℓ.val * m + j.val, by have := ℓ.isLt; have := j.isLt; nlinarith⟩ <;>
    simp [bitEquiv_symm_false, bitEquiv_symm_true] <;> rfl

/-- Circuit computing `matEncode m hd (evalGramMatrix (bitsToMatrix m n hn x) α)` from `x`. -/
private noncomputable def evalGramCircuit (m n d : ℕ) (hn : 2 * m * m ≤ n) (hd : d ≠ 0)
    (α : BinaryField d) : Circuit signature n (m * m * d) :=
  Circuit.pi fun idx : Fin (m * m * d) =>
    let p := finProdFinEquiv.symm idx
    let ij := finProdFinEquiv.symm p.1
    let i := ij.1
    let j := ij.2
    let b := p.2
    (xorListCircuit (2 * m)).comp (Circuit.pi fun ℓ : Fin (2 * m) =>
      if BinaryField.equivBits hd (α ^ ℓ.val) b then
        and2Circuit.mapInputs
          ![⟨ℓ.val * m + i.val, by have := ℓ.isLt; have := i.isLt; nlinarith⟩,
            ⟨ℓ.val * m + j.val, by have := ℓ.isLt; have := j.isLt; nlinarith⟩]
      else
        constBitCircuit n false)

private theorem eval_evalGramCircuit {m n : ℕ} (hn : 2 * m * m ≤ n) (α : BinaryField d)
    (x : BitString n) :
    (evalGramCircuit m n d hn hd α).eval interpretation x =
      matEncode m hd (evalGramMatrix (bitsToMatrix m n hn x) α) := by
  funext idx
  obtain ⟨⟨ij, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective ij
  rw [evalGramCircuit, Circuit.eval_pi]
  dsimp only
  rw [Circuit.eval_comp, eval_xorListCircuit, matEncode_apply, evalGramMatrix_bit hd hn x α i j b]
  simp only [Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Circuit.eval_pi]
  dsimp only
  split_ifs
  · rw [Circuit.eval_mapInputs, eval_and2Circuit]; rfl
  · rw [eval_constBitCircuit]

private theorem size_evalGramCircuit_le {m n : ℕ} (hm : 1 ≤ m) (hn : 2 * m * m ≤ n)
    (α : BinaryField d) :
    (evalGramCircuit m n d hn hd α).size ≤ 26 * m ^ 3 * d := by
  rw [evalGramCircuit, Circuit.size_pi]
  refine (Finset.sum_le_sum fun idx _ => (?_ : _ ≤ 26 * m)).trans ?_
  · dsimp only
    rw [Circuit.size_comp, Circuit.size_pi]
    have h2 := size_xorListCircuit_le (2 * m)
    rw [max_eq_right (by omega : 1 ≤ 2 * m)] at h2
    refine (Nat.add_le_add (?_ : _ ≤ 2 * m) h2).trans (by omega)
    calc ∑ ℓ : Fin (2 * m), _ ≤ ∑ _ℓ : Fin (2 * m), 1 :=
          Finset.sum_le_sum fun _ _ => by
            split_ifs <;> simp [size_and2Circuit, size_constBitCircuit]
      _ = 2 * m := by simp
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring_nf
    exact le_rfl

private theorem depth_evalGramCircuit_le {m n : ℕ} (hm : 1 ≤ m) (hn : 2 * m * m ≤ n)
    (α : BinaryField d) :
    (evalGramCircuit m n d hn hd α).depth ≤ 3 * Nat.clog 2 m + 5 := by
  rw [evalGramCircuit]
  refine Circuit.depth_pi_le _ fun idx => ?_
  dsimp only
  refine (Circuit.depth_comp_le _ _).trans ?_
  have h1 := depth_xorListCircuit_le (2 * m)
  rw [max_eq_right (by omega : 1 ≤ 2 * m)] at h1
  have hclog : Nat.clog 2 (2 * m) ≤ Nat.clog 2 m + 1 := by
    refine Nat.clog_le_of_le_pow ?_
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide) m)
  refine (Nat.add_le_add h1 (Circuit.depth_pi_le _ fun _ => (?_ : _ ≤ 1))).trans (by omega)
  split_ifs
  · exact (depth_mapInputs_le _ _).trans (by rw [depth_and2Circuit])
  · rw [depth_constBitCircuit]

end BerkowitzCircuits

/-! ### Putting it together: `fullRankCircuit` in depth `O((log m)²)` and size `poly(m)` -/

/-- Degree `d(m) = 2 * ⌈log₂ m⌉ + 2` for the extension field `BinaryField (d m)`, guaranteeing
`2 * m * m < 2 ^ (d m)` and `2 ^ (d m) ≤ 16 * m * m` for all `m ≥ 1`. -/
private def fieldDeg (m : ℕ) : ℕ :=
  2 * Nat.clog 2 m + 2

private theorem fieldDeg_ne_zero (m : ℕ) : fieldDeg m ≠ 0 := by
  unfold fieldDeg; omega

private theorem two_mul_sq_lt_pow_fieldDeg {m : ℕ} (hm : 1 ≤ m) :
    m * (2 * m) < 2 ^ fieldDeg m := by
  have h1 : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by decide) m
  have h2 : m * m ≤ 2 ^ (2 * Nat.clog 2 m) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul h1 h1
  have h3 : 2 ^ fieldDeg m = 4 * 2 ^ (2 * Nat.clog 2 m) := by
    unfold fieldDeg
    rw [pow_add]
    ring
  nlinarith

private theorem pow_fieldDeg_le {m : ℕ} (hm : 1 ≤ m) :
    2 ^ fieldDeg m ≤ 16 * m * m := by
  have hpow : 2 ^ Nat.clog 2 m ≤ 2 * m := by
    by_cases h1 : m ≤ 1
    · have : m = 1 := le_antisymm h1 hm
      simp [this]
    · have hgt : 1 < m := by omega
      have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) hgt
      have hlt : 2 ^ (Nat.clog 2 m - 1) < m := Nat.pow_pred_clog_lt_self 2 hgt
      have heq : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      omega
  have hsq : 2 ^ Nat.clog 2 m * 2 ^ Nat.clog 2 m ≤ (2 * m) * (2 * m) :=
    Nat.mul_le_mul hpow hpow
  have h3 : 2 ^ fieldDeg m = 4 * (2 ^ Nat.clog 2 m * 2 ^ Nat.clog 2 m) := by
    unfold fieldDeg
    rw [pow_add, two_mul, pow_add]
    ring
  nlinarith

/-- Explicit `NC²` De Morgan Boolean circuit on `n` bits (`2 m² ≤ n`) testing whether
`(bitsToMatrix m n hn x).rank = m`. -/
noncomputable def fullRankCircuit (m n : ℕ) (hn : 2 * m * m ≤ n) : Circuit signature n 1 :=
  let d := fieldDeg m
  let hd := fieldDeg_ne_zero m
  let singleAlpha (idx : Fin (2 ^ d)) : Circuit signature n 1 :=
    let α := (BinaryField.equivFin hd).symm idx
    (orListCircuit d).comp ((berkowitzDetCircuit m d hd).comp (evalGramCircuit m n d hn hd α))
  (orListCircuit (2 ^ d)).comp (Circuit.pi singleAlpha)

/-- **Correctness of `fullRankCircuit`**: on every `x : BitString n` (`m ≥ 1`, `2 m² ≤ n`),
`fullRankCircuit` outputs `decide ((bitsToMatrix m n hn x).rank = m)`. -/
theorem eval_fullRankCircuit {m n : ℕ} (hm : 1 ≤ m) (hn : 2 * m * m ≤ n) (x : BitString n) :
    (fullRankCircuit m n hn).eval interpretation x 0 =
      decide ((bitsToMatrix m n hn x).rank = m) := by
  set d := fieldDeg m
  have hd : d ≠ 0 := fieldDeg_ne_zero m
  rw [fullRankCircuit, Circuit.eval_comp, eval_orListCircuit, Bool.eq_iff_iff,
    decide_eq_true_iff, decide_eq_true_iff,
    rank_eq_iff_exists_eval_binaryField_det_ne_zero hd (two_mul_sq_lt_pow_fieldDeg hm)]
  constructor
  · rintro ⟨idx, hidx⟩
    rw [Circuit.eval_pi] at hidx
    dsimp only at hidx
    rw [Circuit.eval_comp, eval_orListCircuit, decide_eq_true_iff] at hidx
    obtain ⟨b, hb⟩ := hidx
    rw [Circuit.eval_comp, eval_evalGramCircuit hd hn, eval_berkowitzDetCircuit hd] at hb
    refine ⟨(BinaryField.equivFin hd).symm idx, fun h0 => ?_⟩
    rw [h0, map_zero] at hb
    exact Bool.false_ne_true hb
  · rintro ⟨α, hα⟩
    refine ⟨BinaryField.equivFin hd α, ?_⟩
    rw [Circuit.eval_pi]
    dsimp only
    rw [Circuit.eval_comp, eval_orListCircuit, decide_eq_true_iff]
    rw [Circuit.eval_comp, eval_evalGramCircuit hd hn, eval_berkowitzDetCircuit hd,
      Equiv.symm_apply_apply]
    have hne : BinaryField.equivBits hd (evalGramMatrix (bitsToMatrix m n hn x) α).det ≠ 0 := by
      intro h0
      exact hα ((BinaryField.equivBits hd).injective (h0.trans (map_zero _).symm))
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
    exact ⟨b, Bool.eq_true_of_not_eq_false hb⟩

/-- **Depth bound for `fullRankCircuit`**: `depth ≤ 120 * (Nat.log 2 m + 1) ^ 2` for all `m ≥ 1`. -/
theorem depth_fullRankCircuit_le {m n : ℕ} (hm : 1 ≤ m) (hn : 2 * m * m ≤ n) :
    (fullRankCircuit m n hn).depth ≤ 120 * (Nat.log 2 m + 1) ^ 2 := by
  set d := fieldDeg m
  have hd : d ≠ 0 := fieldDeg_ne_zero m
  set L := Nat.log 2 m + 1
  have hL1 : 1 ≤ L := by omega
  have hclog_m : Nat.clog 2 m ≤ L := by
    have hlt : m < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) m
    exact Nat.clog_le_of_le_pow (Nat.le_of_lt hlt)
  have hclog_m1 : Nat.clog 2 (m + 1) ≤ L := by
    have hlt : m + 1 ≤ 2 ^ L := Nat.lt_pow_succ_log_self (by decide) m
    exact Nat.clog_le_of_le_pow hlt
  have hd_le : d ≤ 2 * L + 2 := by unfold d fieldDeg; omega
  have hclog_d : Nat.clog 2 d ≤ L + 1 := by
    have h2 : d ≤ 2 ^ (L + 1) := by
      have hpow : ∀ k : ℕ, 2 * (k + 1) + 2 ≤ 2 ^ (k + 2) := by
        intro k
        induction k with
        | zero => decide
        | succ k ih => rw [pow_succ']; omega
      have hL_eq : L = (L - 1) + 1 := by omega
      have hbound := hpow (L - 1)
      have hexp : L - 1 + 2 = L + 1 := by omega
      rw [← hL_eq, hexp] at hbound
      exact hd_le.trans hbound
    exact Nat.clog_le_of_le_pow h2
  have hclog_2d : Nat.clog 2 (2 ^ d) = d := Nat.clog_pow 2 d (by decide)
  rw [fullRankCircuit]
  refine (Circuit.depth_comp_le _ _).trans ?_
  have hor_out : (orListCircuit (2 ^ d)).depth ≤ d + 1 := by
    have h := depth_orListCircuit_le (2 ^ d)
    rw [max_eq_right Nat.one_le_two_pow, hclog_2d] at h
    exact h
  have hsingle : ∀ idx : Fin (2 ^ d),
      ((orListCircuit d).comp ((berkowitzDetCircuit m d hd).comp
        (evalGramCircuit m n d hn hd ((BinaryField.equivFin hd).symm idx)))).depth ≤
      2 * L * (6 * (L + 1) + 3 * L + 4) + 13 * (L + 1) + 9 * L + 16 := by
    intro idx
    refine (Circuit.depth_comp_le _ _).trans ?_
    have ho := depth_orListCircuit_le d
    rw [max_eq_right (Nat.pos_of_ne_zero hd)] at ho
    refine (Nat.add_le_add ho (Circuit.depth_comp_le _ _)).trans ?_
    have hb := depth_berkowitzDetCircuit_le hd hm
    have hg := depth_evalGramCircuit_le hd hm hn ((BinaryField.equivFin hd).symm idx)
    have hprod_le :
        2 * Nat.clog 2 m * (6 * Nat.clog 2 d + 3 * Nat.clog 2 (m + 1) + 4) ≤
          2 * L * (6 * (L + 1) + 3 * L + 4) := by
      gcongr
    omega
  refine (Nat.add_le_add hor_out (Circuit.depth_pi_le _ fun idx => hsingle idx)).trans ?_
  nlinarith

/-- **Polynomial size bound for `fullRankCircuit`**: `size ≤ 500000 * (m + 1) ^ 12` for all
`m ≥ 1`. -/
theorem size_fullRankCircuit_le {m n : ℕ} (hm : 1 ≤ m) (hn : 2 * m * m ≤ n) :
    (fullRankCircuit m n hn).size ≤ 500000 * (m + 1) ^ 12 := by
  set d := fieldDeg m
  have hd : d ≠ 0 := fieldDeg_ne_zero m
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
  have hpow : 2 ^ d ≤ 16 * m * m := pow_fieldDeg_le hm
  have hd_le : d ≤ 2 * (m + 1) := by
    have hclog : Nat.clog 2 m ≤ m := by
      have : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
      exact Nat.clog_le_of_le_pow this
    unfold d fieldDeg
    omega
  have hd3 : d ^ 3 ≤ 8 * (m + 1) ^ 3 := by
    calc d ^ 3 ≤ (2 * (m + 1)) ^ 3 := Nat.pow_le_pow_left hd_le 3
      _ = 8 * (m + 1) ^ 3 := by ring
  rw [fullRankCircuit, Circuit.size_comp, Circuit.size_pi]
  have hor_out : (orListCircuit (2 ^ d)).size ≤ 64 * (m + 1) ^ 2 := by
    have h := size_orListCircuit_le (2 ^ d)
    rw [max_eq_right Nat.one_le_two_pow] at h
    nlinarith
  have hsingle : ∀ idx : Fin (2 ^ d),
      ((orListCircuit d).comp ((berkowitzDetCircuit m d hd).comp
        (evalGramCircuit m n d hn hd ((BinaryField.equivFin hd).symm idx)))).size ≤
      2000 * (m + 1) ^ 10 := by
    intro idx
    rw [Circuit.size_comp, Circuit.size_comp]
    have ho := size_orListCircuit_le d
    rw [max_eq_right hd1] at ho
    have hb := size_berkowitzDetCircuit_le hd hm
    have hg := size_evalGramCircuit_le hd hm hn ((BinaryField.equivFin hd).symm idx)
    have h1 : 4 * d ≤ 8 * (m + 1) ^ 10 := by
      have : m + 1 ≤ (m + 1) ^ 10 := Nat.le_self_pow (by decide) (m + 1)
      omega
    have h2 : 200 * (m + 1) ^ 7 * d ^ 3 ≤ 1600 * (m + 1) ^ 10 := by
      calc 200 * (m + 1) ^ 7 * d ^ 3
          ≤ 200 * (m + 1) ^ 7 * (8 * (m + 1) ^ 3) := by gcongr
        _ = 1600 * (m + 1) ^ 10 := by ring
    have h3 : 26 * m ^ 3 * d ≤ 52 * (m + 1) ^ 10 := by
      have hm3 : m ^ 3 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ m) 3
      have h410 : (m + 1) ^ 4 ≤ (m + 1) ^ 10 := Nat.pow_le_pow_right (by omega) (by decide)
      calc 26 * m ^ 3 * d ≤ 26 * (m + 1) ^ 3 * (2 * (m + 1)) := by gcongr
        _ = 52 * (m + 1) ^ 4 := by ring
        _ ≤ 52 * (m + 1) ^ 10 := by gcongr
    omega
  refine (Nat.add_le_add
    ((Finset.sum_le_sum fun idx _ => hsingle idx).trans
      (?_ : _ ≤ 32000 * (m + 1) ^ 12)) hor_out).trans ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h2d_le : 2 ^ d ≤ 16 * (m + 1) ^ 2 := by nlinarith
    calc 2 ^ d * (2000 * (m + 1) ^ 10)
        ≤ 16 * (m + 1) ^ 2 * (2000 * (m + 1) ^ 10) := Nat.mul_le_mul_right _ h2d_le
      _ = 32000 * (m + 1) ^ 12 := by ring
  · have h212 : (m + 1) ^ 2 ≤ (m + 1) ^ 12 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith

/-- **Existence of an `NC²` bounded fan-in circuit for `𝔽₂` full rank**: for every `m ≥ 1` and
`n ≥ 2 m²`, the full-rank test `x ↦ decide ((bitsToMatrix m n hn x).rank = m)` is computed by a
De Morgan circuit (fan-in at most `2`) of depth at most `120 * (Nat.log 2 m + 1) ^ 2` and size at
most `500000 * (m + 1) ^ 12`. -/
theorem exists_fullRank_circuit {m n : ℕ} (hm : 1 ≤ m) (hn : 2 * m * m ≤ n) :
    ∃ C : Circuit signature n 1,
      C.Computes interpretation (single fun x => decide ((bitsToMatrix m n hn x).rank = m)) ∧
      C.depth ≤ 120 * (Nat.log 2 m + 1) ^ 2 ∧
      C.size ≤ 500000 * (m + 1) ^ 12 := by
  refine ⟨fullRankCircuit m n hn, fun x => funext fun j => ?_, depth_fullRankCircuit_le hm hn,
    size_fullRankCircuit_le hm hn⟩
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  exact eval_fullRankCircuit hm hn x

end CslibFrontier.GF2RankCircuits
