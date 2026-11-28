module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.DualAdversary
public import CslibFrontier.Foundations.Data.BitString.Parity

import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import Mathlib.Tactic

/-!
# Pullback and Parity Composition of Dual Adversary Witnesses

This module proves functorial pullback and additive parity (`XOR`) composition for
`DualAdversaryWitness`:

## Main results

* `CslibFrontier.Quantum.DualAdversaryWitness.pullback`: pull back a dual adversary witness along
  an injective coordinate embedding `Fin m ↪ Fin N` preserving cost.
* `CslibFrontier.Quantum.DualAdversaryWitness.xorComposeSameOracle`: parity composition of `B`
  dual adversary witnesses over a shared oracle `BitString N` with additive cost `∑ r, W r`.
* `CslibFrontier.Quantum.DualAdversaryWitness.xorCompose`: blockwise parity composition of `B`
  dual adversary witnesses over `BitString (B * m)` with additive cost `∑ r, W r`.
-/

public section

namespace CslibFrontier.Quantum

open Cslib Cslib.BitString Finset

/-- Unflatten a bit string of length `n * m` into `n` blocks of length `m`. -/
def unflattenBlock {n m : ℕ} (x : BitString (n * m)) (i : Fin n) : BitString m :=
  fun j => x (finProdFinEquiv (i, j))

private theorem unflattenBlock_apply {n m : ℕ} (x : BitString (n * m)) (i : Fin n) (j : Fin m) :
    unflattenBlock x i j = x (finProdFinEquiv (i, j)) := rfl

/-- Pull back a `DualAdversaryWitness` on `BitString m` along an injective coordinate embedding
`emb : Fin m ↪ Fin N` to a promise domain `D' ⊆ BitString N`, preserving witness dimension and
cost. -/
noncomputable def DualAdversaryWitness.pullback {m N : ℕ}
    {D : Set (BitString m)} {f : BitString m → Bool}
    (w : DualAdversaryWitness D f) (emb : Fin m ↪ Fin N)
    (D' : Set (BitString N)) (hD : ∀ x ∈ D', x ∘ emb ∈ D) :
    DualAdversaryWitness D' (fun x => f (x ∘ emb)) where
  hdim := w.hdim
  cost := w.cost
  cost_nonneg := w.cost_nonneg
  u x p h := ∑ j ∈ Finset.univ.filter (fun j : Fin m => emb j = p), w.u (x ∘ emb) j h
  v y p h := ∑ j ∈ Finset.univ.filter (fun j : Fin m => emb j = p), w.v (y ∘ emb) j h
  inner_eq_one := by
    intro x hxD hfx y hyD hfy
    have hterm : ∀ p : Fin N,
        (if x p ≠ y p then
          ∑ h : Fin w.hdim,
            (∑ j ∈ Finset.univ.filter (fun j : Fin m => emb j = p), w.u (x ∘ emb) j h) *
            (∑ j ∈ Finset.univ.filter (fun j : Fin m => emb j = p), w.v (y ∘ emb) j h)
        else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => emb j = p),
          if (x ∘ emb) j ≠ (y ∘ emb) j then
            ∑ h : Fin w.hdim, w.u (x ∘ emb) j h * w.v (y ∘ emb) j h
          else 0 := by
      intro p
      by_cases hmem : ∃ j : Fin m, emb j = p
      · obtain ⟨j₀, rfl⟩ := hmem
        have hfilt : Finset.univ.filter (fun j : Fin m => emb j = emb j₀) = {j₀} := by
          ext j; simp [emb.injective.eq_iff]
        rw [hfilt]; simp
      · push Not at hmem
        have hfilt : Finset.univ.filter (fun j : Fin m => emb j = p) = ∅ := by
          ext j; simp [hmem j]
        rw [hfilt]; simp
    rw [sum_congr rfl fun p _ => hterm p, sum_fiberwise Finset.univ emb]
    exact w.inner_eq_one (x ∘ emb) (hD x hxD) hfx (y ∘ emb) (hD y hyD) hfy
  u_norm_sq_le := by
    intro x hxD hfx
    have hterm : ∀ p : Fin N,
        ∑ h : Fin w.hdim,
          (∑ j ∈ Finset.univ.filter (fun j : Fin m => emb j = p), w.u (x ∘ emb) j h) ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => emb j = p),
          ∑ h : Fin w.hdim, (w.u (x ∘ emb) j h) ^ 2 := by
      intro p
      by_cases hmem : ∃ j : Fin m, emb j = p
      · obtain ⟨j₀, rfl⟩ := hmem
        have hfilt : Finset.univ.filter (fun j : Fin m => emb j = emb j₀) = {j₀} := by
          ext j; simp [emb.injective.eq_iff]
        rw [hfilt]; simp
      · push Not at hmem
        have hfilt : Finset.univ.filter (fun j : Fin m => emb j = p) = ∅ := by
          ext j; simp [hmem j]
        rw [hfilt]; simp
    rw [sum_congr rfl fun p _ => hterm p, sum_fiberwise Finset.univ emb]
    exact w.u_norm_sq_le (x ∘ emb) (hD x hxD) hfx
  v_norm_sq_le := by
    intro y hyD hfy
    have hterm : ∀ p : Fin N,
        ∑ h : Fin w.hdim,
          (∑ j ∈ Finset.univ.filter (fun j : Fin m => emb j = p), w.v (y ∘ emb) j h) ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => emb j = p),
          ∑ h : Fin w.hdim, (w.v (y ∘ emb) j h) ^ 2 := by
      intro p
      by_cases hmem : ∃ j : Fin m, emb j = p
      · obtain ⟨j₀, rfl⟩ := hmem
        have hfilt : Finset.univ.filter (fun j : Fin m => emb j = emb j₀) = {j₀} := by
          ext j; simp [emb.injective.eq_iff]
        rw [hfilt]; simp
      · push Not at hmem
        have hfilt : Finset.univ.filter (fun j : Fin m => emb j = p) = ∅ := by
          ext j; simp [hmem j]
        rw [hfilt]; simp
    rw [sum_congr rfl fun p _ => hterm p, sum_fiberwise Finset.univ emb]
    exact w.v_norm_sq_le (y ∘ emb) (hD y hyD) hfy

@[simp]
theorem DualAdversaryWitness.pullback_cost {m N : ℕ}
    {D : Set (BitString m)} {f : BitString m → Bool}
    (w : DualAdversaryWitness D f) (emb : Fin m ↪ Fin N)
    (D' : Set (BitString N)) (hD : ∀ x ∈ D', x ∘ emb ∈ D) :
    (w.pullback emb D' hD).cost = w.cost := by
  rfl

private theorem sum_telescoping_xor_signs {B : ℕ} (a b : Fin B → Bool)
    (ha : parity B a = true) (hb : parity B b = false) :
    ∑ r : Fin B,
      (if a r ≠ b r then
        ∏ s ∈ Finset.univ.filter (fun s : Fin B => s < r), signVal (a s) * signVal (b s)
      else 0) = 1 := by
  let g : Fin B → ℝ := fun r => signVal (a r) * signVal (b r)
  let pref : ℕ → ℝ := fun t => ∏ s ∈ Finset.univ.filter (fun s : Fin B => s.1 < t), g s
  have hstep : ∀ r : Fin B,
      (if a r ≠ b r then pref r.1 else 0) = (pref r.1 - pref (r.1 + 1)) / 2 := by
    intro r
    have hfilt : Finset.univ.filter (fun s : Fin B => s.1 < r.1 + 1) =
        insert r (Finset.univ.filter (fun s : Fin B => s.1 < r.1)) := by
      ext s; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    have hnot : r ∉ Finset.univ.filter (fun s : Fin B => s.1 < r.1) := by simp
    have hnext : pref (r.1 + 1) = g r * pref r.1 := by
      dsimp [pref]; rw [hfilt, prod_insert hnot]
    rw [hnext]
    cases har : a r <;> cases hbr : b r <;> simp [g, har, hbr, signVal]
  have hrew : ∀ r : Fin B,
      (if a r ≠ b r then
        ∏ s ∈ Finset.univ.filter (fun s : Fin B => s < r), signVal (a s) * signVal (b s)
      else 0) = (pref r.1 - pref (r.1 + 1)) / 2 := fun r => by
    rw [← hstep r]
    have heq : (Finset.univ.filter fun s : Fin B => s < r) =
        Finset.univ.filter fun s : Fin B => s.1 < r.1 := by ext s; rfl
    dsimp only [pref, g]
    rw [heq]
  rw [sum_congr rfl fun r _ => hrew r,
    Fin.sum_univ_eq_sum_range (fun t => (pref t - pref (t + 1)) / 2),
    ← sum_div, Finset.sum_range_sub' pref B]
  have hp0 : pref 0 = 1 := by simp [pref]
  have hpB : pref B = -1 := by
    have hall : Finset.univ.filter (fun s : Fin B => s.1 < B) = Finset.univ := by
      ext s; simp
    have hprod : pref B = (∏ s : Fin B, signVal (a s)) * (∏ s : Fin B, signVal (b s)) := by
      dsimp [pref, g]; rw [hall, prod_mul_distrib]
    have haprod : ∏ s : Fin B, signVal (a s) = -1 := by
      rw [← chi_eq_prod_signVal, chi_eq_signVal_parityOn]
      change signVal (parity B a) = -1
      rw [ha]; rfl
    have hbprod : ∏ s : Fin B, signVal (b s) = 1 := by
      rw [← chi_eq_prod_signVal, chi_eq_signVal_parityOn]
      change signVal (parity B b) = 1
      rw [hb]; rfl
    rw [hprod, haprod, hbprod]; norm_num
  rw [hp0, hpB]; norm_num

/-- **XOR composition of dual adversary witnesses on a shared oracle**:
if `w r` is a dual adversary witness on `(D, f r)` over `BitString N` of cost `W r`, then
`fun x => parity B (fun r => f r x)` on `D` has a dual adversary witness of cost `∑ r, W r`. -/
noncomputable def DualAdversaryWitness.xorComposeSameOracle {B N : ℕ}
    {D : Set (BitString N)} {f : Fin B → BitString N → Bool}
    (w : ∀ r : Fin B, DualAdversaryWitness D (f r)) :
    DualAdversaryWitness D (fun x => parity B (fun r => f r x)) :=
  let H := Finset.univ.sup fun r' : Fin B => (w r').hdim
  let tagEquiv : Fin (B * (2 * H)) ≃ Fin B × Fin 2 × Fin H :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin B)) finProdFinEquiv.symm)
  { hdim := B * (2 * H)
    cost := ∑ r : Fin B, (w r).cost
    cost_nonneg := sum_nonneg fun r _ => (w r).cost_nonneg
    u := fun x p idx =>
      let r := (tagEquiv idx).1
      let tag := (tagEquiv idx).2.1
      let h := (tagEquiv idx).2.2
      if tag.1 = (f r x).toNat then
        if hh : h.1 < (w r).hdim then
          (∏ s ∈ Finset.univ.filter (fun s : Fin B => s < r), signVal (f s x)) *
          (if f r x then (w r).u x p ⟨h.1, hh⟩ else (w r).v x p ⟨h.1, hh⟩)
        else 0
      else 0
    v := fun y p idx =>
      let r := (tagEquiv idx).1
      let tag := (tagEquiv idx).2.1
      let h := (tagEquiv idx).2.2
      if tag.1 = (!(f r y)).toNat then
        if hh : h.1 < (w r).hdim then
          (∏ s ∈ Finset.univ.filter (fun s : Fin B => s < r), signVal (f s y)) *
          (if f r y then (w r).u y p ⟨h.1, hh⟩ else (w r).v y p ⟨h.1, hh⟩)
        else 0
      else 0
    inner_eq_one := by
      intro x hxD hfx y hyD hfy
      have hswap : ∀ p : Fin N,
          (if x p ≠ y p then
            ∑ idx : Fin (B * (2 * H)),
              (if (tagEquiv idx).2.1.1 = (f (tagEquiv idx).1 x).toNat then
                if hh : (tagEquiv idx).2.2.1 < (w (tagEquiv idx).1).hdim then
                  (∏ s ∈ Finset.univ.filter (fun s : Fin B => s < (tagEquiv idx).1),
                    signVal (f s x)) *
                  (if f (tagEquiv idx).1 x then (w (tagEquiv idx).1).u x p ⟨_, hh⟩
                    else (w (tagEquiv idx).1).v x p ⟨_, hh⟩)
                else 0 else 0) *
              (if (tagEquiv idx).2.1.1 = (!(f (tagEquiv idx).1 y)).toNat then
                if hh : (tagEquiv idx).2.2.1 < (w (tagEquiv idx).1).hdim then
                  (∏ s ∈ Finset.univ.filter (fun s : Fin B => s < (tagEquiv idx).1),
                    signVal (f s y)) *
                  (if f (tagEquiv idx).1 y then (w (tagEquiv idx).1).u y p ⟨_, hh⟩
                    else (w (tagEquiv idx).1).v y p ⟨_, hh⟩)
                else 0 else 0)
          else 0) =
          ∑ r : Fin B,
            if x p ≠ y p then
              if f r x ≠ f r y then
                (∏ s ∈ Finset.univ.filter (fun s : Fin B => s < r),
                  signVal (f s x) * signVal (f s y)) *
                ∑ h : Fin (w r).hdim,
                  (if f r x then (w r).u x p h else (w r).v x p h) *
                  (if f r y then (w r).u y p h else (w r).v y p h)
              else 0
            else 0 := by
        intro p
        by_cases hxy : x p = y p
        · simp [hxy]
        · simp only [ne_eq, hxy, not_false_eq_true, ↓reduceIte]
          rw [← Equiv.sum_comp tagEquiv.symm, Fintype.sum_prod_type]
          refine sum_congr rfl fun r _ => ?_
          have hH_ge : (w r).hdim ≤ H := Finset.le_sup (f := fun r' => (w r').hdim) (mem_univ r)
          rw [Fintype.sum_prod_type]
          by_cases hfr : f r x = f r y
          · simp only [hfr, not_true_eq_false, ↓reduceIte]
            refine sum_eq_zero fun tag _ => sum_eq_zero fun h _ => ?_
            have htag_simp : tagEquiv (tagEquiv.symm (r, tag, h)) = (r, tag, h) :=
              tagEquiv.apply_symm_apply _
            simp only [htag_simp, hfr]
            have hne_tag : (f r y).toNat ≠ (!(f r y)).toNat := by cases f r y <;> decide
            by_cases ht : tag.1 = (f r y).toNat
            · have ht2 : tag.1 ≠ (!(f r y)).toNat := by omega
              simp only [ht2, ↓reduceIte, mul_zero]
            · simp only [ht, ↓reduceIte, zero_mul]
          · simp only [hfr, not_false_eq_true, ↓reduceIte]
            have htag_eq : (!(f r y)).toNat = (f r x).toNat := by
              cases hx' : f r x <;> cases hy' : f r y <;> simp_all
            let tag₀ : Fin 2 := ⟨(f r x).toNat, by cases f r x <;> decide⟩
            rw [Finset.sum_eq_single tag₀]
            · simp only [Equiv.apply_symm_apply, htag_eq, tag₀, ↓reduceIte, prod_mul_distrib]
              rw [mul_sum]
              let gH : Fin H → ℝ := fun h =>
                (if hh : h.1 < (w r).hdim then
                  (∏ s ∈ Finset.univ.filter (fun s : Fin B => s < r), signVal (f s x)) *
                    (if f r x then (w r).u x p ⟨h.1, hh⟩ else (w r).v x p ⟨h.1, hh⟩)
                else 0) *
                (if hh : h.1 < (w r).hdim then
                  (∏ s ∈ Finset.univ.filter (fun s : Fin B => s < r), signVal (f s y)) *
                    (if f r y then (w r).u y p ⟨h.1, hh⟩ else (w r).v y p ⟨h.1, hh⟩)
                else 0)
              have hfilt : ∑ h : Fin H, gH h =
                  ∑ h ∈ Finset.univ.filter (fun h : Fin H => h.1 < (w r).hdim), gH h := by
                rw [← sum_filter_add_sum_filter_not Finset.univ (fun h : Fin H => h.1 < (w r).hdim)]
                have h0 : ∑ h ∈ Finset.univ.filter (fun h : Fin H => ¬ h.1 < (w r).hdim),
                    gH h = 0 :=
                  sum_eq_zero fun h hh => by simp [gH, (mem_filter.mp hh).2]
                rw [h0, add_zero]
              trans ∑ h : Fin H, gH h
              · refine sum_congr rfl fun h _ => ?_
                have hfst : (tagEquiv (tagEquiv.symm (r, tag₀, h))).1 = r :=
                  congrArg Prod.fst (tagEquiv.apply_symm_apply _)
                generalize (tagEquiv (tagEquiv.symm (r, tag₀, h))).1 = r' at hfst ⊢
                subst hfst; rfl
              rw [hfilt]
              refine Finset.sum_bij (fun h hh => (⟨h.1, (mem_filter.mp hh).2⟩ : Fin (w r).hdim))
                (fun _ _ => mem_univ _)
                (fun h₁ _ h₂ _ h => Fin.ext (congrArg (fun u : Fin (w r).hdim => u.val) h))
                (fun h _ => ⟨⟨h.1, h.2.trans_le hH_ge⟩, mem_filter.mpr ⟨mem_univ _, h.2⟩, rfl⟩)
                (fun h hh => by
                  have hlt : h.1 < (w r).hdim := (mem_filter.mp hh).2
                  simp only [gH, hlt, ↓reduceDIte]; ring)
            · intro t _ ht
              have hne : t.1 ≠ (f r x).toNat := fun h => ht (Fin.ext h)
              refine sum_eq_zero fun h _ => by simp [Equiv.apply_symm_apply, hne]
            · intro hnot; exact (hnot (mem_univ tag₀)).elim
      rw [sum_congr rfl fun p _ => hswap p, sum_comm]
      have hblock : ∀ r : Fin B,
          ∑ p : Fin N,
            (if x p ≠ y p then
              if f r x ≠ f r y then
                (∏ s ∈ Finset.univ.filter (fun s : Fin B => s < r),
                  signVal (f s x) * signVal (f s y)) *
                ∑ h : Fin (w r).hdim,
                  (if f r x then (w r).u x p h else (w r).v x p h) *
                  (if f r y then (w r).u y p h else (w r).v y p h)
              else 0
            else 0) =
          if f r x ≠ f r y then
            ∏ s ∈ Finset.univ.filter (fun s : Fin B => s < r), signVal (f s x) * signVal (f s y)
          else 0 := by
        intro r
        by_cases hfr : f r x = f r y
        · simp [hfr]
        · simp only [hfr, ne_eq, not_false_eq_true, ↓reduceIte]
          have hpull : ∀ p : Fin N,
              (if x p ≠ y p then
                (∏ s ∈ Finset.univ.filter (fun s : Fin B => s < r),
                  signVal (f s x) * signVal (f s y)) *
                ∑ h : Fin (w r).hdim,
                  (if f r x then (w r).u x p h else (w r).v x p h) *
                  (if f r y then (w r).u y p h else (w r).v y p h)
              else 0) =
              (∏ s ∈ Finset.univ.filter (fun s : Fin B => s < r),
                signVal (f s x) * signVal (f s y)) *
              (if x p ≠ y p then
                ∑ h : Fin (w r).hdim,
                  (if f r x then (w r).u x p h else (w r).v x p h) *
                  (if f r y then (w r).u y p h else (w r).v y p h)
              else 0) := fun p => by split_ifs <;> ring
          rw [sum_congr rfl fun p _ => hpull p, ← mul_sum]
          have h1 : ∑ p : Fin N,
              (if x p ≠ y p then
                ∑ h : Fin (w r).hdim,
                  (if f r x then (w r).u x p h else (w r).v x p h) *
                  (if f r y then (w r).u y p h else (w r).v y p h)
              else 0) = 1 := by
            cases hxr : f r x <;> cases hyr : f r y
            · exact (hfr (hxr.trans hyr.symm)).elim
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [← (w r).inner_eq_one y hyD hyr x hxD hxr]
              refine sum_congr rfl fun p _ => ?_
              by_cases hne : x p = y p
              · simp [hne]
              · have hne' : ¬ y p = x p := fun h => hne h.symm
                simp only [ne_eq, hne, hne', not_false_eq_true, ↓reduceIte]
                exact sum_congr rfl fun h _ => mul_comm _ _
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact (w r).inner_eq_one x hxD hxr y hyD hyr
            · exact (hfr (hxr.trans hyr.symm)).elim
          rw [h1, mul_one]
      rw [sum_congr rfl fun r _ => hblock r]
      exact sum_telescoping_xor_signs (fun r => f r x) (fun r => f r y) hfx hfy
    u_norm_sq_le := by
      intro x hxD _
      have hsq : ∀ p : Fin N,
          ∑ idx : Fin (B * (2 * H)),
            (if (tagEquiv idx).2.1.1 = (f (tagEquiv idx).1 x).toNat then
              if hh : (tagEquiv idx).2.2.1 < (w (tagEquiv idx).1).hdim then
                (∏ s ∈ Finset.univ.filter (fun s : Fin B => s < (tagEquiv idx).1),
                  signVal (f s x)) *
                (if f (tagEquiv idx).1 x then (w (tagEquiv idx).1).u x p ⟨_, hh⟩
                  else (w (tagEquiv idx).1).v x p ⟨_, hh⟩)
              else 0 else 0) ^ 2 =
          ∑ r : Fin B, ∑ h : Fin (w r).hdim,
            (if f r x then (w r).u x p h else (w r).v x p h) ^ 2 := by
        intro p
        rw [← Equiv.sum_comp tagEquiv.symm, Fintype.sum_prod_type]
        refine sum_congr rfl fun r _ => ?_
        have hH_ge : (w r).hdim ≤ H := Finset.le_sup (f := fun r' => (w r').hdim) (mem_univ r)
        let tag₀ : Fin 2 := ⟨(f r x).toNat, by cases f r x <;> decide⟩
        rw [Fintype.sum_prod_type, Finset.sum_eq_single tag₀]
        · simp only [Equiv.apply_symm_apply, tag₀, ↓reduceIte]
          have hsign_sq : (∏ s ∈ Finset.univ.filter (fun s : Fin B => s < r),
              signVal (f s x)) ^ 2 = 1 := by
            rw [← prod_pow]
            exact Finset.prod_eq_one fun s _ => by rw [sq, signVal_mul_self]
          let gH : Fin H → ℝ := fun h =>
            (if hh : h.1 < (w r).hdim then
              (∏ s ∈ Finset.univ.filter (fun s : Fin B => s < r), signVal (f s x)) *
                (if f r x then (w r).u x p ⟨h.1, hh⟩ else (w r).v x p ⟨h.1, hh⟩)
            else 0) ^ 2
          have hfilt : ∑ h : Fin H, gH h =
              ∑ h ∈ Finset.univ.filter (fun h : Fin H => h.1 < (w r).hdim), gH h := by
            rw [← sum_filter_add_sum_filter_not Finset.univ (fun h : Fin H => h.1 < (w r).hdim)]
            have h0 : ∑ h ∈ Finset.univ.filter (fun h : Fin H => ¬ h.1 < (w r).hdim), gH h = 0 :=
              sum_eq_zero fun h hh => by simp [gH, (mem_filter.mp hh).2]
            rw [h0, add_zero]
          trans ∑ h : Fin H, gH h
          · refine sum_congr rfl fun h _ => ?_
            have hfst : (tagEquiv (tagEquiv.symm (r, tag₀, h))).1 = r :=
              congrArg Prod.fst (tagEquiv.apply_symm_apply _)
            generalize (tagEquiv (tagEquiv.symm (r, tag₀, h))).1 = r' at hfst ⊢
            subst hfst; rfl
          rw [hfilt]
          refine Finset.sum_bij (fun h hh => (⟨h.1, (mem_filter.mp hh).2⟩ : Fin (w r).hdim))
            (fun _ _ => mem_univ _)
            (fun h₁ _ h₂ _ h => Fin.ext (congrArg (fun u : Fin (w r).hdim => u.val) h))
            (fun h _ => ⟨⟨h.1, h.2.trans_le hH_ge⟩, mem_filter.mpr ⟨mem_univ _, h.2⟩, rfl⟩)
            (fun h hh => by
              have hlt : h.1 < (w r).hdim := (mem_filter.mp hh).2
              simp only [gH, hlt, ↓reduceDIte, mul_pow, hsign_sq, one_mul])
        · intro t _ ht
          have hne : t.1 ≠ (f r x).toNat := fun h => ht (Fin.ext h)
          refine sum_eq_zero fun h _ => by simp [Equiv.apply_symm_apply, hne]
        · intro hnot; exact (hnot (mem_univ tag₀)).elim
      rw [sum_congr rfl fun p _ => hsq p, sum_comm]
      refine sum_le_sum fun r _ => ?_
      cases hfr : f r x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (w r).v_norm_sq_le x hxD hfr
      · simp only [↓reduceIte]
        exact (w r).u_norm_sq_le x hxD hfr
    v_norm_sq_le := by
      intro y hyD _
      have hsq : ∀ p : Fin N,
          ∑ idx : Fin (B * (2 * H)),
            (if (tagEquiv idx).2.1.1 = (!(f (tagEquiv idx).1 y)).toNat then
              if hh : (tagEquiv idx).2.2.1 < (w (tagEquiv idx).1).hdim then
                (∏ s ∈ Finset.univ.filter (fun s : Fin B => s < (tagEquiv idx).1),
                  signVal (f s y)) *
                (if f (tagEquiv idx).1 y then (w (tagEquiv idx).1).u y p ⟨_, hh⟩
                  else (w (tagEquiv idx).1).v y p ⟨_, hh⟩)
              else 0 else 0) ^ 2 =
          ∑ r : Fin B, ∑ h : Fin (w r).hdim,
            (if f r y then (w r).u y p h else (w r).v y p h) ^ 2 := by
        intro p
        rw [← Equiv.sum_comp tagEquiv.symm, Fintype.sum_prod_type]
        refine sum_congr rfl fun r _ => ?_
        have hH_ge : (w r).hdim ≤ H := Finset.le_sup (f := fun r' => (w r').hdim) (mem_univ r)
        let tag₀ : Fin 2 := ⟨(!(f r y)).toNat, by cases f r y <;> decide⟩
        rw [Fintype.sum_prod_type, Finset.sum_eq_single tag₀]
        · simp only [Equiv.apply_symm_apply, tag₀, ↓reduceIte]
          have hsign_sq : (∏ s ∈ Finset.univ.filter (fun s : Fin B => s < r),
              signVal (f s y)) ^ 2 = 1 := by
            rw [← prod_pow]
            exact Finset.prod_eq_one fun s _ => by rw [sq, signVal_mul_self]
          let gH : Fin H → ℝ := fun h =>
            (if hh : h.1 < (w r).hdim then
              (∏ s ∈ Finset.univ.filter (fun s : Fin B => s < r), signVal (f s y)) *
                (if f r y then (w r).u y p ⟨h.1, hh⟩ else (w r).v y p ⟨h.1, hh⟩)
            else 0) ^ 2
          have hfilt : ∑ h : Fin H, gH h =
              ∑ h ∈ Finset.univ.filter (fun h : Fin H => h.1 < (w r).hdim), gH h := by
            rw [← sum_filter_add_sum_filter_not Finset.univ (fun h : Fin H => h.1 < (w r).hdim)]
            have h0 : ∑ h ∈ Finset.univ.filter (fun h : Fin H => ¬ h.1 < (w r).hdim), gH h = 0 :=
              sum_eq_zero fun h hh => by simp [gH, (mem_filter.mp hh).2]
            rw [h0, add_zero]
          trans ∑ h : Fin H, gH h
          · refine sum_congr rfl fun h _ => ?_
            have hfst : (tagEquiv (tagEquiv.symm (r, tag₀, h))).1 = r :=
              congrArg Prod.fst (tagEquiv.apply_symm_apply _)
            generalize (tagEquiv (tagEquiv.symm (r, tag₀, h))).1 = r' at hfst ⊢
            subst hfst; rfl
          rw [hfilt]
          refine Finset.sum_bij (fun h hh => (⟨h.1, (mem_filter.mp hh).2⟩ : Fin (w r).hdim))
            (fun _ _ => mem_univ _)
            (fun h₁ _ h₂ _ h => Fin.ext (congrArg (fun u : Fin (w r).hdim => u.val) h))
            (fun h _ => ⟨⟨h.1, h.2.trans_le hH_ge⟩, mem_filter.mpr ⟨mem_univ _, h.2⟩, rfl⟩)
            (fun h hh => by
              have hlt : h.1 < (w r).hdim := (mem_filter.mp hh).2
              simp only [gH, hlt, ↓reduceDIte, mul_pow, hsign_sq, one_mul])
        · intro t _ ht
          have hne : t.1 ≠ (!(f r y)).toNat := fun h => ht (Fin.ext h)
          refine sum_eq_zero fun h _ => by simp [Equiv.apply_symm_apply, hne]
        · intro hnot; exact (hnot (mem_univ tag₀)).elim
      rw [sum_congr rfl fun p _ => hsq p, sum_comm]
      refine sum_le_sum fun r _ => ?_
      cases hfr : f r y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (w r).v_norm_sq_le y hyD hfr
      · simp only [↓reduceIte]
        exact (w r).u_norm_sq_le y hyD hfr }

@[simp]
theorem DualAdversaryWitness.xorComposeSameOracle_cost {B N : ℕ}
    {D : Set (BitString N)} {f : Fin B → BitString N → Bool}
    (w : ∀ r : Fin B, DualAdversaryWitness D (f r)) :
    (DualAdversaryWitness.xorComposeSameOracle w).cost = ∑ r : Fin B, (w r).cost := by
  rfl

/-- **Blockwise XOR composition of dual adversary witnesses**:
if block `r : Fin B` has a dual adversary witness `w r` on `(D r, f r)` of cost `W r`, then the
blockwise XOR `fun x => parity B (fun r => f r (unflattenBlock x r))` on the product promise domain
has a dual adversary witness of total cost `∑ r, W r`. -/
noncomputable def DualAdversaryWitness.xorCompose {B m : ℕ}
    {D : Fin B → Set (BitString m)} {f : Fin B → BitString m → Bool}
    (w : ∀ r : Fin B, DualAdversaryWitness (D r) (f r)) :
    DualAdversaryWitness
      {x : BitString (B * m) | ∀ r : Fin B, unflattenBlock x r ∈ D r}
      (fun x => parity B (fun r => f r (unflattenBlock x r))) :=
  let Dprod : Set (BitString (B * m)) := {x | ∀ r : Fin B, unflattenBlock x r ∈ D r}
  let emb : Fin B → (Fin m ↪ Fin (B * m)) := fun r =>
    ⟨fun j => finProdFinEquiv (r, j), fun _ _ h =>
      congrArg Prod.snd (finProdFinEquiv.injective h)⟩
  have hcomp_eq : ∀ (r : Fin B) (x : BitString (B * m)), x ∘ emb r = unflattenBlock x r :=
    fun r x => funext fun j => (unflattenBlock_apply x r j).symm
  have hfun_eq : ∀ r : Fin B, (fun x : BitString (B * m) => f r (x ∘ emb r)) =
      (fun x => f r (unflattenBlock x r)) :=
    fun r => funext fun x => congrArg (f r) (hcomp_eq r x)
  DualAdversaryWitness.xorComposeSameOracle (D := Dprod)
    (f := fun r x => f r (unflattenBlock x r))
    (fun r => (hfun_eq r) ▸ (w r).pullback (emb r) Dprod (fun x hx => by
      rw [hcomp_eq r x]; exact hx r))

end CslibFrontier.Quantum
