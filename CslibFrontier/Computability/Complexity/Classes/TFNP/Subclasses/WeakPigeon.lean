/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Completeness
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Weak Pigeonhole Principle (`PWPP`), Merkle–Damgård Domain Expansion, and `GeneralPigeon`

Defines the `TFNP` subclass `PWPP` (Polynomial Weak Pigeonhole Principle), its canonical complete
circuit problem `WeakPigeon`, polynomial-domain weak pigeonhole problems `WeakPigeonPoly p` with
Merkle–Damgård domain expansion, and parameterized general pigeonhole problems `GeneralPigeon k`
interpolating between `PPP` (`Pigeon`) and `PWPP` (`WeakPigeon`).

## Main results

* `Cslib.Complexity.PWPP`, `Cslib.Complexity.PWPP_subset_PPP`, `Cslib.Complexity.PWPP_subset_TFNP`:
  definition of `PWPP` and class inclusions `PWPP ⊆ PPP ⊆ TFNP`.
* `Cslib.Complexity.WeakPigeon_searchComplete`: `WeakPigeon` is `SearchComplete` for `PWPP`.
* `Cslib.Complexity.WeakPigeonPoly_searchComplete`: for any polynomial `p` with `n < p(n)` for all
  `n ≥ 1`, `WeakPigeonPoly p` is `SearchComplete` for `PWPP` via Merkle–Damgård hashing.
* `Cslib.Complexity.GeneralPigeon`, `Cslib.Complexity.GeneralPigeon_mem_PPP`,
  `Cslib.Complexity.GeneralPigeon_mono`, `Cslib.Complexity.GeneralPigeon_one_equiv_Pigeon`,
  `Cslib.Complexity.WeakPigeon_equiv_GeneralPigeon_half`: parameterized pigeonhole problems in `PPP`
  and their equivalences with `Pigeon` and `WeakPigeon`.
-/

public section

namespace Cslib.Complexity

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

variable {α β : Type}

/-! ### Rectangular circuit evaluation -/

/-- Evaluate a circuit code and pad or truncate the output to length `m`. -/
@[expose] def evalCircuitRect (m : ℕ) (code : CircuitCode) (u : List Bool) : List Bool :=
  padBits m (evalCircuitOutputs code u)

@[simp]
theorem length_evalCircuitRect (m : ℕ) (code : CircuitCode) (u : List Bool) :
    (evalCircuitRect m code u).length = m :=
  length_padBits m _

/-- When `c` has `n` inputs and `m` outputs, `evalCircuitRect` matches circuit evaluation. -/
theorem evalCircuitRect_code {n m : ℕ} (c : Circuit signature n m) (x : Fin n → Bool) :
    evalCircuitRect m c.code (List.ofFn x) = List.ofFn (c.eval interpretation x) := by
  rw [evalCircuitRect, evalCircuitOutputs_code, padBits_of_length_eq List.length_ofFn]

@[fun_prop]
theorem computableInPolyTime_evalCircuitRect {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {code : α → CircuitCode} {u : α → List Bool}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hcode : ComputableInPolyTime code encIn encCode)
    (hu : ComputableInPolyTime u encIn encBits) :
    ComputableInPolyTime (fun a => evalCircuitRect (m a) (code a) (u a)) encIn encBits := by
  unfold evalCircuitRect
  fun_prop

/-! ### Finite weak pigeonhole principle and `PWPP` -/

private abbrev CubeVertex (n : ℕ) : Type := {u : List Bool // u.length = n}

private def cubeVertexEquiv (n : ℕ) : CubeVertex n ≃ (Fin n → Bool) where
  toFun u i := u.1[i.val]'(i.isLt.trans_eq u.2.symm)
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv u := Subtype.ext (List.ext_getElem (by simp [u.2]) fun i _ _ => by simp)
  right_inv f := funext fun i => by simp

private instance instFintypeCubeVertex (n : ℕ) : Fintype (CubeVertex n) :=
  Fintype.ofEquiv (Fin n → Bool) (cubeVertexEquiv n).symm

private lemma card_cubeVertex (n : ℕ) : Fintype.card (CubeVertex n) = 2 ^ n := by
  rw [Fintype.card_eq.mpr ⟨cubeVertexEquiv n⟩, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

/-- `F` shrinks `n a`-bit strings to `(n a - 1)`-bit strings whenever `1 ≤ n a`. -/
@[expose] def ShrinksByOne (n : α → ℕ) (F : α × List Bool → List Bool) : Prop :=
  ∀ a u, 1 ≤ n a → u.length = n a → (F (a, u)).length = n a - 1

/-- The search relation of a weak pigeonhole family (`PWPP`): when `1 ≤ n a`, a candidate `w` of
length `2 * n a` encodes two distinct `n a`-bit strings `u = w.take (n a)` and `v = w.drop (n a)`
with `F (a, u) = F (a, v)`; on degenerate `n a = 0` instances, `[]` is the canonical witness. -/
@[expose] def weakPigeonRel (n : α → ℕ) (F : α × List Bool → List Bool)
    (a : α) (w : List Bool) : Prop :=
  if 1 ≤ n a then
    w.length = 2 * n a ∧ w.take (n a) ≠ w.drop (n a) ∧
      F (a, w.take (n a)) = F (a, w.drop (n a))
  else w = []

/-- **Finite weak pigeonhole principle**: any length-shrinking map `F (a, ·)` from
`{0, 1} ^ (n a)` to `{0, 1} ^ (n a - 1)` (`1 ≤ n a`) collides on two distinct inputs. -/
theorem exists_weakPigeon {n : α → ℕ} {F : α × List Bool → List Bool} {a : α}
    (hF : ∀ u, 1 ≤ n a → u.length = n a → (F (a, u)).length = n a - 1) :
    ∃ w, weakPigeonRel n F a w := by
  by_cases hpos : 1 ≤ n a
  · let f : CubeVertex (n a) → CubeVertex (n a - 1) := fun u => ⟨F (a, u.1), hF u.1 hpos u.2⟩
    have hlt : Fintype.card (CubeVertex (n a - 1)) < Fintype.card (CubeVertex (n a)) := by
      rw [card_cubeVertex, card_cubeVertex]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    obtain ⟨u, v, hne, huv⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
    refine ⟨u.1 ++ v.1, ?_⟩
    simp only [weakPigeonRel, hpos, ↓reduceIte]
    refine ⟨by simp [u.2, v.2, Nat.two_mul], ?_⟩
    rw [List.take_left' u.2, List.drop_left' u.2]
    exact ⟨fun h => hne (Subtype.ext h), congrArg Subtype.val huv⟩
  · exact ⟨[], by simp [weakPigeonRel, hpos]⟩

/-- `weakPigeonRel` is total whenever `F` shrinks bit-width by `1`. -/
theorem isTotalSearch_weakPigeonRel {n : α → ℕ} {F : α × List Bool → List Bool}
    (hF : ShrinksByOne n F) : IsTotalSearch (weakPigeonRel n F) :=
  fun a => exists_weakPigeon (hF a)

/-- Any uniform polynomial-time length-shrinking family defines an `FNP` relation. -/
theorem weakPigeonRel_mem_FNP {enc : α ↪ List Bool} {n : α → ℕ} {F : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hF : ComputableInPolyTime F (encPair enc encBits) encBits) :
    weakPigeonRel n F ∈ FNP enc := by
  obtain ⟨p, hp⟩ := (polyBounded hn).exists_polynomial
  refine mem_FNP.mpr ⟨⟨2 * p, fun a w h => ?_⟩,
    fun x => if 1 ≤ n x.1 then
      decide (x.2.length = 2 * n x.1) &&
        (decide (x.2.take (n x.1) ≠ x.2.drop (n x.1)) &&
        decide (F (x.1, x.2.take (n x.1)) = F (x.1, x.2.drop (n x.1))))
    else x.2.isEmpty, ?_, fun a w => ?_⟩
  · simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
    by_cases hpos : 1 ≤ n a
    · simp only [weakPigeonRel, hpos, ↓reduceIte] at h
      have := hp a
      omega
    · simp only [weakPigeonRel, hpos, ↓reduceIte] at h
      subst h
      simp
  · have hpospt : ComputableInPolyTime (fun x : α × List Bool => decide (1 ≤ n x.1))
        (encPair enc encBits) encBool :=
      unary_le.comp ((const 1).prod (hn.comp (fst enc encBits)))
    have h2 : ComputableInPolyTime (fun x : α × List Bool => 2 * n x.1)
        (encPair enc encBits) encUnary :=
      unary_mul.comp ((const 2).prod (hn.comp (fst enc encBits)))
    have htake : ComputableInPolyTime (fun x : α × List Bool => x.2.take (n x.1))
        (encPair enc encBits) encBits :=
      bitsTakeWithInput (snd enc encBits) (hn.comp (fst enc encBits))
    have hdrop : ComputableInPolyTime (fun x : α × List Bool => x.2.drop (n x.1))
        (encPair enc encBits) encBits :=
      bitsDropWithInput (snd enc encBits) (hn.comp (fst enc encBits))
    refine ite_decide hpospt ?_ (bitsIsEmpty.comp (snd enc encBits))
    fun_prop
  · by_cases hpos : 1 ≤ n a
    · simp [weakPigeonRel, hpos]
    · simp [weakPigeonRel, hpos, List.isEmpty_iff]

/-- Any uniform polynomial-time weak pigeonhole family is in `TFNP`. -/
theorem weakPigeonRel_mem_TFNP {enc : α ↪ List Bool} {n : α → ℕ} {F : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hF : ComputableInPolyTime F (encPair enc encBits) encBits)
    (hlen : ShrinksByOne n F) : weakPigeonRel n F ∈ TFNP enc :=
  ⟨weakPigeonRel_mem_FNP hn hF, isTotalSearch_weakPigeonRel hlen⟩

/-- **Polynomial Weak Pigeonhole Principle (`PWPP`)**: `FNP` search problems
search-reducible to finding a collision of a uniform polynomial-time length-shrinking family
`weakPigeonRel n F`. -/
@[expose] def PWPP (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  {R | R ∈ FNP enc ∧ ∃ (n : α → ℕ) (F : α × List Bool → List Bool),
    ComputableInPolyTime n enc encUnary ∧
    ComputableInPolyTime F (encPair enc encBits) encBits ∧
    ShrinksByOne n F ∧
    SearchReducible enc enc R (weakPigeonRel n F)}

theorem mem_PWPP {enc : α ↪ List Bool} {R : α → List Bool → Prop} :
    R ∈ PWPP enc ↔ R ∈ FNP enc ∧ ∃ (n : α → ℕ) (F : α × List Bool → List Bool),
      ComputableInPolyTime n enc encUnary ∧
      ComputableInPolyTime F (encPair enc encBits) encBits ∧
      ShrinksByOne n F ∧
      SearchReducible enc enc R (weakPigeonRel n F) :=
  Iff.rfl

/-- Every uniform polynomial-time weak pigeonhole family belongs to `PWPP`. -/
theorem weakPigeonRel_mem_PWPP {enc : α ↪ List Bool} {n : α → ℕ} {F : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hF : ComputableInPolyTime F (encPair enc encBits) encBits)
    (hlen : ShrinksByOne n F) : weakPigeonRel n F ∈ PWPP enc :=
  mem_PWPP.mpr ⟨weakPigeonRel_mem_FNP hn hF, n, F, hn, hF, hlen, .refl _ _⟩

/-- `PWPP` is closed under polynomial-time search reductions across arbitrary encodings. -/
theorem SearchReducible.mem_PWPP {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {R : α → List Bool → Prop} {T : β → List Bool → Prop}
    (h : SearchReducible enc encB R T) (hR : R ∈ FNP enc) (hT : T ∈ PWPP encB) :
    R ∈ PWPP enc := by
  obtain ⟨-, n, F, hn, hF, hlen, hT⟩ := Cslib.Complexity.mem_PWPP.mp hT
  obtain ⟨f, hf, h⟩ := (h.trans hT).exists_reindex
  exact Cslib.Complexity.mem_PWPP.mpr
    ⟨hR, n ∘ f, fun p => F (f p.1, p.2), hn.comp hf, by fun_prop, fun a => hlen (f a), h⟩

/-- **`PWPP ⊆ TFNP`**: every problem in `PWPP` is total and in `FNP`. -/
theorem PWPP_subset_TFNP {enc : α ↪ List Bool} : PWPP enc ⊆ TFNP enc := by
  rintro R ⟨hR, n, F, -, -, hlen, hred⟩
  exact ⟨hR, hred.isTotalSearch (isTotalSearch_weakPigeonRel hlen)⟩

/-- **`PWPP ⊆ PPP`**: padding the output of a shrinking map with a leading `true` avoids `0 ^ n`,
turning every `weakPigeonRel` instance into a `pigeonRel` instance. -/
theorem PWPP_subset_PPP {enc : α ↪ List Bool} : PWPP enc ⊆ PPP enc := by
  intro R hR'
  obtain ⟨hR, n, F, hn, hF, hlen, hred⟩ := mem_PWPP.mp hR'
  let F' : α × List Bool → List Bool := fun p => if 1 ≤ n p.1 then true :: F p else []
  have hF' : ComputableInPolyTime F' (encPair enc encBits) encBits := by
    unfold F'
    have hpos : ComputableInPolyTime (fun p : α × List Bool => decide (1 ≤ n p.1))
        (encPair enc encBits) encBool :=
      unary_le.comp ((const 1).prod (hn.comp (fst enc encBits)))
    exact ite_decide hpos (bitsCons (const true) hF) (const [])
  have hlen' : PreservesWidth n F' := by
    intro a u hu
    by_cases hpos : 1 ≤ n a
    · simp only [F', hpos, ↓reduceIte, List.length_cons, hlen a u hpos hu]
      omega
    · simp only [F', hpos, ↓reduceIte, List.length_nil]
      omega
  refine mem_PPP.mpr ⟨hR, n, F', hn, hF', hlen', hred.trans ?_⟩
  refine .of_isTotalSearch (isTotalSearch_pigeonRel hlen') ComputableInPolyTime.id'
    (g := fun p => if 1 ≤ n p.1 then p.2 else [])
    (ite_decide (unary_le.comp ((const 1).prod (hn.comp (fst enc encBits))))
      (snd enc encBits) (const []))
    fun a w hw => ?_
  by_cases hpos : 1 ≤ n a
  · simp only [hpos, ↓reduceIte, weakPigeonRel]
    obtain ⟨hwlen, hsol⟩ := hw
    rcases hsol with hz | ⟨hne, hcoll⟩
    · have hhead : (F' (a, w.take (n a))).headD false = false := by
        rw [hz, zeroVertex]
        cases hn : n a with
        | zero => omega
        | succ m => rfl
      simp only [F', hpos, ↓reduceIte, List.headD_cons] at hhead
      exact absurd hhead (by decide)
    · simp only [F', hpos, ↓reduceIte, List.cons.injEq, true_and] at hcoll
      exact ⟨hwlen, hne, hcoll⟩
  · simp [weakPigeonRel, hpos]

/-! ### Canonical circuit problems `WeakPigeon` and `Pigeon` -/

/-- Encoding of `WeakPigeon` instances `(n, cF)`: unary `n` and circuit code `cF`. -/
abbrev encWeakPigeon : (ℕ × CircuitCode) ↪ List Bool := encPair encUnary encCode

/-- **Circuit `WeakPigeon` (`PWPP`)**: given `(n, cF)`, find a `2n`-bit
string encoding `x₁ ≠ x₂ ∈ {0, 1} ^ n` colliding under `evalCircuitRect (n - 1) cF`
(or `[]` when `n = 0`). -/
@[expose] def WeakPigeon : (ℕ × CircuitCode) → List Bool → Prop :=
  weakPigeonRel Prod.fst (fun p => evalCircuitRect (p.1.1 - 1) p.1.2 p.2)

theorem isTotalSearch_WeakPigeon : IsTotalSearch WeakPigeon :=
  isTotalSearch_weakPigeonRel fun _ _ _ _ => length_evalCircuitRect _ _ _

/-- `WeakPigeon` belongs to `PWPP`. -/
theorem WeakPigeon_mem_PWPP : WeakPigeon ∈ PWPP encWeakPigeon :=
  weakPigeonRel_mem_PWPP (by fun_prop) (by fun_prop) fun _ _ _ _ => length_evalCircuitRect _ _ _

/-- `WeakPigeon` belongs to `TFNP`. -/
theorem WeakPigeon_mem_TFNP : WeakPigeon ∈ TFNP encWeakPigeon :=
  PWPP_subset_TFNP WeakPigeon_mem_PWPP

/-- `WeakPigeon` belongs to `PPP`. -/
theorem WeakPigeon_mem_PPP : WeakPigeon ∈ PPP encWeakPigeon :=
  PWPP_subset_PPP WeakPigeon_mem_PWPP

/-- A uniform polynomial-time weak pigeonhole family reduces to `WeakPigeon`. -/
theorem weakPigeonRel_searchReducible_WeakPigeon {enc : α ↪ List Bool}
    {n : α → ℕ} {F : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hF : ComputableInPolyTime F (encPair enc encBits) encBits)
    (hlen : ShrinksByOne n F) :
    SearchReducible enc encWeakPigeon (weakPigeonRel n F) WeakPigeon := by
  let G : α × List Bool → List Bool := fun p => if 1 ≤ n p.1 then F p else []
  have hG : ComputableInPolyTime G (encPair enc encBits) encBits := by
    unfold G
    exact ite_decide (unary_le.comp ((const 1).prod (hn.comp (fst enc encBits)))) hF (const [])
  have hG_len : ∀ a u, u.length = n a → (G (a, u)).length = n a - 1 := by
    intro a u hu
    by_cases hpos : 1 ≤ n a
    · simp only [G, hpos, ↓reduceIte]
      exact hlen a u hpos hu
    · simp only [G, hpos, ↓reduceIte, List.length_nil]
      omega
  obtain ⟨code, hcode, hsem⟩ := exists_uniformCircuitCodes hn
    (unary_sub.comp (hn.prod (const 1))) hG hG_len
  refine .of_isTotalSearch isTotalSearch_WeakPigeon (hn.prod hcode)
    (g := fun p => if 1 ≤ n p.1 then p.2 else [])
    (ite_decide (unary_le.comp ((const 1).prod (hn.comp (fst enc encBits))))
      (snd enc encBits) (const []))
    fun a w hw => ?_
  by_cases hpos : 1 ≤ n a
  · simp only [hpos, ↓reduceIte, WeakPigeon, weakPigeonRel] at hw ⊢
    obtain ⟨hwlen, hne, hcoll⟩ := hw
    have hu : (w.take (n a)).length = n a := by simp only [List.length_take]; omega
    have hv : (w.drop (n a)).length = n a := by simp only [List.length_drop]; omega
    have hsem_eq (u : List Bool) (hulen : u.length = n a) :
        evalCircuitRect (n a - 1) (code a) u = F (a, u) := by
      rw [evalCircuitRect, hsem a u hulen]
      simp only [G, hpos, ↓reduceIte, padBits_of_length_eq (hlen a u hpos hulen)]
    exact ⟨hwlen, hne, by simpa only [hsem_eq _ hu, hsem_eq _ hv] using hcoll⟩
  · simp [weakPigeonRel, hpos]

/-- Circuit `WeakPigeon` is `SearchComplete` for `PWPP` under polynomial-time search
reductions. -/
theorem WeakPigeon_searchComplete : SearchComplete @PWPP encWeakPigeon WeakPigeon := by
  refine ⟨WeakPigeon_mem_PWPP, fun _ enc R hR => ?_⟩
  obtain ⟨-, n, F, hn, hF, hlen, hred⟩ := mem_PWPP.mp hR
  exact hred.trans (weakPigeonRel_searchReducible_WeakPigeon hn hF hlen)

/-- `PWPP` is equivalently the set of `FNP` problems search-reducible to `WeakPigeon`. -/
theorem mem_PWPP_iff_searchReducible {enc : α ↪ List Bool} {R : α → List Bool → Prop} :
    R ∈ PWPP enc ↔ R ∈ FNP enc ∧ SearchReducible enc encWeakPigeon R WeakPigeon :=
  ⟨fun h => ⟨h.1, WeakPigeon_searchComplete.2 enc R h⟩,
    fun ⟨hR, hred⟩ => SearchReducible.mem_PWPP hred hR WeakPigeon_mem_PWPP⟩

/-- `PPP` is equivalently the set of `FNP` problems search-reducible to `Pigeon`. -/
theorem mem_PPP_iff_searchReducible {enc : α ↪ List Bool} {R : α → List Bool → Prop} :
    R ∈ PPP enc ↔ R ∈ FNP enc ∧ SearchReducible enc encPigeon R Pigeon :=
  ⟨fun h => ⟨h.1, Cslib.Complexity.Pigeon_searchComplete.2 enc R h⟩,
    fun ⟨hR, hred⟩ => hred.mem_PPP hR Cslib.Complexity.Pigeon_mem_PPP⟩

/-! ### Generalized shrinking helper for `PWPP` membership -/

/-- Any uniform polynomial-time family mapping `m a` bits to `r a < m a` bits (`1 ≤ m a`)
has a collision search relation belonging to `PWPP`. -/
theorem weakPigeonRect_mem_PWPP {enc : α ↪ List Bool} {m r : α → ℕ}
    {F : α × List Bool → List Bool}
    (hm : ComputableInPolyTime m enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary)
    (hF : ComputableInPolyTime F (encPair enc encBits) encBits)
    (hr_lt : ∀ a, 1 ≤ m a → r a < m a)
    (hlen : ∀ a u, 1 ≤ m a → u.length = m a → (F (a, u)).length = r a) :
    weakPigeonRel m (fun p => F p ++ zeroVertex (m p.1 - 1 - r p.1)) ∈ PWPP enc := by
  have hF' : ComputableInPolyTime
      (fun p : α × List Bool => F p ++ zeroVertex (m p.1 - 1 - r p.1))
      (encPair enc encBits) encBits := by
    unfold zeroVertex
    fun_prop
  refine weakPigeonRel_mem_PWPP hm hF' fun a u hma hu => ?_
  have hrle : r a ≤ m a - 1 := by have := hr_lt a hma; omega
  simp only [List.length_append, length_zeroVertex, hlen a u hma hu]
  omega

/-- Any `FNP` problem search-reducible to a collision search on a shrinking polynomial-time
map (`m a` bits to `r a < m a` bits) belongs to `PWPP`. -/
theorem mem_PWPP_of_shrinking {enc : α ↪ List Bool} {R : α → List Bool → Prop}
    {m r : α → ℕ} {F : α × List Bool → List Bool}
    (hR : R ∈ FNP enc)
    (hm : ComputableInPolyTime m enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary)
    (hF : ComputableInPolyTime F (encPair enc encBits) encBits)
    (hr_lt : ∀ a, 1 ≤ m a → r a < m a)
    (hlen : ∀ a u, 1 ≤ m a → u.length = m a → (F (a, u)).length = r a)
    (g : α × List Bool → List Bool)
    (hg : ComputableInPolyTime g (encPair enc encBits) encBits)
    (hcorr : ∀ a u v, 1 ≤ m a → u.length = m a → v.length = m a → u ≠ v →
      F (a, u) = F (a, v) → R a (g (a, u ++ v)))
    (hdeg : ∀ a, m a = 0 → R a (g (a, []))) :
    R ∈ PWPP enc := by
  let F' : α × List Bool → List Bool := fun p => F p ++ zeroVertex (m p.1 - 1 - r p.1)
  have htot : IsTotalSearch (weakPigeonRel m F') := by
    refine isTotalSearch_weakPigeonRel fun a u hma hu => ?_
    have hrle : r a ≤ m a - 1 := by have := hr_lt a hma; omega
    simp only [F', List.length_append, length_zeroVertex, hlen a u hma hu]
    omega
  have hmem := weakPigeonRect_mem_PWPP hm hr hF hr_lt hlen
  refine SearchReducible.mem_PWPP ?_ hR hmem
  refine .of_isTotalSearch htot ComputableInPolyTime.id' hg fun a w hw => ?_
  by_cases hma : 1 ≤ m a
  · simp only [weakPigeonRel, hma, ↓reduceIte] at hw
    obtain ⟨hwlen, hne, hcoll⟩ := hw
    have hu : (w.take (m a)).length = m a := by simp only [List.length_take]; omega
    have hv : (w.drop (m a)).length = m a := by simp only [List.length_drop]; omega
    have hFcoll : F (a, w.take (m a)) = F (a, w.drop (m a)) := by
      have htake := congrArg (List.take (r a)) hcoll
      simpa [F', List.take_left' (hlen a _ hma hu), List.take_left' (hlen a _ hma hv)] using htake
    simpa only [List.take_append_drop] using hcorr a _ _ hma hu hv hne hFcoll
  · have hm0 : m a = 0 := by omega
    simp only [weakPigeonRel, hma, ↓reduceIte] at hw
    subst hw
    exact hdeg a hm0

/-! ### Merkle–Damgård domain expansion -/

/-- **Polynomial-domain `WeakPigeonPoly p`**: given `p : Polynomial ℕ` with `∀ n ≥ 1, n < p(n)`,
an instance `(n, cF)` represents a circuit `C : {0, 1} ^ (p n) → {0, 1} ^ n` (`n ≥ 1`), and a
solution is a colliding pair `x₁ ≠ x₂ ∈ {0, 1} ^ (p n)`. -/
@[expose] def WeakPigeonPoly (p : Polynomial ℕ) : (ℕ × CircuitCode) → List Bool → Prop :=
  fun a w =>
    if 1 ≤ a.1 then
      w.length = 2 * p.eval a.1 ∧ w.take (p.eval a.1) ≠ w.drop (p.eval a.1) ∧
        evalCircuitRect a.1 a.2 (w.take (p.eval a.1)) =
          evalCircuitRect a.1 a.2 (w.drop (p.eval a.1))
    else w = []

theorem WeakPigeonPoly_mem_FNP (p : Polynomial ℕ) :
    WeakPigeonPoly p ∈ FNP encWeakPigeon := by
  have hev : ComputableInPolyTime (fun a : ℕ × CircuitCode => p.eval a.1) encWeakPigeon encUnary :=
    (unary_eval p).comp (fst encUnary encCode)
  obtain ⟨q, hq⟩ := (polyBounded hev).exists_polynomial
  refine mem_FNP.mpr ⟨⟨2 * q, fun a w h => ?_⟩,
    fun x => if 1 ≤ x.1.1 then
      decide (x.2.length = 2 * p.eval x.1.1) &&
        (decide (x.2.take (p.eval x.1.1) ≠ x.2.drop (p.eval x.1.1)) &&
        decide (evalCircuitRect x.1.1 x.1.2 (x.2.take (p.eval x.1.1)) =
          evalCircuitRect x.1.1 x.1.2 (x.2.drop (p.eval x.1.1))))
    else x.2.isEmpty, ?_, fun a w => ?_⟩
  · simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
    by_cases hpos : 1 ≤ a.1
    · simp only [WeakPigeonPoly, hpos, ↓reduceIte] at h
      have := hq a
      omega
    · simp only [WeakPigeonPoly, hpos, ↓reduceIte] at h
      subst h
      simp
  · have hpospt : ComputableInPolyTime (fun x : (ℕ × CircuitCode) × List Bool => decide (1 ≤ x.1.1))
        (encPair encWeakPigeon encBits) encBool :=
      unary_le.comp ((const 1).prod ((fst encUnary encCode).comp (fst encWeakPigeon encBits)))
    refine ite_decide hpospt ?_ (bitsIsEmpty.comp (snd encWeakPigeon encBits))
    fun_prop
  · by_cases hpos : 1 ≤ a.1
    · simp [WeakPigeonPoly, hpos]
    · simp [WeakPigeonPoly, hpos, List.isEmpty_iff]

/-- Every `WeakPigeonPoly p` (with `∀ n ≥ 1, n < p.eval n`) belongs to `PWPP`. -/
theorem WeakPigeonPoly_mem_PWPP {p : Polynomial ℕ} (hp : ∀ n, 1 ≤ n → n < p.eval n) :
    WeakPigeonPoly p ∈ PWPP encWeakPigeon := by
  refine mem_PWPP_of_shrinking (WeakPigeonPoly_mem_FNP p)
    (ite_decide (unary_le.comp ((const 1).prod (fst encUnary encCode)))
      ((unary_eval p).comp (fst encUnary encCode)) (const 0))
    (fst encUnary encCode)
    (by fun_prop : ComputableInPolyTime
      (fun x : (ℕ × CircuitCode) × List Bool => evalCircuitRect x.1.1 x.1.2 x.2)
      (encPair encWeakPigeon encBits) encBits)
    (fun a ha => ?_)
    (fun a _ _ _ => length_evalCircuitRect _ _ _)
    (fun x => if 1 ≤ x.1.1 then x.2 else [])
    (ite_decide (unary_le.comp ((const 1).prod ((fst encUnary encCode).comp
      (fst encWeakPigeon encBits)))) (snd encWeakPigeon encBits) (const []))
    (fun a u v _ hu hv hne hcoll => ?_) (fun a ha => ?_)
  · dsimp only [Function.comp_def] at ha
    by_cases hpos : 1 ≤ a.1
    · simpa [hpos] using hp a.1 hpos
    · simp [hpos] at ha
  · dsimp only [Function.comp_def] at hu hv
    by_cases hpos : 1 ≤ a.1
    · simp only [hpos, ↓reduceIte] at hu hv
      simp only [WeakPigeonPoly, hpos, ↓reduceIte]
      rw [List.take_left' hu, List.drop_left' hu]
      exact ⟨by simp [hu, hv, Nat.two_mul], hne, hcoll⟩
    · simp [WeakPigeonPoly, hpos]
  · dsimp only [Function.comp_def] at ha
    by_cases hpos : 1 ≤ a.1
    · exfalso
      simp only [hpos, ↓reduceIte] at ha
      have := hp a.1 hpos
      omega
    · simp [WeakPigeonPoly, hpos]

/-- Iterated Merkle–Damgård compression of message `msg` starting from chaining value `h`. -/
@[expose] def mdFold (n : ℕ) (code : CircuitCode) (h : List Bool) (msg : List Bool) : List Bool :=
  msg.foldl (fun cur b => evalCircuitRect n code (cur ++ [b])) h

theorem length_mdFold (n : ℕ) (code : CircuitCode) (h msg : List Bool)
    (hh : h.length = n) : (mdFold n code h msg).length = n := by
  induction msg generalizing h with
  | nil => simpa [mdFold] using hh
  | cons b msg ih =>
    simpa [mdFold] using ih (evalCircuitRect n code (h ++ [b])) (length_evalCircuitRect _ _ _)

/-- Single lockstep Merkle–Damgård comparison step extracting a compression-function collision. -/
@[expose] def mdStep (n : ℕ) (code : CircuitCode) (msg₁ msg₂ : List Bool)
    (st : (List Bool × List Bool) × List Bool) (i : ℕ) : (List Bool × List Bool) × List Bool :=
  let h₁ := st.1.1
  let h₂ := st.1.2
  let b₁ := msg₁.getD i false
  let b₂ := msg₂.getD i false
  let u := h₁ ++ [b₁]
  let v := h₂ ++ [b₂]
  let nh₁ := evalCircuitRect n code u
  let nh₂ := evalCircuitRect n code v
  let found :=
    if decide (st.2.length ≠ 2 * (n + 1) ∧ nh₁ = nh₂ ∧ u ≠ v) then u ++ v else st.2
  ((nh₁, nh₂), found)

theorem mdStep_sound (n : ℕ) (code : CircuitCode) (msg₁ msg₂ : List Bool) :
    ∀ k h₁ h₂ found,
      h₁.length = n → h₂.length = n →
      k ≤ msg₁.length → msg₁.length = msg₂.length →
      (∀ u v, found.length = 2 * (n + 1) →
        u = found.take (n + 1) → v = found.drop (n + 1) →
        u ≠ v ∧ evalCircuitRect n code u = evalCircuitRect n code v) →
      (found.length = 2 * (n + 1) ∨ found = []) →
      let res := (List.range k).foldl (mdStep n code msg₁ msg₂) ((h₁, h₂), found)
      res.1.1 = mdFold n code h₁ (msg₁.take k) ∧
      res.1.2 = mdFold n code h₂ (msg₂.take k) ∧
      (res.2.length = 2 * (n + 1) ∨ res.2 = []) ∧
      (∀ u v, res.2.length = 2 * (n + 1) →
        u = res.2.take (n + 1) → v = res.2.drop (n + 1) →
        u ≠ v ∧ evalCircuitRect n code u = evalCircuitRect n code v) ∧
      (found.length ≠ 2 * (n + 1) →
        (h₁ ≠ h₂ ∨ msg₁.take k ≠ msg₂.take k) →
        mdFold n code h₁ (msg₁.take k) = mdFold n code h₂ (msg₂.take k) →
        res.2.length = 2 * (n + 1)) := by
  intro k
  induction k with
  | zero =>
    intro h₁ h₂ found hh₁ hh₂ _ _ hfound hlen
    refine ⟨rfl, rfl, hlen, hfound, fun _ hne hfold => ?_⟩
    simp only [List.take_zero, ne_eq, not_true_eq_false, or_false] at hne
    rw [List.take_zero, List.take_zero, mdFold, List.foldl_nil, mdFold, List.foldl_nil] at hfold
    exact absurd hfold hne
  | succ k ih =>
    intro h₁ h₂ found hh₁ hh₂ hk hlenmsg hfound hlen
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hprev := ih h₁ h₂ found hh₁ hh₂ (by omega) hlenmsg hfound hlen
    obtain ⟨hp1, hp2, hplen, hpfound, hpinv⟩ := hprev
    set st := (List.range k).foldl (mdStep n code msg₁ msg₂) ((h₁, h₂), found)
    have hst1len : st.1.1.length = n := by
      rw [hp1]
      exact length_mdFold n code h₁ (msg₁.take k) hh₁
    have hst2len : st.1.2.length = n := by
      rw [hp2]
      exact length_mdFold n code h₂ (msg₂.take k) hh₂
    have htk1 : msg₁.take (k + 1) = msg₁.take k ++ [msg₁.getD k false] := by
      rw [List.take_succ_eq_append_getElem (by omega), List.getD,
        List.getElem?_eq_getElem (by omega)]
      rfl
    have htk2 : msg₂.take (k + 1) = msg₂.take k ++ [msg₂.getD k false] := by
      rw [List.take_succ_eq_append_getElem (by omega), List.getD,
        List.getElem?_eq_getElem (by omega)]
      rfl
    have hfold1 : mdFold n code h₁ (msg₁.take (k + 1)) =
        evalCircuitRect n code (st.1.1 ++ [msg₁.getD k false]) := by
      rw [htk1, mdFold, List.foldl_append, List.foldl_cons, List.foldl_nil, ← mdFold, hp1]
    have hfold2 : mdFold n code h₂ (msg₂.take (k + 1)) =
        evalCircuitRect n code (st.1.2 ++ [msg₂.getD k false]) := by
      rw [htk2, mdFold, List.foldl_append, List.foldl_cons, List.foldl_nil, ← mdFold, hp2]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [mdStep, st] using hfold1.symm
    · simpa [mdStep, st] using hfold2.symm
    · simp only [mdStep]
      split_ifs
      · left; simp only [List.length_append, List.length_singleton, hst1len, hst2len]; omega
      · exact hplen
    · intro u v hlen' hu hv
      simp only [mdStep] at hlen' hu hv
      split_ifs at hlen' hu hv with hcond
      · simp only [decide_eq_true_eq] at hcond
        have hulen : (st.1.1 ++ [msg₁.getD k false]).length = n + 1 := by simp [hst1len]
        have hu' : u = st.1.1 ++ [msg₁.getD k false] := by
          rw [hu, List.take_left' hulen]
        have hv' : v = st.1.2 ++ [msg₂.getD k false] := by
          rw [hv, List.drop_left' hulen]
        rw [hu', hv']
        exact ⟨hcond.2.2, hcond.2.1⟩
      · exact hpfound u v hlen' hu hv
    · intro hnf hdiff hfold_eq
      simp only [mdStep]
      by_cases hstf : st.2.length = 2 * (n + 1)
      · have hcond : ¬ (st.2.length ≠ 2 * (n + 1) ∧
            evalCircuitRect n code (st.1.1 ++ [msg₁.getD k false]) =
              evalCircuitRect n code (st.1.2 ++ [msg₂.getD k false]) ∧
            st.1.1 ++ [msg₁.getD k false] ≠ st.1.2 ++ [msg₂.getD k false]) :=
          fun h => h.1 hstf
        simp only [decide_eq_true_eq, hcond, ↓reduceIte]
        exact hstf
      · rw [hfold1, hfold2] at hfold_eq
        by_cases hstepdiff : st.1.1 ++ [msg₁.getD k false] = st.1.2 ++ [msg₂.getD k false]
        · have heqst : st.1.1 = st.1.2 ∧ msg₁.getD k false = msg₂.getD k false := by
            have := congrArg (List.take n) hstepdiff
            have h1 := congrArg (List.drop n) hstepdiff
            simp only [List.take_left' hst1len, List.take_left' hst2len, List.drop_left' hst1len,
              List.drop_left' hst2len, List.cons.injEq, and_true] at this h1
            exact ⟨this, h1⟩
          have hprevfold : mdFold n code h₁ (msg₁.take k) = mdFold n code h₂ (msg₂.take k) := by
            rw [← hp1, ← hp2, heqst.1]
          have hprevdiff : h₁ ≠ h₂ ∨ msg₁.take k ≠ msg₂.take k := by
            rcases hdiff with h12 | hm12
            · exact .inl h12
            · refine .inr fun htk => hm12 ?_
              rw [htk1, htk2, htk, heqst.2]
          exact absurd (hpinv hnf hprevdiff hprevfold) hstf
        · have hcond : decide (st.2.length ≠ 2 * (n + 1) ∧
              evalCircuitRect n code (st.1.1 ++ [msg₁.getD k false]) =
                evalCircuitRect n code (st.1.2 ++ [msg₂.getD k false]) ∧
              st.1.1 ++ [msg₁.getD k false] ≠ st.1.2 ++ [msg₂.getD k false]) = true :=
            decide_eq_true ⟨hstf, hfold_eq, hstepdiff⟩
          simp only [hcond, ↓reduceIte, List.length_append, List.length_singleton, hst1len, hst2len]
          omega

/-- **Merkle–Damgård domain expansion**: `WeakPigeon` reduces to
`WeakPigeonPoly p` for every polynomial `p` satisfying `∀ n ≥ 1, n < p.eval n`. -/
theorem WeakPigeon_reducible_WeakPigeonPoly {p : Polynomial ℕ} (hp : ∀ n, 1 ≤ n → n < p.eval n) :
    SearchReducible encWeakPigeon encWeakPigeon WeakPigeon (WeakPigeonPoly p) := by
  let mdEval : (ℕ × CircuitCode) × List Bool → List Bool := fun q =>
    if 2 ≤ q.1.1 then
      let n := q.1.1 - 1
      let k := p.eval n - n
      let h₀ := q.2.take n
      let msg := (q.2.drop n).take k
      mdFold n q.1.2 h₀ msg
    else []
  have hmdEval : ComputableInPolyTime mdEval (encPair encWeakPigeon encBits) encBits := by
    unfold mdEval mdFold
    have hge2 : ComputableInPolyTime (fun q : (ℕ × CircuitCode) × List Bool => decide (2 ≤ q.1.1))
        (encPair encWeakPigeon encBits) encBool :=
      unary_le.comp ((const 2).prod ((fst encUnary encCode).comp (fst encWeakPigeon encBits)))
    refine ite_decide hge2 ?_ (const [])
    let par (q : (ℕ × CircuitCode) × List Bool) : ℕ × CircuitCode := (q.1.1 - 1, q.1.2)
    have hpar : ComputableInPolyTime par (encPair encWeakPigeon encBits) encWeakPigeon := by
      unfold par
      exact (unary_sub.comp (((fst encUnary encCode).comp (fst encWeakPigeon encBits)).prod
        (const 1))).prod ((snd encUnary encCode).comp (fst encWeakPigeon encBits))
    have hlist : ComputableInPolyTime
        (fun q : (ℕ × CircuitCode) × List Bool =>
          ((q.2.drop (q.1.1 - 1)).take (p.eval (q.1.1 - 1) - (q.1.1 - 1))))
        (encPair encWeakPigeon encBits) (encList encBool) := by
      have hsub : ComputableInPolyTime
          (fun q : (ℕ × CircuitCode) × List Bool => q.1.1 - 1)
          (encPair encWeakPigeon encBits) encUnary :=
        unary_sub.comp (((fst encUnary encCode).comp (fst encWeakPigeon encBits)).prod (const 1))
      have hcnt : ComputableInPolyTime
          (fun q : (ℕ × CircuitCode) × List Bool => p.eval (q.1.1 - 1) - (q.1.1 - 1))
          (encPair encWeakPigeon encBits) encUnary :=
        unary_sub.comp (((unary_eval p).comp hsub).prod hsub)
      exact bitsToList.comp (bitsTakeWithInput (bitsDropWithInput (snd _ _) hsub) hcnt)
    have hinit : ComputableInPolyTime
        (fun q : (ℕ × CircuitCode) × List Bool => q.2.take (q.1.1 - 1))
        (encPair encWeakPigeon encBits) encBits :=
      bitsTakeWithInput (snd _ _)
        (unary_sub.comp (((fst encUnary encCode).comp (fst encWeakPigeon encBits)).prod (const 1)))
    have hstep : ComputableInPolyTime
        (fun st : ((ℕ × CircuitCode) × List Bool) × Bool =>
          evalCircuitRect st.1.1.1 st.1.1.2 (st.1.2 ++ [st.2]))
        (encPair (encPair encWeakPigeon encBits) encBool) encBits := by
      refine computableInPolyTime_evalCircuitRect
        ((fst encUnary encCode).comp ((fst encWeakPigeon encBits).comp (fst _ _)))
        ((snd encUnary encCode).comp ((fst encWeakPigeon encBits).comp (fst _ _))) ?_
      exact bitsAppend ((snd encWeakPigeon encBits).comp (fst _ _))
        (bitsCons (snd _ _) (const []))
    refine foldlWith (par := par) (list := fun q =>
        ((q.2.drop (q.1.1 - 1)).take (p.eval (q.1.1 - 1) - (q.1.1 - 1))))
      (init := fun q => q.2.take (q.1.1 - 1))
      (step := fun pr cur b => evalCircuitRect pr.1 pr.2 (cur ++ [b]))
      hpar hlist hinit hstep (B := fun q => (encPair encWeakPigeon encBits q).length)
      PolyBounded.self fun q i _ => ?_
    dsimp only [par]
    induction i generalizing q with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, encBits_apply]
      have h1 : (q.2.take (q.1.1 - 1)).length ≤ q.2.length := by simp [List.length_take]
      simp only [length_encPair, encBits_apply]
      omega
    | succ i _ =>
      cases hti : (((q.2.drop (q.1.1 - 1)).take (p.eval (q.1.1 - 1) - (q.1.1 - 1))).take (i + 1))
          using List.reverseRecOn with
      | nil =>
        simp only [List.foldl_nil, encBits_apply]
        have h1 : (q.2.take (q.1.1 - 1)).length ≤ q.2.length := by simp [List.length_take]
        simp only [length_encPair, encBits_apply]
        omega
      | append_singleton xs b _ =>
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, encBits_apply,
          length_evalCircuitRect, length_encPair, encWeakPigeon, encUnary_apply,
          List.length_replicate]
        omega
  have hmd_len : ∀ a u, u.length = p.eval (a.1 - 1) → (mdEval (a, u)).length = a.1 - 1 := by
    intro a u hu
    by_cases ha : 2 ≤ a.1
    · simp only [mdEval, ha, ↓reduceIte]
      refine length_mdFold _ _ _ _ ?_
      simp only [List.length_take, hu]
      have hgt := hp (a.1 - 1) (by omega)
      omega
    · simp only [mdEval, ha, ↓reduceIte, List.length_nil]
      omega
  obtain ⟨mdCode, hmdCode, hsem⟩ := exists_uniformCircuitCodes
    ((unary_eval p).comp (unary_sub.comp ((fst encUnary encCode).prod (const 1))))
    (unary_sub.comp ((fst encUnary encCode).prod (const 1))) hmdEval hmd_len
  let f : ℕ × CircuitCode → ℕ × CircuitCode := fun a =>
    if 2 ≤ a.1 then (a.1 - 1, mdCode a) else (a.1, a.2)
  have hf : ComputableInPolyTime f encWeakPigeon encWeakPigeon :=
    ite_decide (unary_le.comp ((const 2).prod (fst encUnary encCode)))
      ((unary_sub.comp ((fst encUnary encCode).prod (const 1))).prod hmdCode) id'
  let g : (ℕ × CircuitCode) × List Bool → List Bool := fun q =>
    if 2 ≤ q.1.1 then
      let n := q.1.1 - 1
      let P := p.eval n
      let k := P - n
      let z₁ := q.2.take P
      let z₂ := q.2.drop P
      let h₁ := z₁.take n
      let h₂ := z₂.take n
      let msg₁ := (z₁.drop n).take k
      let msg₂ := (z₂.drop n).take k
      let res := (List.range k).foldl (mdStep n q.1.2 msg₁ msg₂) ((h₁, h₂), [])
      res.2
    else if q.1.1 = 1 then [false, true]
    else []
  have hg : ComputableInPolyTime g (encPair encWeakPigeon encBits) encBits := by
    unfold g
    have hge2 : ComputableInPolyTime (fun q : (ℕ × CircuitCode) × List Bool => decide (2 ≤ q.1.1))
        (encPair encWeakPigeon encBits) encBool :=
      unary_le.comp ((const 2).prod ((fst encUnary encCode).comp (fst encWeakPigeon encBits)))
    have heq1 : ComputableInPolyTime (fun q : (ℕ × CircuitCode) × List Bool => decide (q.1.1 = 1))
        (encPair encWeakPigeon encBits) encBool :=
      unary_beq ((fst encUnary encCode).comp (fst encWeakPigeon encBits)) (const 1)
    refine ite_decide hge2 ?_ (ite_decide heq1 (const [false, true]) (const []))
    let nFn (q : (ℕ × CircuitCode) × List Bool) : ℕ := q.1.1 - 1
    let pFn (q : (ℕ × CircuitCode) × List Bool) : ℕ := p.eval (nFn q)
    let kFn (q : (ℕ × CircuitCode) × List Bool) : ℕ := pFn q - nFn q
    let m1Fn (q : (ℕ × CircuitCode) × List Bool) : List Bool :=
      ((q.2.take (pFn q)).drop (nFn q)).take (kFn q)
    let m2Fn (q : (ℕ × CircuitCode) × List Bool) : List Bool :=
      ((q.2.drop (pFn q)).drop (nFn q)).take (kFn q)
    let parFn (q : (ℕ × CircuitCode) × List Bool) :=
      ((q.1.1 - 1, q.1.2), (m1Fn q, m2Fn q))
    have hnFn : ComputableInPolyTime nFn (encPair encWeakPigeon encBits) encUnary :=
      unary_sub.comp (((fst encUnary encCode).comp (fst encWeakPigeon encBits)).prod (const 1))
    have hpFn : ComputableInPolyTime pFn (encPair encWeakPigeon encBits) encUnary :=
      (unary_eval p).comp hnFn
    have hkFn : ComputableInPolyTime kFn (encPair encWeakPigeon encBits) encUnary :=
      unary_sub.comp (hpFn.prod hnFn)
    have hm1Fn : ComputableInPolyTime m1Fn (encPair encWeakPigeon encBits) encBits :=
      bitsTakeWithInput (bitsDropWithInput (bitsTakeWithInput (snd _ _) hpFn) hnFn) hkFn
    have hm2Fn : ComputableInPolyTime m2Fn (encPair encWeakPigeon encBits) encBits :=
      bitsTakeWithInput (bitsDropWithInput (bitsDropWithInput (snd _ _) hpFn) hnFn) hkFn
    have hpar : ComputableInPolyTime parFn (encPair encWeakPigeon encBits)
        (encPair encWeakPigeon (encPair encBits encBits)) :=
      (hnFn.prod ((snd encUnary encCode).comp (fst encWeakPigeon encBits))).prod (hm1Fn.prod hm2Fn)
    have hrange : ComputableInPolyTime (fun q => List.range (kFn q))
        (encPair encWeakPigeon encBits) (encList encUnary) :=
      range.comp hkFn
    have hinit : ComputableInPolyTime
        (fun q : (ℕ × CircuitCode) × List Bool =>
          (((q.2.take (pFn q)).take (nFn q), (q.2.drop (pFn q)).take (nFn q)), ([] : List Bool)))
        (encPair encWeakPigeon encBits) (encPair (encPair encBits encBits) encBits) :=
      ((bitsTakeWithInput (bitsTakeWithInput (snd _ _) hpFn) hnFn).prod
        (bitsTakeWithInput (bitsDropWithInput (snd _ _) hpFn) hnFn)).prod (const [])
    let encStepIn := encPair (encPair (encPair encWeakPigeon (encPair encBits encBits))
      (encPair (encPair encBits encBits) encBits)) encUnary
    have hstep : ComputableInPolyTime
        (fun s : (((ℕ × CircuitCode) × (List Bool × List Bool)) ×
            ((List Bool × List Bool) × List Bool)) × ℕ =>
          mdStep s.1.1.1.1 s.1.1.1.2 s.1.1.2.1 s.1.1.2.2 s.1.2 s.2)
        encStepIn (encPair (encPair encBits encBits) encBits) := by
      unfold mdStep
      have hpar_s : ComputableInPolyTime
          (fun s : (((ℕ × CircuitCode) × (List Bool × List Bool)) ×
              ((List Bool × List Bool) × List Bool)) × ℕ => s.1.1)
          encStepIn (encPair encWeakPigeon (encPair encBits encBits)) :=
        (fst _ _).comp (fst _ _)
      have hst_s : ComputableInPolyTime
          (fun s : (((ℕ × CircuitCode) × (List Bool × List Bool)) ×
              ((List Bool × List Bool) × List Bool)) × ℕ => s.1.2)
          encStepIn (encPair (encPair encBits encBits) encBits) :=
        (snd _ _).comp (fst _ _)
      have hn : ComputableInPolyTime
          (fun s : (((ℕ × CircuitCode) × (List Bool × List Bool)) ×
              ((List Bool × List Bool) × List Bool)) × ℕ => s.1.1.1.1)
          encStepIn encUnary :=
        (fst encUnary encCode).comp ((fst encWeakPigeon (encPair encBits encBits)).comp hpar_s)
      have hc : ComputableInPolyTime
          (fun s : (((ℕ × CircuitCode) × (List Bool × List Bool)) ×
              ((List Bool × List Bool) × List Bool)) × ℕ => s.1.1.1.2)
          encStepIn encCode :=
        (snd encUnary encCode).comp ((fst encWeakPigeon (encPair encBits encBits)).comp hpar_s)
      have hh1 : ComputableInPolyTime
          (fun s : (((ℕ × CircuitCode) × (List Bool × List Bool)) ×
              ((List Bool × List Bool) × List Bool)) × ℕ => s.1.2.1.1)
          encStepIn encBits :=
        (fst encBits encBits).comp ((fst (encPair encBits encBits) encBits).comp hst_s)
      have hh2 : ComputableInPolyTime
          (fun s : (((ℕ × CircuitCode) × (List Bool × List Bool)) ×
              ((List Bool × List Bool) × List Bool)) × ℕ => s.1.2.1.2)
          encStepIn encBits :=
        (snd encBits encBits).comp ((fst (encPair encBits encBits) encBits).comp hst_s)
      have hfd : ComputableInPolyTime
          (fun s : (((ℕ × CircuitCode) × (List Bool × List Bool)) ×
              ((List Bool × List Bool) × List Bool)) × ℕ => s.1.2.2)
          encStepIn encBits :=
        (snd (encPair encBits encBits) encBits).comp hst_s
      have hb1 : ComputableInPolyTime
          (fun s : (((ℕ × CircuitCode) × (List Bool × List Bool)) ×
              ((List Bool × List Bool) × List Bool)) × ℕ =>
            s.1.1.2.1.getD s.2 false)
          encStepIn encBool := by
        have hopt := bitsGetElem?
          ((fst encBits encBits).comp ((snd encWeakPigeon (encPair encBits encBits)).comp hpar_s))
          (snd _ _)
        exact (optionGetDWithInput hopt (const false)).of_enc_eq fun _ => rfl
      have hb2 : ComputableInPolyTime
          (fun s : (((ℕ × CircuitCode) × (List Bool × List Bool)) ×
              ((List Bool × List Bool) × List Bool)) × ℕ =>
            s.1.1.2.2.getD s.2 false)
          encStepIn encBool := by
        have hopt := bitsGetElem?
          ((snd encBits encBits).comp ((snd encWeakPigeon (encPair encBits encBits)).comp hpar_s))
          (snd _ _)
        exact (optionGetDWithInput hopt (const false)).of_enc_eq fun _ => rfl
      have hu := bitsAppend hh1 (bitsCons hb1 (const []))
      have hv := bitsAppend hh2 (bitsCons hb2 (const []))
      have hnh1 := computableInPolyTime_evalCircuitRect hn hc hu
      have hnh2 := computableInPolyTime_evalCircuitRect hn hc hv
      have hne_len : ComputableInPolyTime
          (fun s : (((ℕ × CircuitCode) × (List Bool × List Bool)) ×
              ((List Bool × List Bool) × List Bool)) × ℕ =>
            decide (s.1.2.2.length ≠ 2 * (s.1.1.1.1 + 1)))
          encStepIn encBool :=
        bool_not.comp (unary_beq (length_bits.comp hfd)
          (unary_mul.comp ((const 2).prod (unary_add.comp (hn.prod (const 1))))))
      have heq_nh : ComputableInPolyTime
          (fun s : (((ℕ × CircuitCode) × (List Bool × List Bool)) ×
              ((List Bool × List Bool) × List Bool)) × ℕ =>
            decide (evalCircuitRect s.1.1.1.1 s.1.1.1.2 (s.1.2.1.1 ++ [s.1.1.2.1.getD s.2 false]) =
              evalCircuitRect s.1.1.1.1 s.1.1.1.2 (s.1.2.1.2 ++ [s.1.1.2.2.getD s.2 false])))
          encStepIn encBool :=
        hnh1.decide_eq' hnh2
      have hne_uv : ComputableInPolyTime
          (fun s : (((ℕ × CircuitCode) × (List Bool × List Bool)) ×
              ((List Bool × List Bool) × List Bool)) × ℕ =>
            decide (s.1.2.1.1 ++ [s.1.1.2.1.getD s.2 false] ≠
              s.1.2.1.2 ++ [s.1.1.2.2.getD s.2 false]))
          encStepIn encBool :=
        decide_ne hu hv
      have hcond := decide_and hne_len (decide_and heq_nh hne_uv)
      have hfound := ComputableInPolyTime.ite hcond (bitsAppend hu hv) hfd
      exact (hnh1.prod hnh2).prod hfound
    have hfold : ComputableInPolyTime
        (fun q => (List.range (kFn q)).foldl
          (fun st i => mdStep (nFn q) q.1.2 (m1Fn q) (m2Fn q) st i)
          (((q.2.take (pFn q)).take (nFn q), (q.2.drop (pFn q)).take (nFn q)), []))
        (encPair encWeakPigeon encBits) (encPair (encPair encBits encBits) encBits) := by
      refine foldlWith (par := parFn)
        (list := fun q => List.range (kFn q))
        (init := fun q => (((q.2.take (pFn q)).take (nFn q),
          (q.2.drop (pFn q)).take (nFn q)), []))
        (step := fun pr st i => mdStep pr.1.1 pr.1.2 pr.2.1 pr.2.2 st i)
        hpar hrange hinit hstep (B := fun q => 10 * (encPair encWeakPigeon encBits q).length + 20)
        (((PolyBounded.const 10).mul PolyBounded.self).add (PolyBounded.const 20)) fun q i _ => ?_
      set M := max (nFn q) q.2.length
      have hM : M ≤ (encPair encWeakPigeon encBits q).length := by
        simp only [M, nFn, length_encPair, encWeakPigeon, encUnary_apply, encBits_apply,
          List.length_replicate]
        omega
      have hinv : ∀ l : List ℕ, ∀ st : (List Bool × List Bool) × List Bool,
          st.1.1.length ≤ M → st.1.2.length ≤ M → st.2.length ≤ 2 * (M + 1) →
          let res := l.foldl (fun s idx => mdStep (nFn q) q.1.2 (m1Fn q) (m2Fn q) s idx) st
          res.1.1.length ≤ M ∧ res.1.2.length ≤ M ∧ res.2.length ≤ 2 * (M + 1) := by
        intro l
        induction l with
        | nil => intro st h1 h2 h3; exact ⟨h1, h2, h3⟩
        | cons x xs ih =>
          intro st h1 h2 h3
          refine ih _ ?_ ?_ ?_
          · simp only [mdStep, length_evalCircuitRect]; omega
          · simp only [mdStep, length_evalCircuitRect]; omega
          · simp only [mdStep]
            split_ifs
            · simp only [List.length_append, List.length_singleton]; omega
            · omega
      have h01 : ((q.2.take (pFn q)).take (nFn q)).length ≤ M := by
        have hlen1 : ((q.2.take (pFn q)).take (nFn q)).length ≤ q.2.length :=
          (by simp : ((q.2.take (pFn q)).take (nFn q)).length ≤
            (q.2.take (pFn q)).length).trans (by simp)
        omega
      have h02 : ((q.2.drop (pFn q)).take (nFn q)).length ≤ M := by
        have hlen2 : ((q.2.drop (pFn q)).take (nFn q)).length ≤ q.2.length := by
          have h2 : ((q.2.drop (pFn q)).take (nFn q)).length ≤ (q.2.drop (pFn q)).length := by
            simp
          simp only [List.length_drop] at h2
          omega
        omega
      have hres := hinv ((List.range (kFn q)).take i)
        (((q.2.take (pFn q)).take (nFn q), (q.2.drop (pFn q)).take (nFn q)), [])
        h01 h02 (by simp)
      have hb1 : ((List.range (kFn q)).take i |>.foldl
          (fun st j => mdStep (q.1.1 - 1) q.1.2 (m1Fn q) (m2Fn q) st j)
          (((q.2.take (pFn q)).take (nFn q), (q.2.drop (pFn q)).take (nFn q)), [])).1.1.length ≤
          M := hres.1
      have hb2 : ((List.range (kFn q)).take i |>.foldl
          (fun st j => mdStep (q.1.1 - 1) q.1.2 (m1Fn q) (m2Fn q) st j)
          (((q.2.take (pFn q)).take (nFn q), (q.2.drop (pFn q)).take (nFn q)), [])).1.2.length ≤
          M := hres.2.1
      have hb3 : ((List.range (kFn q)).take i |>.foldl
          (fun st j => mdStep (q.1.1 - 1) q.1.2 (m1Fn q) (m2Fn q) st j)
          (((q.2.take (pFn q)).take (nFn q), (q.2.drop (pFn q)).take (nFn q)), [])).2.length ≤
          2 * (M + 1) := hres.2.2
      dsimp only [parFn] at *
      simp only [length_encPair, encBits_apply] at *
      omega
    exact (snd (encPair encBits encBits) encBits).comp hfold
  refine .of_isTotalSearch ?_ hf hg fun a w hw => ?_
  · intro b
    by_cases hpos : 1 ≤ b.1
    · let f' : CubeVertex (p.eval b.1) → CubeVertex b.1 :=
        fun u => ⟨evalCircuitRect b.1 b.2 u.1, length_evalCircuitRect _ _ _⟩
      have hlt : Fintype.card (CubeVertex b.1) < Fintype.card (CubeVertex (p.eval b.1)) := by
        rw [card_cubeVertex, card_cubeVertex]
        exact Nat.pow_lt_pow_right (by decide : 1 < 2) (hp b.1 hpos)
      obtain ⟨u, v, hne, huv⟩ := Fintype.exists_ne_map_eq_of_card_lt f' hlt
      refine ⟨u.1 ++ v.1, ?_⟩
      simp only [WeakPigeonPoly, hpos, ↓reduceIte]
      refine ⟨by simp [u.2, v.2, Nat.two_mul], ?_⟩
      rw [List.take_left' u.2, List.drop_left' u.2]
      exact ⟨fun h => hne (Subtype.ext h), congrArg Subtype.val huv⟩
    · exact ⟨[], by simp [WeakPigeonPoly, hpos]⟩
  · by_cases hge2 : 2 ≤ a.1
    · have ha1 : 1 ≤ a.1 - 1 := by omega
      simp only [f, hge2, ↓reduceIte, WeakPigeonPoly, ha1] at hw
      obtain ⟨hwlen, hne, hcoll⟩ := hw
      set n := a.1 - 1
      set P := p.eval n
      set k := P - n
      have hnpos : 1 ≤ n := by omega
      have hgt : n < P := hp n hnpos
      set z₁ := w.take P
      set z₂ := w.drop P
      have hz₁ : z₁.length = P := by simp [z₁, hwlen]; omega
      have hz₂ : z₂.length = P := by simp [z₂, hwlen]; omega
      have hsem1 :
          evalCircuitRect n (mdCode a) z₁ = mdFold n a.2 (z₁.take n) ((z₁.drop n).take k) := by
        rw [evalCircuitRect, hsem a z₁ hz₁, padBits_of_length_eq (hmd_len a z₁ hz₁)]
        simp [mdEval, hge2, n, P, k]
      have hsem2 :
          evalCircuitRect n (mdCode a) z₂ = mdFold n a.2 (z₂.take n) ((z₂.drop n).take k) := by
        rw [evalCircuitRect, hsem a z₂ hz₂, padBits_of_length_eq (hmd_len a z₂ hz₂)]
        simp [mdEval, hge2, n, P, k]
      rw [hsem1, hsem2] at hcoll
      have hm1len : ((z₁.drop n).take k).length = k := by simp [hz₁]; omega
      have hm2len : ((z₂.drop n).take k).length = k := by simp [hz₂]; omega
      have hres := mdStep_sound n a.2 ((z₁.drop n).take k) ((z₂.drop n).take k) k
        (z₁.take n) (z₂.take n) [] (by simp [hz₁]; omega) (by simp [hz₂]; omega)
        (by omega) (by rw [hm1len, hm2len]) (by simp) (Or.inr rfl)
      have htk1 : ((z₁.drop n).take k).take k = (z₁.drop n).take k := by
        simp [List.take_take]
      have htk2 : ((z₂.drop n).take k).take k = (z₂.drop n).take k := by
        simp [List.take_take]
      have hdiff : z₁.take n ≠ z₂.take n ∨ (z₁.drop n).take k ≠ (z₂.drop n).take k := by
        by_contra! hboth
        apply hne
        have hz1split : z₁ = z₁.take n ++ (z₁.drop n).take k := by
          have : (z₁.drop n).length = k := by simp [hz₁, k]
          rw [← this, List.take_length, List.take_append_drop]
        have hz2split : z₂ = z₂.take n ++ (z₂.drop n).take k := by
          have : (z₂.drop n).length = k := by simp [hz₂, k]
          rw [← this, List.take_length, List.take_append_drop]
        rw [hz1split, hz2split, hboth.1, hboth.2]
      have hlenres := hres.2.2.2.2 (by simp) (by simpa [htk1, htk2] using hdiff)
        (by simpa [htk1, htk2] using hcoll)
      have hsol := hres.2.2.2.1 _ _ hlenres rfl rfl
      have ha_pos : 1 ≤ a.1 := by omega
      have hg2 : g (a, w) = ((List.range k).foldl
          (mdStep n a.2 ((z₁.drop n).take k) ((z₂.drop n).take k))
          ((z₁.take n, z₂.take n), [])).2 := by
        simp [g, hge2, n, P, k, z₁, z₂]
      simp only [WeakPigeon, weakPigeonRel, ha_pos, ↓reduceIte, hg2]
      refine ⟨?_, ?_, ?_⟩
      · simpa only [show a.1 = n + 1 by omega] using hlenres
      · simpa only [show a.1 = n + 1 by omega] using hsol.1
      · rw [show a.1 - 1 = n by omega, show a.1 = n + 1 by omega]
        exact hsol.2
    · by_cases ha1 : a.1 = 1
      · have hg1 : g (a, w) = [false, true] := by simp [g, ha1]
        simp only [WeakPigeon, weakPigeonRel, ha1, le_refl, ↓reduceIte, hg1]
        refine ⟨rfl, by decide, ?_⟩
        have h01 : evalCircuitRect 0 a.2 [false] = [] :=
          List.eq_nil_of_length_eq_zero (length_evalCircuitRect _ _ _)
        have h02 : evalCircuitRect 0 a.2 [true] = [] :=
          List.eq_nil_of_length_eq_zero (length_evalCircuitRect _ _ _)
        simp [List.take, List.drop, h01, h02]
      · have ha0 : a.1 = 0 := by omega
        simp [WeakPigeon, weakPigeonRel, ha0, g]

/-- **`PWPP`-completeness of `WeakPigeonPoly p`**: for every polynomial `p` with
`∀ n ≥ 1, n < p.eval n`, `WeakPigeonPoly p` is `PWPP`-complete. -/
theorem WeakPigeonPoly_searchComplete {p : Polynomial ℕ} (hp : ∀ n, 1 ≤ n → n < p.eval n) :
    SearchComplete @PWPP encWeakPigeon (WeakPigeonPoly p) :=
  ⟨WeakPigeonPoly_mem_PWPP hp,
    WeakPigeon_searchComplete.2.trans (WeakPigeon_reducible_WeakPigeonPoly hp)⟩

/-! ### General Pigeonhole Principle -/

/-- Search relation of `GeneralPigeon k`: given `k : ℕ → ℕ`, a circuit mapping
`{0, 1} ^ n → {0, 1} ^ n` (`1 ≤ n` and `1 ≤ k n`), find either a collision `x ≠ y` or a
preimage `x` whose output `F(x)` has binary value strictly less than `k n`. -/
@[expose] def generalPigeonRel (k : ℕ → ℕ) (n : α → ℕ) (F : α × List Bool → List Bool)
    (a : α) (w : List Bool) : Prop :=
  if 1 ≤ n a ∧ 1 ≤ k (n a) then
    w.length = 2 * n a ∧
      ((w.take (n a) ≠ w.drop (n a) ∧ F (a, w.take (n a)) = F (a, w.drop (n a))) ∨
        binaryValue (F (a, w.take (n a))) < k (n a))
  else w = []

/-- **Circuit `GeneralPigeon k`**. -/
@[expose] def GeneralPigeon (k : ℕ → ℕ) : (ℕ × CircuitCode) → List Bool → Prop :=
  generalPigeonRel k Prod.fst (fun p => evalCircuitCode p.1.1 p.1.2 p.2)

/-- `generalPigeonRel k` is total whenever `F` preserves width. -/
theorem isTotalSearch_generalPigeonRel {k : ℕ → ℕ} {n : α → ℕ}
    {F : α × List Bool → List Bool} (hF : PreservesWidth n F) :
    IsTotalSearch (generalPigeonRel k n F) := by
  intro a
  by_cases hvalid : 1 ≤ n a ∧ 1 ≤ k (n a)
  · let F' : α × List Bool → List Bool := fun p =>
      if binaryValue (F p) < k (n p.1) then zeroVertex (n p.1) else F p
    have hF' : ∀ u, u.length = n a → (F' (a, u)).length = n a := by
      intro u hu
      dsimp only [F']
      split_ifs
      · exact length_zeroVertex _
      · exact hF a u hu
    obtain ⟨w, hwlen, hsol⟩ := exists_pigeon hF'
    have hu_len : (w.take (n a)).length = n a := by simp only [List.length_take]; omega
    have hv_len : (w.drop (n a)).length = n a := by simp only [List.length_drop]; omega
    rcases hsol with hz | ⟨hne, hcoll⟩
    · refine ⟨w, ?_⟩
      simp only [generalPigeonRel, hvalid]
      refine ⟨hwlen, .inr ?_⟩
      dsimp only [F'] at hz
      split_ifs at hz with hlt
      · exact hlt
      · rw [hz, zeroVertex, binaryValue_replicate_false]
        exact hvalid.2
    · by_cases hlt₁ : binaryValue (F (a, w.take (n a))) < k (n a)
      · exact ⟨w, by simp only [generalPigeonRel, hvalid]; exact ⟨hwlen, .inr hlt₁⟩⟩
      · by_cases hlt₂ : binaryValue (F (a, w.drop (n a))) < k (n a)
        · refine ⟨w.drop (n a) ++ w.take (n a), ?_⟩
          simp only [generalPigeonRel, hvalid]
          rw [List.take_left' hv_len]
          exact ⟨by simp [hv_len, hu_len, Nat.two_mul], .inr hlt₂⟩
        · refine ⟨w, ?_⟩
          simp only [generalPigeonRel, hvalid]
          refine ⟨hwlen, .inl ⟨hne, ?_⟩⟩
          simpa only [F', hlt₁, hlt₂, ↓reduceIte] using hcoll
  · exact ⟨[], by simp [generalPigeonRel, hvalid]⟩

theorem isTotalSearch_GeneralPigeon (k : ℕ → ℕ) : IsTotalSearch (GeneralPigeon k) :=
  isTotalSearch_generalPigeonRel fun _ _ _ => length_evalCircuitCode _ _ _

/-- When `k : ℕ → ℕ` is binary polynomial-time computable on unary `n`, `GeneralPigeon k` belongs
to `FNP`, `TFNP`, and `PPP`. -/
theorem GeneralPigeon_mem_PPP {k : ℕ → ℕ} (hk : ComputableInPolyTime k encUnary encNat) :
    GeneralPigeon k ∈ PPP encPigeon := by
  have hFNP : GeneralPigeon k ∈ FNP encPigeon := by
    obtain ⟨p, hp⟩ := (polyBounded (fst encUnary encCode)).exists_polynomial
    refine mem_FNP.mpr ⟨⟨2 * p, fun a w h => ?_⟩,
      fun x => if 1 ≤ x.1.1 ∧ 1 ≤ k x.1.1 then
        decide (x.2.length = 2 * x.1.1) &&
          ((decide (x.2.take x.1.1 ≠ x.2.drop x.1.1) &&
            decide (evalCircuitCode x.1.1 x.1.2 (x.2.take x.1.1) =
              evalCircuitCode x.1.1 x.1.2 (x.2.drop x.1.1))) ||
            decide (binaryValue (evalCircuitCode x.1.1 x.1.2 (x.2.take x.1.1)) < k x.1.1))
      else x.2.isEmpty, ?_, fun a w => ?_⟩
    · simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
      by_cases hv : 1 ≤ a.1 ∧ 1 ≤ k a.1
      · simp only [GeneralPigeon, generalPigeonRel, hv] at h
        have hwlen : w.length = 2 * a.1 := h.1
        have ha : a.1 ≤ p.eval (encPigeon a).length := hp a
        omega
      · simp only [GeneralPigeon, generalPigeonRel, hv, ↓reduceIte] at h
        subst h
        simp
    · have hk' : ComputableInPolyTime (fun x : (ℕ × CircuitCode) × List Bool => k x.1.1)
          (encPair encPigeon encBits) encNat :=
        hk.comp ((fst encUnary encCode).comp (fst encPigeon encBits))
      have hv : ComputableInPolyTime
          (fun x : (ℕ × CircuitCode) × List Bool => decide (1 ≤ x.1.1 ∧ 1 ≤ k x.1.1))
          (encPair encPigeon encBits) encBool :=
        decide_and
          (unary_le.comp ((const 1).prod ((fst encUnary encCode).comp (fst encPigeon encBits))))
          (binary_le' (const 1) hk')
      refine ite_decide hv ?_ (bitsIsEmpty.comp (snd encPigeon encBits))
      have hlt : ComputableInPolyTime
          (fun x : (ℕ × CircuitCode) × List Bool =>
            decide (binaryValue (evalCircuitCode x.1.1 x.1.2 (x.2.take x.1.1)) < k x.1.1))
          (encPair encPigeon encBits) encBool :=
        binary_lt' (by fun_prop) hk'
      fun_prop
    · by_cases hv : 1 ≤ a.1 ∧ 1 ≤ k a.1
      · simp [GeneralPigeon, generalPigeonRel, hv]
      · simp [GeneralPigeon, generalPigeonRel, hv, List.isEmpty_iff]
  let F' : (ℕ × CircuitCode) × List Bool → List Bool := fun p =>
    if (1 ≤ p.1.1 ∧ 1 ≤ k p.1.1) ∧ binaryValue (evalCircuitCode p.1.1 p.1.2 p.2) < k p.1.1 then
      zeroVertex p.1.1
    else evalCircuitCode p.1.1 p.1.2 p.2
  have hk' : ComputableInPolyTime (fun p : (ℕ × CircuitCode) × List Bool => k p.1.1)
      (encPair encPigeon encBits) encNat :=
    hk.comp ((fst encUnary encCode).comp (fst encPigeon encBits))
  have hv' : ComputableInPolyTime
      (fun p : (ℕ × CircuitCode) × List Bool => decide (1 ≤ p.1.1 ∧ 1 ≤ k p.1.1))
      (encPair encPigeon encBits) encBool :=
    decide_and
      (unary_le.comp ((const 1).prod ((fst encUnary encCode).comp (fst encPigeon encBits))))
      (binary_le' (const 1) hk')
  have hlt' : ComputableInPolyTime
      (fun p : (ℕ × CircuitCode) × List Bool =>
        decide (binaryValue (evalCircuitCode p.1.1 p.1.2 p.2) < k p.1.1))
      (encPair encPigeon encBits) encBool :=
    binary_lt' (by fun_prop) hk'
  have hF' : ComputableInPolyTime F' (encPair encPigeon encBits) encBits :=
    ite_decide (decide_and hv' hlt')
      (computableInPolyTime_zeroVertex_comp ((fst encUnary encCode).comp (fst encPigeon encBits)))
      (by fun_prop)
  have hlen' : PreservesWidth Prod.fst F' := by
    intro a u _
    dsimp only [F']
    split_ifs
    · exact length_zeroVertex _
    · exact length_evalCircuitCode _ _ _
  refine mem_PPP.mpr ⟨hFNP, Prod.fst, F', by fun_prop, hF', hlen', ?_⟩
  let g : (ℕ × CircuitCode) × List Bool → List Bool := fun p =>
    if 1 ≤ p.1.1 ∧ 1 ≤ k p.1.1 then
      if binaryValue (evalCircuitCode p.1.1 p.1.2 (p.2.drop p.1.1)) < k p.1.1 then
        p.2.drop p.1.1 ++ p.2.take p.1.1
      else p.2
    else []
  have hlt2 : ComputableInPolyTime
      (fun p : (ℕ × CircuitCode) × List Bool =>
        decide (binaryValue (evalCircuitCode p.1.1 p.1.2 (p.2.drop p.1.1)) < k p.1.1))
      (encPair encPigeon encBits) encBool :=
    binary_lt' (by fun_prop) hk'
  have hg : ComputableInPolyTime g (encPair encPigeon encBits) encBits :=
    ite_decide hv'
      (ite_decide hlt2
        (bitsAppend (bitsDropWithInput (snd _ _) ((fst encUnary encCode).comp (fst _ _)))
          (bitsTakeWithInput (snd _ _) ((fst encUnary encCode).comp (fst _ _))))
        (snd _ _))
      (const [])
  refine .of_isTotalSearch (isTotalSearch_pigeonRel hlen') ComputableInPolyTime.id' hg ?_
  intro a w hw
  by_cases hv : 1 ≤ a.1 ∧ 1 ≤ k a.1
  · obtain ⟨hwlen, hsol⟩ := hw
    have hu_len : (w.take a.1).length = a.1 := by simp only [List.length_take]; omega
    have hv_len : (w.drop a.1).length = a.1 := by simp only [List.length_drop]; omega
    rcases hsol with hz | ⟨hne, hcoll⟩
    · simp only [F', hv, true_and] at hz
      have hlt1 : binaryValue (evalCircuitCode a.1 a.2 (w.take a.1)) < k a.1 := by
        split_ifs at hz with hlt
        · exact hlt
        · rw [hz, zeroVertex, binaryValue_replicate_false]
          exact hv.2
      by_cases hlt2 : binaryValue (evalCircuitCode a.1 a.2 (w.drop a.1)) < k a.1
      · simp only [g, hv, and_self, hlt2, ↓reduceIte, GeneralPigeon, generalPigeonRel]
        rw [List.take_left' hv_len]
        exact ⟨by simp [hv_len, hu_len, Nat.two_mul], .inr hlt2⟩
      · simp only [g, hv, and_self, hlt2, ↓reduceIte, GeneralPigeon, generalPigeonRel]
        exact ⟨hwlen, .inr hlt1⟩
    · by_cases hlt2 : binaryValue (evalCircuitCode a.1 a.2 (w.drop a.1)) < k a.1
      · simp only [g, hv, and_self, hlt2, ↓reduceIte, GeneralPigeon, generalPigeonRel]
        rw [List.take_left' hv_len]
        exact ⟨by simp [hv_len, hu_len, Nat.two_mul], .inr hlt2⟩
      · simp only [g, hv, and_self, hlt2, ↓reduceIte, GeneralPigeon, generalPigeonRel]
        by_cases hlt1 : binaryValue (evalCircuitCode a.1 a.2 (w.take a.1)) < k a.1
        · exact ⟨hwlen, .inr hlt1⟩
        · simp only [F', hv, true_and, hlt1, hlt2, ↓reduceIte] at hcoll
          exact ⟨hwlen, .inl ⟨hne, hcoll⟩⟩
  · simp [g, hv, GeneralPigeon, generalPigeonRel]

/-- Monotonicity of `GeneralPigeon k`: if `k₂ n ≤ k₁ n` everywhere and `k₂` is
positive for `n ≥ 1`, then `GeneralPigeon k₁` reduces to `GeneralPigeon k₂`. -/
theorem GeneralPigeon_mono {k₁ k₂ : ℕ → ℕ} (hk : ∀ n, k₂ n ≤ k₁ n)
    (hpos : ∀ n, 1 ≤ n → 1 ≤ k₂ n) :
    SearchReducible encPigeon encPigeon (GeneralPigeon k₁) (GeneralPigeon k₂) := by
  refine .of_isTotalSearch (isTotalSearch_GeneralPigeon k₂) ComputableInPolyTime.id'
    (snd encPigeon encBits) fun a w hw => ?_
  by_cases ha : 1 ≤ a.1
  · have h2 : 1 ≤ k₂ a.1 := hpos a.1 ha
    have h1 : 1 ≤ k₁ a.1 := h2.trans (hk a.1)
    have hv2 : 1 ≤ a.1 ∧ 1 ≤ k₂ a.1 := ⟨ha, h2⟩
    have hv1 : 1 ≤ a.1 ∧ 1 ≤ k₁ a.1 := ⟨ha, h1⟩
    simp only [GeneralPigeon, generalPigeonRel, hv2, hv1] at hw ⊢
    rcases hw with ⟨hwlen, hsol⟩
    exact ⟨hwlen, hsol.imp id fun h => lt_of_lt_of_le h (hk a.1)⟩
  · have ha0 : a.1 = 0 := by omega
    simp only [GeneralPigeon, generalPigeonRel, ha0, Nat.not_le_of_lt Nat.zero_lt_one,
      false_and, ↓reduceIte] at hw ⊢
    exact hw

/-- `GeneralPigeon (fun _ => 1)` is equivalent to `Pigeon` on non-degenerate `n ≥ 1` instances
(`Pigeon ≤ GeneralPigeon (fun _ => 1)` unconditionally when `Pigeon` has `1 ≤ n` or zero-width
triviality). -/
theorem GeneralPigeon_one_equiv_Pigeon :
    SearchReducible encPigeon encPigeon Pigeon (GeneralPigeon fun _ => 1) ∧
    SearchReducible encPigeon encPigeon (GeneralPigeon fun _ => 1) Pigeon := by
  constructor
  · refine .of_isTotalSearch (isTotalSearch_GeneralPigeon _) ComputableInPolyTime.id'
      (g := fun p => if 1 ≤ p.1.1 then p.2 else [])
      (ite_decide
        (unary_le.comp ((const 1).prod ((fst encUnary encCode).comp (fst encPigeon encBits))))
        (snd encPigeon encBits) (const []))
      fun a w hw => ?_
    by_cases ha : 1 ≤ a.1
    · have hv : 1 ≤ a.1 ∧ 1 ≤ 1 := ⟨ha, le_rfl⟩
      simp only [GeneralPigeon, generalPigeonRel, hv] at hw
      simp only [ha, ↓reduceIte, Pigeon]
      rcases hw with ⟨hwlen, hcoll | hlt⟩
      · exact ⟨hwlen, .inr hcoll⟩
      · refine ⟨hwlen, .inl ?_⟩
        have hzero : binaryValue (evalCircuitCode a.1 a.2 (w.take a.1)) = 0 := by omega
        exact binaryValue_injective_of_length_eq (by simp)
          (by rw [hzero, zeroVertex, binaryValue_replicate_false])
    · have ha0 : a.1 = 0 := by omega
      simp only [ha, ↓reduceIte, Pigeon, Cslib.Complexity.Pigeon, pigeonRel]
      have hnil : evalCircuitCode 0 a.2 [] = [] :=
        List.eq_nil_of_length_eq_zero (length_evalCircuitCode 0 a.2 [])
      rw [ha0]
      exact ⟨by simp, .inl (by simp [hnil, zeroVertex])⟩
  · refine .of_isTotalSearch isTotalSearch_Pigeon ComputableInPolyTime.id'
      (g := fun p => if 1 ≤ p.1.1 then p.2 else [])
      (ite_decide
        (unary_le.comp ((const 1).prod ((fst encUnary encCode).comp (fst encPigeon encBits))))
        (snd encPigeon encBits) (const []))
      fun a w hw => ?_
    by_cases ha : 1 ≤ a.1
    · have hv : 1 ≤ a.1 ∧ 1 ≤ 1 := ⟨ha, le_rfl⟩
      simp only [Pigeon] at hw
      simp only [ha, ↓reduceIte, GeneralPigeon, generalPigeonRel, hv]
      rcases hw with ⟨hwlen, hz | hcoll⟩
      · refine ⟨hwlen, .inr ?_⟩
        dsimp only at hz
        rw [hz, zeroVertex, binaryValue_replicate_false]
        omega
      · exact ⟨hwlen, .inl hcoll⟩
    · simp [GeneralPigeon, generalPigeonRel, ha]

/-- `WeakPigeon` is equivalent to `GeneralPigeon (fun n => 2 ^ (n - 1))`. -/
theorem WeakPigeon_equiv_GeneralPigeon_half :
    SearchReducible encWeakPigeon encPigeon WeakPigeon (GeneralPigeon fun n => 2 ^ (n - 1)) ∧
    SearchReducible encPigeon encWeakPigeon (GeneralPigeon fun n => 2 ^ (n - 1)) WeakPigeon := by
  constructor
  · let F : (ℕ × CircuitCode) × List Bool → List Bool := fun p =>
      if 1 ≤ p.1.1 then true :: evalCircuitRect (p.1.1 - 1) p.1.2 p.2 else []
    have hF : ComputableInPolyTime F (encPair encWeakPigeon encBits) encBits :=
      ite_decide (unary_le.comp ((const 1).prod ((fst encUnary encCode).comp (fst _ _))))
        (bitsCons (const true) (by fun_prop)) (const [])
    have hF_len : ∀ a u, u.length = a.1 → (F (a, u)).length = a.1 := by
      intro a u _
      by_cases ha : 1 ≤ a.1
      · simp only [F, ha, ↓reduceIte, List.length_cons, length_evalCircuitRect]
        omega
      · simp only [F, ha, ↓reduceIte, List.length_nil]
        omega
    obtain ⟨c', hc', hsem⟩ := exists_uniformCircuitCodes (fst encUnary encCode)
      (fst encUnary encCode) hF hF_len
    refine .of_isTotalSearch (isTotalSearch_GeneralPigeon _)
      ((fst encUnary encCode).prod hc')
      (g := fun p => if 1 ≤ p.1.1 then p.2 else [])
      (ite_decide (unary_le.comp ((const 1).prod ((fst encUnary encCode).comp (fst _ _))))
        (snd _ _) (const []))
      fun a w hw => ?_
    by_cases ha : 1 ≤ a.1
    · have hpowpos : 1 ≤ 2 ^ (a.1 - 1) := Nat.one_le_pow _ 2 (by decide)
      have hv : 1 ≤ a.1 ∧ 1 ≤ 2 ^ (a.1 - 1) := ⟨ha, hpowpos⟩
      simp only [GeneralPigeon, generalPigeonRel, hv] at hw
      obtain ⟨hwlen, hcoll | hlt⟩ := hw
      · simp only [ha, ↓reduceIte, WeakPigeon, weakPigeonRel]
        have hu : (w.take a.1).length = a.1 := by simp only [List.length_take]; omega
        have hv : (w.drop a.1).length = a.1 := by simp only [List.length_drop]; omega
        have h1 : evalCircuitCode a.1 (c' a) (w.take a.1) =
            true :: evalCircuitRect (a.1 - 1) a.2 (w.take a.1) := by
          rw [evalCircuitCode, hsem a _ hu,
            padBits_of_length_eq (by simp [F, ha])]
          simp [F, ha]
        have h2 : evalCircuitCode a.1 (c' a) (w.drop a.1) =
            true :: evalCircuitRect (a.1 - 1) a.2 (w.drop a.1) := by
          rw [evalCircuitCode, hsem a _ hv,
            padBits_of_length_eq (by simp [F, ha])]
          simp [F, ha]
        rw [h1, h2, List.cons.injEq] at hcoll
        exact ⟨hwlen, hcoll.1, hcoll.2.2⟩
      · exfalso
        have hu : (w.take a.1).length = a.1 := by simp only [List.length_take]; omega
        have h1 : evalCircuitCode a.1 (c' a) (w.take a.1) =
            true :: evalCircuitRect (a.1 - 1) a.2 (w.take a.1) := by
          rw [evalCircuitCode, hsem a _ hu,
            padBits_of_length_eq (by simp [F, ha])]
          simp [F, ha]
        rw [h1, binaryValue_cons, Bool.toNat_true, one_mul, length_evalCircuitRect] at hlt
        omega
    · simp [WeakPigeon, weakPigeonRel, ha]
  · let F : (ℕ × CircuitCode) × List Bool → List Bool := fun p =>
      if 1 ≤ p.1.1 then
        let y := evalCircuitCode p.1.1 p.1.2 p.2
        if binaryValue y < 2 ^ (p.1.1 - 1) then zeroVertex (p.1.1 - 1) else y.tail
      else []
    have hpow : ComputableInPolyTime
        (fun p : (ℕ × CircuitCode) × List Bool => 2 ^ (p.1.1 - 1))
        (encPair encPigeon encBits) encNat :=
      binary_two_pow.comp
        (unary_sub.comp (((fst encUnary encCode).comp (fst _ _)).prod (const 1)))
    have hF : ComputableInPolyTime F (encPair encPigeon encBits) encBits := by
      unfold F
      refine ite_decide (unary_le.comp ((const 1).prod ((fst encUnary encCode).comp (fst _ _))))
        (ite_decide (binary_lt' (by fun_prop) hpow)
          (computableInPolyTime_zeroVertex_comp
            (unary_sub.comp (((fst encUnary encCode).comp (fst _ _)).prod (const 1))))
          (bitsTail.comp (by fun_prop)))
        (const [])
    have hF_len : ∀ a u, u.length = a.1 → (F (a, u)).length = a.1 - 1 := by
      intro a u _
      by_cases ha : 1 ≤ a.1
      · dsimp only [F]
        simp only [ha, ↓reduceIte]
        split_ifs
        · exact length_zeroVertex _
        · simp [length_evalCircuitCode]
      · simp only [F, ha, ↓reduceIte, List.length_nil]
        omega
    obtain ⟨c', hc', hsem⟩ := exists_uniformCircuitCodes (fst encUnary encCode)
      (unary_sub.comp ((fst encUnary encCode).prod (const 1))) hF hF_len
    let g : (ℕ × CircuitCode) × List Bool → List Bool := fun p =>
      if 1 ≤ p.1.1 then
        if binaryValue (evalCircuitCode p.1.1 p.1.2 (p.2.drop p.1.1)) < 2 ^ (p.1.1 - 1) then
          p.2.drop p.1.1 ++ p.2.take p.1.1
        else p.2
      else []
    have hg : ComputableInPolyTime g (encPair encPigeon encBits) encBits :=
      ite_decide (unary_le.comp ((const 1).prod ((fst encUnary encCode).comp (fst _ _))))
        (ite_decide (binary_lt' (by fun_prop) hpow)
          (bitsAppend (bitsDropWithInput (snd _ _) ((fst encUnary encCode).comp (fst _ _)))
            (bitsTakeWithInput (snd _ _) ((fst encUnary encCode).comp (fst _ _))))
          (snd _ _))
        (const [])
    refine .of_isTotalSearch isTotalSearch_WeakPigeon ((fst encUnary encCode).prod hc') hg
      fun a w hw => ?_
    by_cases ha : 1 ≤ a.1
    · have hpowpos : 1 ≤ 2 ^ (a.1 - 1) := Nat.one_le_pow _ 2 (by decide)
      have hv : 1 ≤ a.1 ∧ 1 ≤ 2 ^ (a.1 - 1) := ⟨ha, hpowpos⟩
      simp only [WeakPigeon, weakPigeonRel, ha, ↓reduceIte] at hw
      obtain ⟨hwlen, hne, hcoll⟩ := hw
      have hu : (w.take a.1).length = a.1 := by simp only [List.length_take]; omega
      have hv_len : (w.drop a.1).length = a.1 := by simp only [List.length_drop]; omega
      by_cases hlt2 : binaryValue (evalCircuitCode a.1 a.2 (w.drop a.1)) < 2 ^ (a.1 - 1)
      · simp only [g, ha, hlt2, ↓reduceIte, GeneralPigeon, generalPigeonRel, hv]
        rw [List.take_left' hv_len]
        exact ⟨by simp [hv_len, hu, Nat.two_mul], .inr hlt2⟩
      · simp only [g, ha, hlt2, ↓reduceIte, GeneralPigeon, generalPigeonRel, hv]
        by_cases hlt1 : binaryValue (evalCircuitCode a.1 a.2 (w.take a.1)) < 2 ^ (a.1 - 1)
        · exact ⟨hwlen, .inr hlt1⟩
        · refine ⟨hwlen, .inl ⟨hne, ?_⟩⟩
          have heq1 : evalCircuitRect (a.1 - 1) (c' a) (w.take a.1) =
              (evalCircuitCode a.1 a.2 (w.take a.1)).tail := by
            rw [evalCircuitRect, hsem a _ hu, padBits_of_length_eq (hF_len a _ hu)]
            simp [F, ha, hlt1]
          have heq2 : evalCircuitRect (a.1 - 1) (c' a) (w.drop a.1) =
              (evalCircuitCode a.1 a.2 (w.drop a.1)).tail := by
            rw [evalCircuitRect, hsem a _ hv_len, padBits_of_length_eq (hF_len a _ hv_len)]
            simp [F, ha, hlt2]
          rw [heq1, heq2] at hcoll
          rcases hy1 : evalCircuitCode a.1 a.2 (w.take a.1) with _ | ⟨b₁, t₁⟩
          · have := length_evalCircuitCode a.1 a.2 (w.take a.1)
            rw [hy1] at this
            simp at this
            omega
          · rcases hy2 : evalCircuitCode a.1 a.2 (w.drop a.1) with _ | ⟨b₂, t₂⟩
            · have := length_evalCircuitCode a.1 a.2 (w.drop a.1)
              rw [hy2] at this
              simp at this
              omega
            · have hb₁ : b₁ = true := by
                cases b₁
                · exfalso
                  apply hlt1
                  rw [hy1, binaryValue_cons, Bool.toNat_false, zero_mul, zero_add]
                  have hlt := binaryValue_lt_two_pow t₁
                  have htlen : t₁.length = a.1 - 1 := by
                    have := length_evalCircuitCode a.1 a.2 (w.take a.1)
                    rw [hy1] at this
                    simp at this
                    omega
                  rwa [htlen] at hlt
                · rfl
              have hb₂ : b₂ = true := by
                cases b₂
                · exfalso
                  apply hlt2
                  rw [hy2, binaryValue_cons, Bool.toNat_false, zero_mul, zero_add]
                  have hlt := binaryValue_lt_two_pow t₂
                  have htlen : t₂.length = a.1 - 1 := by
                    have := length_evalCircuitCode a.1 a.2 (w.drop a.1)
                    rw [hy2] at this
                    simp at this
                    omega
                  rwa [htlen] at hlt
                · rfl
              rw [hy1, hy2] at hcoll
              simp only [List.tail_cons] at hcoll
              rw [hb₁, hb₂, hcoll]
    · simp [g, ha, GeneralPigeon, generalPigeonRel]

end Cslib.Complexity
