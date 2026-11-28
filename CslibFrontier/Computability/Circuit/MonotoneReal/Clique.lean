module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Clique
public import CslibFrontier.Computability.Circuit.Monotone.Clique.Negative
public import CslibFrontier.Foundations.Combinatorics.Sunflower
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Monotone.Clique.Positive
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotone Real Circuits and Exponential Clique-Coloring Lower Bounds

A monotone real circuit computes a real-valued function on Boolean inputs using arbitrary monotone
binary real gates. Extending the sunflower-based approximation method from monotone Boolean
circuits to real-valued closed approximators yields an unconditional exponential size lower bound
for separating `k`-cliques from `r`-colorable graphs.

## Main definitions

* `CslibFrontier.Circuits.MonotoneReal.MonotoneRealGate`: gate specification for a monotone real
  circuit (Boolean input wire, real constant, or monotone binary real operation).
* `CslibFrontier.Circuits.MonotoneReal.MonotoneRealCircuit`: acyclic monotone real circuit with a
  distinguished output wire, evaluated via `MonotoneRealCircuit.eval`.
* `CslibFrontier.Circuits.MonotoneReal.RealSeparates`: real-valued separation of `k`-cliques
  (output `≥ 1`) from `r`-colorable graphs (output `≤ 0`).

## Main results

* `CslibFrontier.Circuits.MonotoneReal.monotoneRealCircuit_clique_lb_parametric`: parametric size
  lower bound from positive and negative sunflower error budgets.
* `CslibFrontier.Circuits.MonotoneReal.monotoneRealCircuit_clique_lb`: explicit exponential lower
  bound `2 ^ l < C.size` for separating `(4 * l ^ 2 + 1)`-cliques from `(4 * l ^ 2)`-colorable
  graphs above an explicit polynomial vertex threshold.
-/

public section

namespace CslibFrontier.Circuits.MonotoneReal

open Cslib Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Clique
  Cslib.Circuits.Monotone Finset

/-! ### Monotone Real Circuits -/

/-- A gate at wire index `k` of a monotone real circuit on `m` Boolean inputs. -/
inductive MonotoneRealGate (m : ℕ) (k : ℕ) : Type
  /-- Input wire `j` (`0` for `false`, `1` for `true`). -/
  | input (j : Fin m) : MonotoneRealGate m k
  /-- Constant real wire `c`. -/
  | const (c : ℝ) : MonotoneRealGate m k
  /-- Arbitrary monotone binary real gate applied to two earlier wires `i₁, i₂ < k`. -/
  | binary (f : ℝ → ℝ → ℝ)
      (hmono : ∀ ⦃a₁ a₂ b₁ b₂ : ℝ⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → f a₁ b₁ ≤ f a₂ b₂)
      (i₁ i₂ : Fin k) : MonotoneRealGate m k

/-- A monotone real circuit on `m` Boolean inputs of size `size`, with distinguished output wire
(or `0` if empty). -/
structure MonotoneRealCircuit (m : ℕ) where
  /-- Number of gates in the circuit. -/
  size : ℕ
  /-- Gate specification at each wire `k : Fin size`. -/
  gates : ∀ k : Fin size, MonotoneRealGate m k.val
  /-- Output wire index (if `size > 0`). -/
  out : Fin size

namespace MonotoneRealCircuit

/-- Value of wire `k` of a monotone real circuit on input `x : Fin m → Bool`. -/
noncomputable def evalWire {m : ℕ} (C : MonotoneRealCircuit m) (x : Fin m → Bool)
    (k : Fin C.size) : ℝ :=
  match C.gates k with
  | .input j => if x j then 1 else 0
  | .const c => c
  | .binary f _ i₁ i₂ =>
      have hi₁ : i₁.val < k.val := i₁.isLt
      have hi₂ : i₂.val < k.val := i₂.isLt
      f (C.evalWire x ⟨i₁.val, lt_trans hi₁ k.isLt⟩)
        (C.evalWire x ⟨i₂.val, lt_trans hi₂ k.isLt⟩)
termination_by k.val

/-- Output value of a monotone real circuit on input `x`. -/
@[expose] noncomputable def eval {m : ℕ} (C : MonotoneRealCircuit m) (x : Fin m → Bool) : ℝ :=
  C.evalWire x C.out

theorem evalWire_input {m : ℕ} (C : MonotoneRealCircuit m) (x : Fin m → Bool)
    (k : Fin C.size) {j : Fin m} (h : C.gates k = .input j) :
    C.evalWire x k = if x j then 1 else 0 := by
  conv_lhs => unfold evalWire
  rw [h]

theorem evalWire_const {m : ℕ} (C : MonotoneRealCircuit m) (x : Fin m → Bool)
    (k : Fin C.size) {c : ℝ} (h : C.gates k = .const c) :
    C.evalWire x k = c := by
  conv_lhs => unfold evalWire
  rw [h]

theorem evalWire_binary {m : ℕ} (C : MonotoneRealCircuit m) (x : Fin m → Bool)
    (k : Fin C.size) {f : ℝ → ℝ → ℝ}
    {hmono : ∀ ⦃a₁ a₂ b₁ b₂ : ℝ⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → f a₁ b₁ ≤ f a₂ b₂}
    {i₁ i₂ : Fin k.val} (h : C.gates k = .binary f hmono i₁ i₂) :
    C.evalWire x k =
      f (C.evalWire x ⟨i₁.val, lt_trans i₁.isLt k.isLt⟩)
        (C.evalWire x ⟨i₂.val, lt_trans i₂.isLt k.isLt⟩) := by
  conv_lhs => unfold evalWire
  rw [h]

end MonotoneRealCircuit

/-- A real-valued function on `edgeCount n` Boolean edge indicators separates `k`-cliques from
`r`-colorable graphs if it is `≥ 1` on every graph with a `k`-clique and `≤ 0` on every
`r`-colorable graph. -/
@[expose] def RealSeparates (n k r : ℕ) (g : (Fin (edgeCount n) → Bool) → ℝ) : Prop :=
  (∀ x, Circuits.clique n k x = true → 1 ≤ g x) ∧
  (∀ x, (graph x).Colorable r → g x ≤ 0)


/-! ### Real-Valued Approximator Lower Bound on Monotone Real Circuits -/

/-- All vertex subsets of `Fin n` of cardinality at most `l`. -/
private def smallSets (n l : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun W => W.card ≤ l

private theorem empty_mem_smallSets (n l : ℕ) : ∅ ∈ smallSets n l := by
  simp [smallSets]

private theorem card_smallSets_le (n l : ℕ) : (smallSets n l).card ≤ (n + 1) ^ l := by
  classical
  let f : (Fin l → Option (Fin n)) → Finset (Fin n) := fun g =>
    Finset.univ.biUnion fun i => match g i with | none => ∅ | some v => {v}
  have hsurj : smallSets n l ⊆ Finset.univ.image f := by
    intro W hW
    have hWle : W.card ≤ l := (Finset.mem_filter.1 hW).2
    let e : W ≃ Fin W.card := W.equivFin
    let g : Fin l → Option (Fin n) := fun i =>
      if h : i.val < W.card then some (e.symm ⟨i.val, h⟩).1 else none
    refine Finset.mem_image.2 ⟨g, Finset.mem_univ g, ?_⟩
    ext v
    simp only [f, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      dsimp only [g] at hi
      split_ifs at hi with hlt
      · simp only [Finset.mem_singleton] at hi
        rw [hi]; exact (e.symm ⟨i.val, hlt⟩).2
      · simp at hi
    · intro hv
      let idx := e ⟨v, hv⟩
      refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt hWle⟩, ?_⟩
      simp only [g, idx.isLt, ↓reduceDIte, Finset.mem_singleton]
      have : (⟨idx.val, idx.isLt⟩ : Fin W.card) = idx := Fin.ext rfl
      rw [this, Equiv.symm_apply_apply]
  calc (smallSets n l).card ≤ (Finset.univ.image f).card := Finset.card_le_card hsurj
    _ ≤ (Finset.univ : Finset (Fin l → Option (Fin n))).card := Finset.card_image_le
    _ = (n + 1) ^ l := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
          Fintype.card_fin]

/-- A real-valued approximator `μ : Finset (Fin n) → ℝ` is `(p, l)`-closed if it is monotone on
`smallSets n l` and satisfies the `p`-sunflower closure inequality on `smallSets n l`. -/
private def IsClosedApprox (n p l : ℕ) (μ : Finset (Fin n) → ℝ) : Prop :=
  (∀ A ∈ smallSets n l, ∀ B ∈ smallSets n l, A ⊆ B → μ A ≤ μ B) ∧
  (∀ (S : Finset (Finset (Fin n))) (K : Finset (Fin n)),
    S ⊆ smallSets n l → S.card = p → K ∈ smallSets n l →
    (∀ s ∈ S, K ⊆ s) → (S : Set (Finset (Fin n))).Pairwise (fun a b => a ∩ b ⊆ K) →
    ∃ s ∈ S, μ s ≤ μ K)

private theorem evalPos_dom_nonempty {n k : ℕ} (l : ℕ) (C : CliqueSet n k) :
    ((smallSets n l).filter fun W => W ⊆ C.1).Nonempty :=
  ⟨∅, Finset.mem_filter.2 ⟨empty_mem_smallSets n l, Finset.empty_subset _⟩⟩

/-- Positive evaluation of `μ` on a `k`-clique `C`: `max_{W ⊆ C, |W| ≤ l} μ(W)`. -/
private noncomputable def evalPos {n k : ℕ} (l : ℕ) (μ : Finset (Fin n) → ℝ)
    (C : CliqueSet n k) : ℝ :=
  ((smallSets n l).filter fun W => W ⊆ C.1).sup' (evalPos_dom_nonempty l C) μ

private theorem le_evalPos {n k l : ℕ} {μ : Finset (Fin n) → ℝ} {C : CliqueSet n k}
    {W : Finset (Fin n)} (hW : W ∈ smallSets n l) (hsub : W ⊆ C.1) :
    μ W ≤ evalPos l μ C :=
  Finset.le_sup' μ (Finset.mem_filter.2 ⟨hW, hsub⟩)

private theorem evalPos_le_iff {n k l : ℕ} {μ : Finset (Fin n) → ℝ} {C : CliqueSet n k} {a : ℝ} :
    evalPos l μ C ≤ a ↔ ∀ W ∈ smallSets n l, W ⊆ C.1 → μ W ≤ a := by
  rw [evalPos, Finset.sup'_le_iff]
  constructor
  · intro h W hW hsub
    exact h W (Finset.mem_filter.2 ⟨hW, hsub⟩)
  · intro h W hW
    obtain ⟨hWs, hWsub⟩ := Finset.mem_filter.1 hW
    exact h W hWs hWsub

private theorem evalNeg_dom_nonempty {n r : ℕ} (l : ℕ) (c : Coloring n r) :
    ((smallSets n l).filter fun W => ∀ x ∈ W, ∀ y ∈ W, c x = c y → x = y).Nonempty :=
  ⟨∅, Finset.mem_filter.2 ⟨empty_mem_smallSets n l, by simp⟩⟩

/-- Negative evaluation of `μ` on an `r`-coloring `c`: `max_{|W| ≤ l, InjOn c W} μ(W)`. -/
private noncomputable def evalNeg {n r : ℕ} (l : ℕ) (μ : Finset (Fin n) → ℝ)
    (c : Coloring n r) : ℝ :=
  ((smallSets n l).filter fun W => ∀ x ∈ W, ∀ y ∈ W, c x = c y → x = y).sup'
    (evalNeg_dom_nonempty l c) μ

private theorem le_evalNeg {n r l : ℕ} {μ : Finset (Fin n) → ℝ} {c : Coloring n r}
    {W : Finset (Fin n)} (hW : W ∈ smallSets n l) (hinj : Set.InjOn c (W : Set (Fin n))) :
    μ W ≤ evalNeg l μ c :=
  Finset.le_sup' μ (Finset.mem_filter.2 ⟨hW, fun _x hx _y hy hxy => hinj hx hy hxy⟩)

private theorem evalNeg_le_iff {n r l : ℕ} {μ : Finset (Fin n) → ℝ} {c : Coloring n r} {a : ℝ} :
    evalNeg l μ c ≤ a ↔ ∀ W ∈ smallSets n l, Set.InjOn c (W : Set (Fin n)) → μ W ≤ a := by
  rw [evalNeg, Finset.sup'_le_iff]
  constructor
  · intro h W hW hinj
    exact h W (Finset.mem_filter.2 ⟨hW, fun _x hx _y hy hxy => hinj hx hy hxy⟩)
  · intro h W hW
    obtain ⟨hWs, hWi⟩ := Finset.mem_filter.1 hW
    exact h W hWs fun _x hx _y hy hxy => hWi _ hx _ hy hxy

/-- Strictly maximal sets of `μ` in `smallSets n l`: sets whose value strictly exceeds all
proper subsets. -/
private noncomputable def strictMax (n l : ℕ) (μ : Finset (Fin n) → ℝ) :
    Finset (Finset (Fin n)) :=
  @Finset.filter _ (fun W : Finset (Fin n) => ∀ U : Finset (Fin n), U ⊂ W → μ U < μ W)
    (Classical.decPred _) (smallSets n l)

private theorem mem_strictMax {n l : ℕ} {μ : Finset (Fin n) → ℝ} {W : Finset (Fin n)} :
    W ∈ strictMax n l μ ↔ W ∈ smallSets n l ∧ ∀ U ⊂ W, μ U < μ W :=
  @Finset.mem_filter (Finset (Fin n))
    (fun W : Finset (Fin n) => ∀ U : Finset (Fin n), U ⊂ W → μ U < μ W)
    (Classical.decPred _) (smallSets n l) W

/-- Every `(p, l)`-closed approximator (`p ≥ 2`) has at most `(l + 1) * sunflowerBound p l`
strictly maximal sets. -/
private theorem card_strictMax_le {n p l : ℕ} (hp : 2 ≤ p) {μ : Finset (Fin n) → ℝ}
    (hclosed : IsClosedApprox n p l μ) :
    (strictMax n l μ).card ≤ (l + 1) * sunflowerBound p l := by
  classical
  have hlevel : ∀ j ≤ l, ((strictMax n l μ).filter fun W => W.card = j).card ≤
      sunflowerBound p j := by
    intro j hj
    by_contra hgt
    push Not at hgt
    have hsf := containsSunflower_of_forall_card_le p j
      ((strictMax n l μ).filter fun W => W.card = j)
      (fun s hs => le_of_eq (Finset.mem_filter.1 hs).2) hgt
    obtain ⟨S, hSsub, hScard, K, hSK⟩ := hsf
    -- Since `p ≥ 2` and all petals have size `j`, the core `K` is a strict subset of every petal.
    have htwo : ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ := Finset.one_lt_card.1 (by omega)
    obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := htwo
    have hKeq : s₁ ∩ s₂ = K := hSK.2 hs₁ hs₂ hne
    have hKlt : K.card < j := by
      have hs₁j : s₁.card = j := (Finset.mem_filter.1 (hSsub hs₁)).2
      have hs₂j : s₂.card = j := (Finset.mem_filter.1 (hSsub hs₂)).2
      have hsub1 : K ⊆ s₁ := hSK.1 s₁ hs₁
      have hssub : K ⊂ s₁ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hsub1, fun heq => hne ?_⟩
        have hs1sub2 : s₁ ⊆ s₂ := by
          rw [← heq, ← hKeq]; exact Finset.inter_subset_right
        exact Finset.eq_of_subset_of_card_le hs1sub2 (by omega)
      have := Finset.card_lt_card hssub
      omega
    have hKsmall : K ∈ smallSets n l := Finset.mem_filter.2 ⟨Finset.mem_univ K, by omega⟩
    have hSsmall : S ⊆ smallSets n l := fun s hs =>
      (mem_strictMax.1 (Finset.mem_filter.1 (hSsub hs)).1).1
    obtain ⟨s, hsS, hle⟩ := hclosed.2 S K hSsmall hScard hKsmall hSK.1
      (hSK.2.imp fun _ _ h => h.subset)
    have hsj : s.card = j := (Finset.mem_filter.1 (hSsub hsS)).2
    have hKssub : K ⊂ s := Finset.ssubset_iff_subset_ne.2
      ⟨hSK.1 s hsS, fun heq => by rw [heq, hsj] at hKlt; omega⟩
    have hstrict := (mem_strictMax.1 (Finset.mem_filter.1 (hSsub hsS)).1).2 K hKssub
    linarith
  have hcov : strictMax n l μ ⊆ (Finset.range (l + 1)).biUnion
      fun j => (strictMax n l μ).filter fun W => W.card = j := by
    intro W hW
    have hWle : W.card ≤ l := (Finset.mem_filter.1 (mem_strictMax.1 hW).1).2
    exact Finset.mem_biUnion.2 ⟨W.card, Finset.mem_range.2 (by omega),
      Finset.mem_filter.2 ⟨hW, rfl⟩⟩
  have hsf_mono : ∀ j ≤ l, sunflowerBound p j ≤ sunflowerBound p l := fun j hj => by
    simp only [sunflowerBound]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hj) (Nat.factorial_le hj)
  calc (strictMax n l μ).card
      ≤ ∑ j ∈ Finset.range (l + 1), ((strictMax n l μ).filter fun W => W.card = j).card :=
        (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range (l + 1), sunflowerBound p l :=
        Finset.sum_le_sum fun j hj => (hlevel j (by simp at hj; omega)).trans
          (hsf_mono j (by simp at hj; omega))
    _ = (l + 1) * sunflowerBound p l := by simp

/-- Closure of a monotone approximator `μ₀` in at most `|smallSets n l| ^ 2` plucking steps,
returning a `(p, l)`-closed approximator `μ ≥ μ₀` together with the exception set of colorings
where `evalNeg l μ c > evalNeg l μ₀ c`. -/
private theorem exists_closed_of_monotone {n r p l : ℕ} (hp : 2 ≤ p)
    (μ₀ : Finset (Fin n) → ℝ)
    (hmono₀ : ∀ A ∈ smallSets n l, ∀ B ∈ smallSets n l, A ⊆ B → μ₀ A ≤ μ₀ B) :
    ∃ (μ : Finset (Fin n) → ℝ) (bad : Finset (Coloring n r)),
      IsClosedApprox n p l μ ∧
      (∀ W ∈ smallSets n l, μ₀ W ≤ μ W) ∧
      bad.card ≤ (n + 1) ^ (2 * l) * Negative.pluckErrorCap n r p l ∧
      ∀ c : Coloring n r, c ∉ bad → evalNeg l μ c ≤ evalNeg l μ₀ c := by
  classical
  set V₀ : Finset ℝ := (smallSets n l).image μ₀
  let pot (μ : Finset (Fin n) → ℝ) : ℕ :=
    ∑ W ∈ smallSets n l, (V₀.filter fun v => μ W < v).card
  have hstep : ∀ (k : ℕ) (μ : Finset (Fin n) → ℝ),
      pot μ ≤ k →
      (∀ W ∈ smallSets n l, μ W ∈ V₀) →
      (∀ A ∈ smallSets n l, ∀ B ∈ smallSets n l, A ⊆ B → μ A ≤ μ B) →
      ∃ (μ' : Finset (Fin n) → ℝ) (bad : Finset (Coloring n r)),
        IsClosedApprox n p l μ' ∧
        (∀ W ∈ smallSets n l, μ W ≤ μ' W) ∧
        bad.card ≤ k * Negative.pluckErrorCap n r p l ∧
        ∀ c : Coloring n r, c ∉ bad → evalNeg l μ' c ≤ evalNeg l μ c := by
    intro k
    induction k with
    | zero =>
      intro μ hpot hval hmono
      refine ⟨μ, ∅, ⟨hmono, ?_⟩, fun _ _ => le_rfl, by simp, fun _ _ => le_rfl⟩
      intro S K hSsub hScard hKsmall _ _
      -- Since `pot μ = 0`, `μ K` is already maximal in `V₀`, so `μ s ≤ μ K` for every `s ∈ S`!
      have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨s, hsS⟩ := hSne
      refine ⟨s, hsS, ?_⟩
      by_contra hlt
      push Not at hlt
      have hsV : μ s ∈ V₀ := hval s (hSsub hsS)
      have hpos : 0 < (V₀.filter fun v => μ K < v).card :=
        Finset.card_pos.2 ⟨μ s, Finset.mem_filter.2 ⟨hsV, hlt⟩⟩
      have hle := Finset.single_le_sum (f := fun W => (V₀.filter fun v => μ W < v).card)
        (fun _ _ => Nat.zero_le _) hKsmall
      have hpot0 : (∑ W ∈ smallSets n l, (V₀.filter fun v => μ W < v).card) ≤ 0 := hpot
      omega
    | succ k ih =>
      intro μ hpot hval hmono
      by_cases hcl : IsClosedApprox n p l μ
      · exact ⟨μ, ∅, hcl, fun _ _ => le_rfl, by simp, fun _ _ => le_rfl⟩
      · have hnot : ¬ ∀ (S : Finset (Finset (Fin n))) (K : Finset (Fin n)),
            S ⊆ smallSets n l → S.card = p → K ∈ smallSets n l →
            (∀ s ∈ S, K ⊆ s) → (S : Set (Finset (Fin n))).Pairwise (fun a b => a ∩ b ⊆ K) →
            ∃ s ∈ S, μ s ≤ μ K := fun h => hcl ⟨hmono, h⟩
        push Not at hnot
        obtain ⟨S, K, hSsub, hScard, hKsmall, hKsub, hSpair, hSgt⟩ := hnot
        have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
        obtain ⟨s_min, hsminS, hmin⟩ := Finset.exists_min_image S μ hSne
        set m : ℝ := μ s_min
        have hmV : m ∈ V₀ := hval s_min (hSsub hsminS)
        have hKlt : μ K < m := hSgt s_min hsminS
        let μ₁ : Finset (Fin n) → ℝ := fun W => if K ⊆ W then max (μ W) m else μ W
        have hμ₁_ge : ∀ W, μ W ≤ μ₁ W := fun W => by
          dsimp only [μ₁]; split_ifs
          · exact le_max_left _ _
          · exact le_rfl
        have hμ₁_val : ∀ W ∈ smallSets n l, μ₁ W ∈ V₀ := fun W hW => by
          dsimp only [μ₁]
          split_ifs
          · rcases max_choice (μ W) m with h | h <;> rw [h]
            · exact hval W hW
            · exact hmV
          · exact hval W hW
        have hμ₁_mono : ∀ A ∈ smallSets n l, ∀ B ∈ smallSets n l, A ⊆ B → μ₁ A ≤ μ₁ B := by
          intro A hA B hB hAB
          dsimp only [μ₁]
          split_ifs with hKA hKB hKB
          · exact max_le_max (hmono A hA B hB hAB) le_rfl
          · exact absurd (hKA.trans hAB) hKB
          · exact (hmono A hA B hB hAB).trans (le_max_left _ _)
          · exact hmono A hA B hB hAB
        have hpot_lt : pot μ₁ < pot μ := by
          refine Finset.sum_lt_sum (fun W hW => ?_) ⟨K, hKsmall, ?_⟩
          · exact Finset.card_le_card fun v hv => Finset.mem_filter.2
              ⟨(Finset.mem_filter.1 hv).1, lt_of_le_of_lt (hμ₁_ge W) (Finset.mem_filter.1 hv).2⟩
          · refine Finset.card_lt_card (Finset.ssubset_iff_of_subset
              (fun v hv => Finset.mem_filter.2
                ⟨(Finset.mem_filter.1 hv).1,
                  lt_of_le_of_lt (hμ₁_ge K) (Finset.mem_filter.1 hv).2⟩) |>.2 ?_)
            refine ⟨m, Finset.mem_filter.2 ⟨hmV, hKlt⟩, ?_⟩
            simp only [Finset.mem_filter, not_and, not_lt]
            intro _
            simp [μ₁]
        obtain ⟨μ', bad_rest, hcl', hge', hbad_rest, heval_rest⟩ :=
          ih μ₁ (by omega) hμ₁_val hμ₁_mono
        let bad_step : Finset (Coloring n r) := Negative.sunflowerBad r S K
        have hbad_step_card : bad_step.card ≤ Negative.pluckErrorCap n r p l :=
          Negative.card_sunflowerBad_le hScard hSpair fun s hs => (Finset.mem_filter.1 (hSsub hs)).2
        have hstep_ok : ∀ c : Coloring n r, c ∉ bad_step → evalNeg l μ₁ c ≤ evalNeg l μ c := by
          intro c hc
          rw [evalNeg_le_iff]
          intro W hWsmall hWinj
          dsimp only [μ₁]
          split_ifs with hKW
          · rw [max_le_iff]
            refine ⟨le_evalNeg hWsmall hWinj, ?_⟩
            have hKinj : Set.InjOn c (K : Set (Fin n)) := hWinj.mono hKW
            have hex : ∃ s ∈ S, Set.InjOn c s := by
              by_contra hall
              push Not at hall
              exact hc (Finset.mem_filter.2 ⟨Finset.mem_univ c, hKinj, hall⟩)
            obtain ⟨s, hsS, hsinj⟩ := hex
            exact (hmin s hsS).trans (le_evalNeg (hSsub hsS) hsinj)
          · exact le_evalNeg hWsmall hWinj
        refine ⟨μ', bad_step ∪ bad_rest, hcl', fun W hW => (hμ₁_ge W).trans (hge' W hW), ?_,
          fun c hc => ?_⟩
        · calc (bad_step ∪ bad_rest).card
              ≤ bad_step.card + bad_rest.card := Finset.card_union_le _ _
            _ ≤ Negative.pluckErrorCap n r p l + k * Negative.pluckErrorCap n r p l :=
                Nat.add_le_add hbad_step_card hbad_rest
            _ = (k + 1) * Negative.pluckErrorCap n r p l := by ring
        · exact (heval_rest c (fun h => hc (Finset.mem_union_right _ h))).trans
            (hstep_ok c (fun h => hc (Finset.mem_union_left _ h)))
  have hpot₀ : pot μ₀ ≤ (n + 1) ^ (2 * l) := by
    have hV₀card : V₀.card ≤ (smallSets n l).card := Finset.card_image_le
    calc pot μ₀ ≤ ∑ _W ∈ smallSets n l, V₀.card :=
          Finset.sum_le_sum fun _ _ => Finset.card_filter_le _ _
      _ = (smallSets n l).card * V₀.card := by simp
      _ ≤ (smallSets n l).card * (smallSets n l).card := Nat.mul_le_mul_left _ hV₀card
      _ ≤ (n + 1) ^ l * (n + 1) ^ l :=
          Nat.mul_le_mul (card_smallSets_le n l) (card_smallSets_le n l)
      _ = (n + 1) ^ (2 * l) := by rw [← pow_add, two_mul]
  exact hstep ((n + 1) ^ (2 * l)) μ₀ hpot₀ (fun W hW => Finset.mem_image_of_mem _ hW) hmono₀

/-- Positive error bound for a binary monotone gate applied to two `(p, l)`-closed approximators
`μ₁, μ₂`. -/
private theorem binary_gate_pos_errors {n k p l : ℕ} (hp : 2 ≤ p) (hk : l + 1 ≤ k)
    (f : ℝ → ℝ → ℝ) (hmono : ∀ ⦃a₁ a₂ b₁ b₂ : ℝ⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → f a₁ b₁ ≤ f a₂ b₂)
    {μ₁ μ₂ : Finset (Fin n) → ℝ}
    (hcl₁ : IsClosedApprox n p l μ₁) (hcl₂ : IsClosedApprox n p l μ₂) :
    ∃ badPos : Finset (CliqueSet n k),
      badPos.card ≤ ((l + 1) * sunflowerBound p l) ^ 2 * (n - (l + 1)).choose (k - (l + 1)) ∧
      ∀ C : CliqueSet n k, C ∉ badPos →
        f (evalPos l μ₁ C) (evalPos l μ₂ C) ≤ evalPos l (fun W => f (μ₁ W) (μ₂ W)) C := by
  classical
  let badPos : Finset (CliqueSet n k) :=
    ((strictMax n l μ₁ ×ˢ strictMax n l μ₂).filter fun ab => l < (ab.1 ∪ ab.2).card).biUnion
      fun ab => Positive.superCliques n k (ab.1 ∪ ab.2)
  have hsuper_le : ∀ W : Finset (Fin n), l < W.card →
      (Positive.superCliques n k W).card ≤ (n - (l + 1)).choose (k - (l + 1)) := by
    intro W hW
    obtain ⟨T, hTW, hTcard⟩ := Finset.exists_subset_card_eq (show l + 1 ≤ W.card by omega)
    calc (Positive.superCliques n k W).card ≤ (Positive.superCliques n k T).card :=
          Finset.card_le_card fun C hC =>
            Positive.mem_superCliques.2 (hTW.trans (Positive.mem_superCliques.1 hC))
      _ = (n - (l + 1)).choose (k - (l + 1)) := by
          rw [Positive.card_superCliques (by omega), hTcard]
  have hcard : badPos.card ≤
      ((l + 1) * sunflowerBound p l) ^ 2 * (n - (l + 1)).choose (k - (l + 1)) := by
    calc badPos.card
        ≤ ∑ ab ∈ (strictMax n l μ₁ ×ˢ strictMax n l μ₂).filter fun ab => l < (ab.1 ∪ ab.2).card,
            (Positive.superCliques n k (ab.1 ∪ ab.2)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ab ∈ strictMax n l μ₁ ×ˢ strictMax n l μ₂,
            (n - (l + 1)).choose (k - (l + 1)) :=
          (Finset.sum_le_sum fun ab hab => hsuper_le _ (Finset.mem_filter.1 hab).2).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              Nat.zero_le _)
      _ = (strictMax n l μ₁).card * (strictMax n l μ₂).card *
            (n - (l + 1)).choose (k - (l + 1)) := by
          rw [Finset.sum_const, Finset.card_product, smul_eq_mul]
      _ ≤ ((l + 1) * sunflowerBound p l) ^ 2 * (n - (l + 1)).choose (k - (l + 1)) := by
          rw [pow_two]
          exact Nat.mul_le_mul_right _
            (Nat.mul_le_mul (card_strictMax_le hp hcl₁) (card_strictMax_le hp hcl₂))
  refine ⟨badPos, hcard, fun C hC => ?_⟩
  -- Find minimal-cardinality maximizers `W₁ ∈ strictMax μ₁` and `W₂ ∈ strictMax μ₂` inside `C.1`.
  have find_min_max : ∀ (μ : Finset (Fin n) → ℝ),
      ∃ W ∈ strictMax n l μ, W ⊆ C.1 ∧ μ W = evalPos l μ C := by
    intro μ
    let dom := (smallSets n l).filter fun W => W ⊆ C.1
    have hdom_ne : dom.Nonempty :=
      ⟨∅, Finset.mem_filter.2 ⟨empty_mem_smallSets n l, Finset.empty_subset _⟩⟩
    let att := dom.filter fun W => μ W = evalPos l μ C
    obtain ⟨W₀, hW₀dom, hW₀eq⟩ := Finset.exists_mem_eq_sup' hdom_ne μ
    have hatt_ne : att.Nonempty := ⟨W₀, Finset.mem_filter.2 ⟨hW₀dom, hW₀eq.symm⟩⟩
    obtain ⟨W, hWatt, hWmin⟩ := Finset.exists_min_image att Finset.card hatt_ne
    have hWdom := (Finset.mem_filter.1 hWatt).1
    have hWeq := (Finset.mem_filter.1 hWatt).2
    have hWsmall := (Finset.mem_filter.1 hWdom).1
    have hWsub := (Finset.mem_filter.1 hWdom).2
    refine ⟨W, mem_strictMax.2 ⟨hWsmall, fun U hUW => ?_⟩, hWsub, hWeq⟩
    have hUcard : U.card < W.card := Finset.card_lt_card hUW
    have hUsmall : U ∈ smallSets n l := Finset.mem_filter.2
      ⟨Finset.mem_univ U, le_trans hUcard.le (Finset.mem_filter.1 hWsmall).2⟩
    have hUdom : U ∈ dom := Finset.mem_filter.2 ⟨hUsmall, hUW.subset.trans hWsub⟩
    have hUle : μ U ≤ evalPos l μ C := Finset.le_sup' μ hUdom
    by_contra hge
    push Not at hge
    have hUeq : μ U = evalPos l μ C := le_antisymm hUle (hWeq ▸ hge)
    have hUatt : U ∈ att := Finset.mem_filter.2 ⟨hUdom, hUeq⟩
    have := hWmin U hUatt
    omega
  obtain ⟨W₁, hW₁max, hW₁sub, hW₁eq⟩ := find_min_max μ₁
  obtain ⟨W₂, hW₂max, hW₂sub, hW₂eq⟩ := find_min_max μ₂
  have hunion_le : (W₁ ∪ W₂).card ≤ l := by
    by_contra hgt
    push Not at hgt
    exact hC (Finset.mem_biUnion.2 ⟨(W₁, W₂),
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hW₁max, hW₂max⟩, hgt⟩,
      Positive.mem_superCliques.2 (Finset.union_subset hW₁sub hW₂sub)⟩)
  have hunion_mem : W₁ ∪ W₂ ∈ (smallSets n l).filter fun W => W ⊆ C.1 :=
    Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hunion_le⟩,
      Finset.union_subset hW₁sub hW₂sub⟩
  have h1 : μ₁ W₁ ≤ μ₁ (W₁ ∪ W₂) :=
    hcl₁.1 W₁ (mem_strictMax.1 hW₁max).1 (W₁ ∪ W₂) (Finset.mem_filter.1 hunion_mem).1
      Finset.subset_union_left
  have h2 : μ₂ W₂ ≤ μ₂ (W₁ ∪ W₂) :=
    hcl₂.1 W₂ (mem_strictMax.1 hW₂max).1 (W₁ ∪ W₂) (Finset.mem_filter.1 hunion_mem).1
      Finset.subset_union_right
  rw [← hW₁eq, ← hW₂eq]
  exact (hmono h1 h2).trans (Finset.le_sup' (fun W => f (μ₁ W) (μ₂ W)) hunion_mem)

/-- Approximating every wire `0 .. m - 1` of a `MonotoneRealCircuit` simultaneously, accumulating
total positive and negative error budgets linearly in the number of wires. -/
private theorem approx_monotoneRealCircuit {n k r p l : ℕ} (hp : 2 ≤ p) (hl : 2 ≤ l)
    (hk : l + 1 ≤ k) (C : MonotoneRealCircuit (edgeCount n)) :
    ∀ (m : ℕ) (hm : m ≤ C.size),
      ∃ (μs : Fin m → Finset (Fin n) → ℝ)
        (badPos : Finset (CliqueSet n k))
        (badNeg : Finset (Coloring n r)),
        (∀ i : Fin m, IsClosedApprox n p l (μs i)) ∧
        badPos.card ≤ m * (((l + 1) * sunflowerBound p l) ^ 2 *
          (n - (l + 1)).choose (k - (l + 1))) ∧
        badNeg.card ≤ m * ((n + 1) ^ (2 * l) * Negative.pluckErrorCap n r p l) ∧
        (∀ (i : Fin m) (cl : CliqueSet n k), cl ∉ badPos →
          C.evalWire (ofFinset cl.1) ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ ≤
            evalPos l (μs i) cl) ∧
        (∀ (i : Fin m) (col : Coloring n r), col ∉ badNeg →
          evalNeg l (μs i) col ≤
            C.evalWire (ofColoring col) ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) := by
  classical
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨fun i => Fin.elim0 i, ∅, ∅, fun i => Fin.elim0 i, by simp, by simp,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro hm
    obtain ⟨μs_prev, badP_prev, badN_prev, hcl_prev, hcardP_prev, hcardN_prev, hpos_prev,
        hneg_prev⟩ :=
      ih (Nat.le_of_succ_le hm)
    let km : Fin C.size := ⟨m, hm⟩
    -- Build the closed approximator `μ_new` and gate exception sets `(gateP, gateN)` for wire `m`.
    obtain ⟨μ_new, gateP, gateN, hcl_new, hcardP_new, hcardN_new, hpos_new, hneg_new⟩ :
        ∃ (μ_new : Finset (Fin n) → ℝ)
          (gateP : Finset (CliqueSet n k))
          (gateN : Finset (Coloring n r)),
          IsClosedApprox n p l μ_new ∧
          gateP.card ≤ ((l + 1) * sunflowerBound p l) ^ 2 *
            (n - (l + 1)).choose (k - (l + 1)) ∧
          gateN.card ≤ (n + 1) ^ (2 * l) * Negative.pluckErrorCap n r p l ∧
          (∀ cl : CliqueSet n k, cl ∉ badP_prev → cl ∉ gateP →
            C.evalWire (ofFinset cl.1) km ≤ evalPos l μ_new cl) ∧
          (∀ col : Coloring n r, col ∉ badN_prev → col ∉ gateN →
            evalNeg l μ_new col ≤ C.evalWire (ofColoring col) km) := by
      cases hgate : C.gates km with
      | input j =>
        let E : Finset (Fin n) := ((edgeEquiv n).symm j).1.toFinset
        have hEcard : E.card = 2 := by
          dsimp only [E]
          rcases (edgeEquiv n).symm j with ⟨z, hz⟩
          induction z using Sym2.ind with
          | _ u v =>
            have huv : u ≠ v := by simpa using hz
            rw [Sym2.toFinset_mk_eq, Finset.card_pair huv]
        let μ_in : Finset (Fin n) → ℝ := fun W => if E ⊆ W then 1 else 0
        have hcl_in : IsClosedApprox n p l μ_in := by
          refine ⟨fun A _ B _ hAB => ?_, fun S K _ hScard _ _ hSpair => ?_⟩
          · dsimp only [μ_in]
            split_ifs with hA hB hB
            · exact le_rfl
            · exact absurd (hA.trans hAB) hB
            · norm_num
            · exact le_rfl
          · by_cases hEK : E ⊆ K
            · obtain ⟨s, hs⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
              refine ⟨s, hs, ?_⟩
              dsimp only [μ_in]
              rw [ite_eq_left hEK]
              split_ifs <;> norm_num
            · obtain ⟨v, hvE, hvK⟩ := Finset.not_subset.1 hEK
              -- At most one petal of `S` can contain `v ∉ K`.
              have hle1 : (S.filter fun s => v ∈ s).card ≤ 1 := by
                refine Finset.card_le_one.2 fun s₁ hs₁ s₂ hs₂ => ?_
                by_contra hne
                have hv_int : v ∈ s₁ ∩ s₂ := Finset.mem_inter.2
                  ⟨(Finset.mem_filter.1 hs₁).2, (Finset.mem_filter.1 hs₂).2⟩
                exact hvK
                  (hSpair (Finset.mem_filter.1 hs₁).1 (Finset.mem_filter.1 hs₂).1 hne hv_int)
              have hdiff_ne : (S \ S.filter fun s => v ∈ s).Nonempty := by
                rw [← Finset.card_pos]
                have := Finset.le_card_sdiff (S.filter fun s => v ∈ s) S
                omega
              obtain ⟨s, hs⟩ := hdiff_ne
              have hsS := (Finset.mem_sdiff.1 hs).1
              have hv_nots : v ∉ s := fun h =>
                (Finset.mem_sdiff.1 hs).2 (Finset.mem_filter.2 ⟨hsS, h⟩)
              have hnotEs : ¬ E ⊆ s := fun h => hv_nots (h hvE)
              refine ⟨s, hsS, ?_⟩
              simp [μ_in, hnotEs, hEK]
        refine ⟨μ_in, ∅, ∅, hcl_in, Nat.zero_le _, Nat.zero_le _, fun cl _ _ => ?_,
          fun col _ _ => ?_⟩
        · rw [C.evalWire_input _ _ hgate]
          by_cases hEcl : E ⊆ cl.1
          · have hEsmall : E ∈ smallSets n l :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
            have hle := le_evalPos (μ := μ_in) (C := cl) hEsmall hEcl
            simp only [μ_in, Finset.Subset.refl, ↓reduceIte] at hle
            split_ifs <;> linarith
          · have hof : ofFinset cl.1 j = false := by
              simp only [ofFinset, decide_eq_false_iff_not]; exact hEcl
            rw [hof]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hle := le_evalPos (μ := μ_in) (C := cl) (empty_mem_smallSets n l)
              (Finset.empty_subset _)
            dsimp only [μ_in] at hle
            split_ifs at hle <;> linarith
        · rw [C.evalWire_input _ _ hgate, evalNeg_le_iff]
          intro W _ hWinj
          dsimp only [μ_in]
          by_cases hEW : E ⊆ W
          · have hEinj : Set.InjOn col (E : Set (Fin n)) := hWinj.mono hEW
            have hof : ofColoring col j = true := by
              simp only [ofColoring, decide_eq_true_iff]
              exact fun u hu v hv hcol => hEinj hu hv hcol
            simp [hEW, hof]
          · simp only [hEW, ↓reduceIte]
            split_ifs <;> norm_num
      | const c =>
        let μ_c : Finset (Fin n) → ℝ := fun _ => c
        have hcl_c : IsClosedApprox n p l μ_c :=
          ⟨fun _ _ _ _ _ => le_rfl, fun S _ _ hScard _ _ _ =>
            let ⟨s, hs⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
            ⟨s, hs, le_rfl⟩⟩
        refine ⟨μ_c, ∅, ∅, hcl_c, Nat.zero_le _, Nat.zero_le _, fun cl _ _ => ?_, fun col _ _ => ?_⟩
        · rw [C.evalWire_const _ _ hgate]
          exact le_evalPos (μ := μ_c) (C := cl) (empty_mem_smallSets n l) (Finset.empty_subset _)
        · rw [C.evalWire_const _ _ hgate, evalNeg_le_iff]
          intro _ _ _; exact le_rfl
      | binary f hmono i₁ i₂ =>
        let μ₀ : Finset (Fin n) → ℝ := fun W => f (μs_prev i₁ W) (μs_prev i₂ W)
        have hmono₀ : ∀ A ∈ smallSets n l, ∀ B ∈ smallSets n l, A ⊆ B → μ₀ A ≤ μ₀ B :=
          fun A hA B hB hAB =>
            hmono ((hcl_prev i₁).1 A hA B hB hAB) ((hcl_prev i₂).1 A hA B hB hAB)
        obtain ⟨μ_cl, gateN, hcl_new, hge_cl, hcardN_new, hneg_cl⟩ :=
          exists_closed_of_monotone (r := r) hp μ₀ hmono₀
        obtain ⟨gateP, hcardP_new, hpos_gate⟩ :=
          binary_gate_pos_errors (k := k) hp hk f hmono (hcl_prev i₁) (hcl_prev i₂)
        refine ⟨μ_cl, gateP, gateN, hcl_new, hcardP_new, hcardN_new, fun cl hclP hclG => ?_,
          fun col hcolN hcolG => ?_⟩
        · rw [C.evalWire_binary _ _ hgate]
          have h1 := hpos_prev i₁ cl hclP
          have h2 := hpos_prev i₂ cl hclP
          have h3 := hpos_gate cl hclG
          have h4 : evalPos l μ₀ cl ≤ evalPos l μ_cl cl := by
            rw [evalPos_le_iff]
            intro W hWs hWsub
            exact (hge_cl W hWs).trans (le_evalPos hWs hWsub)
          exact ((hmono h1 h2).trans h3).trans h4
        · rw [C.evalWire_binary _ _ hgate]
          have h1 := hneg_prev i₁ col hcolN
          have h2 := hneg_prev i₂ col hcolN
          have h3 := hneg_cl col hcolG
          have h4 : evalNeg l μ₀ col ≤
              f (evalNeg l (μs_prev i₁) col) (evalNeg l (μs_prev i₂) col) := by
            rw [evalNeg_le_iff]
            intro W hWs hWi
            exact hmono (le_evalNeg hWs hWi) (le_evalNeg hWs hWi)
          exact (h3.trans h4).trans (hmono h1 h2)
    refine ⟨fun i => if h : i.val < m then μs_prev ⟨i.val, h⟩ else μ_new,
      badP_prev ∪ gateP, badN_prev ∪ gateN, fun i => ?_, ?_, ?_, fun i cl hcl => ?_,
      fun i col hcol => ?_⟩
    · dsimp only; split_ifs with h
      · exact hcl_prev ⟨i.val, h⟩
      · exact hcl_new
    · calc (badP_prev ∪ gateP).card ≤ badP_prev.card + gateP.card := Finset.card_union_le _ _
        _ ≤ m * _ + _ := Nat.add_le_add hcardP_prev hcardP_new
        _ = (m + 1) * _ := by ring
    · calc (badN_prev ∪ gateN).card ≤ badN_prev.card + gateN.card := Finset.card_union_le _ _
        _ ≤ m * _ + _ := Nat.add_le_add hcardN_prev hcardN_new
        _ = (m + 1) * _ := by ring
    · dsimp only; split_ifs with h
      · exact hpos_prev ⟨i.val, h⟩ cl (fun hx => hcl (Finset.mem_union_left _ hx))
      · have hi : i.val = m := by omega
        have hfin : (⟨i.val, lt_of_lt_of_le i.isLt hm⟩ : Fin C.size) = km := Fin.ext hi
        rw [hfin]
        exact hpos_new cl (fun hx => hcl (Finset.mem_union_left _ hx))
          (fun hx => hcl (Finset.mem_union_right _ hx))
    · dsimp only; split_ifs with h
      · exact hneg_prev ⟨i.val, h⟩ col (fun hx => hcol (Finset.mem_union_left _ hx))
      · have hi : i.val = m := by omega
        have hfin : (⟨i.val, lt_of_lt_of_le i.isLt hm⟩ : Fin C.size) = km := Fin.ext hi
        rw [hfin]
        exact hneg_new col (fun hx => hcol (Finset.mem_union_left _ hx))
          (fun hx => hcol (Finset.mem_union_right _ hx))

/-- Parametric monotone real circuit lower bound: if the circuit size is strictly below both
positive and negative error budgets, no monotone real circuit of size `≤ s` separates `k`-cliques
from `r`-colorable graphs. -/
theorem monotoneRealCircuit_clique_lb_parametric {n k r p l : ℕ}
    (hn : 0 < n) (hp : 2 ≤ p) (hl : 2 ≤ l) (hk : l + 1 ≤ k) (hr : 2 * l ^ 2 ≤ r)
    {C : MonotoneRealCircuit (edgeCount n)}
    (hsep : RealSeparates n k r C.eval)
    (hpos : C.size * (((l + 1) * sunflowerBound p l) ^ 2 *
      (n - (l + 1)).choose (k - (l + 1))) < n.choose k)
    (hneg : 2 * (C.size * ((n + 1) ^ (2 * l) * Negative.pluckErrorCap n r p l)) < r ^ n) :
    False := by
  classical
  obtain ⟨μs, badPos, badNeg, -, hcardP, hcardN, hpos_ok, hneg_ok⟩ :=
    approx_monotoneRealCircuit (k := k) (r := r) hp hl hk C C.size le_rfl
  -- Step 1: pick a `k`-clique `cl₀ ∉ badPos`.
  have hcl_card : (Finset.univ : Finset (CliqueSet n k)).card = n.choose k := by
    rw [Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  have hgoodP : (Finset.univ \ badPos).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.le_card_sdiff badPos (Finset.univ : Finset (CliqueSet n k))
    omega
  obtain ⟨cl₀, hcl₀⟩ := hgoodP
  have hcl₀_notbad : cl₀ ∉ badPos := (Finset.mem_sdiff.1 hcl₀).2
  have hcl₀_card : cl₀.1.card = k := (Finset.mem_powersetCard.1 cl₀.2).2
  have hge1 : 1 ≤ evalPos l (μs C.out) cl₀ :=
    (hsep.1 (ofFinset cl₀.1) (clique_ofFinset hcl₀_card)).trans (hpos_ok C.out cl₀ hcl₀_notbad)
  -- Extract a witness set `W₀ ∈ smallSets n l` with `1 ≤ μs C.out W₀`.
  obtain ⟨W₀, hW₀mem, hW₀eq⟩ := Finset.exists_mem_eq_sup'
    (s := (smallSets n l).filter fun W => W ⊆ cl₀.1)
    ⟨∅, Finset.mem_filter.2 ⟨empty_mem_smallSets n l, Finset.empty_subset _⟩⟩ (μs C.out)
  have hW₀small : W₀ ∈ smallSets n l := (Finset.mem_filter.1 hW₀mem).1
  have hW₀le : W₀.card ≤ l := (Finset.mem_filter.1 hW₀small).2
  have hμW₀ : 1 ≤ μs C.out W₀ := by
    rw [evalPos] at hge1; linarith
  -- Step 2: at least `r^n / 2` colorings are injective on `W₀`.
  have hhalf := Negative.half_le_card_acceptedColorings (n := n) (r := r) (w := l) hn hr
    (F := {W₀}) (fun s hs => (Finset.mem_singleton.1 hs) ▸ hW₀le) (Finset.singleton_nonempty W₀)
  have hgoodN : (Negative.acceptedColorings r {W₀} \ badNeg).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.le_card_sdiff badNeg (Negative.acceptedColorings r {W₀})
    omega
  obtain ⟨col₀, hcol₀⟩ := hgoodN
  have hcol₀_acc := (Finset.mem_sdiff.1 hcol₀).1
  have hcol₀_notbad := (Finset.mem_sdiff.1 hcol₀).2
  have hcol₀_inj : Set.InjOn col₀ W₀ := by
    have hacc := (Finset.mem_filter.1 hcol₀_acc).2
    obtain ⟨s, hs, hcont⟩ := hacc
    rw [Finset.mem_singleton.1 hs] at hcont
    exact contains_ofColoring_iff.1 hcont
  have hneg1 : 1 ≤ evalNeg l (μs C.out) col₀ :=
    hμW₀.trans (le_evalNeg hW₀small hcol₀_inj)
  have hneg2 : evalNeg l (μs C.out) col₀ ≤ C.eval (ofColoring col₀) :=
    hneg_ok C.out col₀ hcol₀_notbad
  have hneg3 : C.eval (ofColoring col₀) ≤ 0 :=
    hsep.2 (ofColoring col₀) (colorable_graph_ofColoring col₀)
  linarith

/-! ### Explicit Exponential Lower Bound -/

/-- Exact binomial ratio inequality:
`((n - t).choose (k - t)) * (n - t) ^ t ≤ n.choose k * k ^ t` when `t ≤ k ≤ n`. -/
private theorem choose_sub_mul_pow_le {n k : ℕ} :
    ∀ t : ℕ, t ≤ k → k ≤ n →
      (n - t).choose (k - t) * (n - t + 1) ^ t ≤ n.choose k * k ^ t := by
  intro t
  induction t generalizing n k with
  | zero => intro _ _; simp
  | succ t ih =>
    intro htk hkn
    have hstep : (n - 1).choose (k - 1) * n = n.choose k * k := by
      cases n with
      | zero => omega
      | succ n' =>
        cases k with
        | zero => omega
        | succ k' =>
          simpa [Nat.succ_sub_one, mul_comm] using Nat.add_one_mul_choose_eq n' k'
    have hih := ih (n := n - 1) (k := k - 1) (by omega) (by omega)
    have hsub_n : n - 1 - t = n - (t + 1) := by omega
    have hsub_k : k - 1 - t = k - (t + 1) := by omega
    rw [hsub_n, hsub_k] at hih
    have hbase1 : n - (t + 1) + 1 ≤ n := by omega
    have hbase2 : k - 1 ≤ k := Nat.sub_le k 1
    calc (n - (t + 1)).choose (k - (t + 1)) * (n - (t + 1) + 1) ^ (t + 1)
        = (n - (t + 1)).choose (k - (t + 1)) * (n - (t + 1) + 1) ^ t * (n - (t + 1) + 1) := by
          rw [pow_succ, mul_assoc]
      _ ≤ (n - 1).choose (k - 1) * (k - 1) ^ t * n :=
          Nat.mul_le_mul hih hbase1
      _ = ((n - 1).choose (k - 1) * n) * (k - 1) ^ t := by ring
      _ = n.choose k * k * (k - 1) ^ t := by rw [hstep]
      _ ≤ n.choose k * k * k ^ t :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase2 t)
      _ = n.choose k * k ^ (t + 1) := by rw [pow_succ]; ring

/-- Explicit exponential lower bound for monotone real circuits: for `l ≥ 2`, `r = 4 * l^2`,
`k = 4 * l^2 + 1`, `p = l * (Nat.log 2 (n + 1) + 2) + 1`, and
`2 * (l + 1)^2 * p^2 * l^2 * k < n - l`, every monotone real circuit separating `k`-cliques from
`r`-colorable graphs has size strictly greater than `2 ^ l`. -/
theorem monotoneRealCircuit_clique_lb {n l : ℕ} (hl : 2 ≤ l)
    (hn : 2 * (l + 1) ^ 2 * (l * (Nat.log 2 (n + 1) + 2) + 1) ^ 2 * l ^ 2 *
      (4 * l ^ 2 + 1) + l + 1 ≤ n)
    {C : MonotoneRealCircuit (edgeCount n)}
    (hsep : RealSeparates n (4 * l ^ 2 + 1) (4 * l ^ 2) C.eval) :
    2 ^ l < C.size := by
  by_contra hle
  push Not at hle
  set r := 4 * l ^ 2
  set k := 4 * l ^ 2 + 1
  set p := l * (Nat.log 2 (n + 1) + 2) + 1
  have hp2 : 2 ≤ p := by dsimp [p]; nlinarith
  have hk_l : l + 1 ≤ k := by dsimp [k]; nlinarith
  have hr_l : 2 * l ^ 2 ≤ r := by dsimp [r]; omega
  have hkn : k ≤ n := by
    have hp1 : 1 ≤ p := by omega
    have h1 : 1 ≤ 2 * (l + 1) ^ 2 * p ^ 2 * l ^ 2 := Nat.succ_le_of_lt (by positivity)
    have h2 : k ≤ 2 * (l + 1) ^ 2 * p ^ 2 * l ^ 2 * k := Nat.le_mul_of_pos_left k h1
    omega
  have hn_pos : 0 < n := by omega
  -- Positive error budget check.
  have hpos : C.size * (((l + 1) * sunflowerBound p l) ^ 2 *
      (n - (l + 1)).choose (k - (l + 1))) < n.choose k := by
    have hchoose_pos : 0 < n.choose k := Nat.choose_pos hkn
    have hsf_le : sunflowerBound p l ≤ (p * l) ^ l := by
      simp only [sunflowerBound, mul_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le p 1) l) (Nat.factorial_le_pow l)
    have hbase : 2 * (l + 1) ^ 2 * (p * l) ^ 2 * k < n - (l + 1) + 1 := by
      have hring : 2 * (l + 1) ^ 2 * (p * l) ^ 2 * k = 2 * (l + 1) ^ 2 * p ^ 2 * l ^ 2 * k := by
        ring
      rw [hring]
      omega
    have hpow_strict :
        2 ^ l * ((l + 1) * sunflowerBound p l) ^ 2 * k ^ (l + 1) < (n - (l + 1) + 1) ^ (l + 1) := by
      have h1 : 2 ^ l * ((l + 1) * sunflowerBound p l) ^ 2 * k ^ (l + 1) ≤
          (2 * (l + 1) ^ 2 * (p * l) ^ 2 * k) ^ (l + 1) := by
        have hlp : ((l + 1) * sunflowerBound p l) ^ 2 ≤ ((l + 1) ^ 2 * (p * l) ^ 2) ^ (l + 1) := by
          calc ((l + 1) * sunflowerBound p l) ^ 2
              = (l + 1) ^ 2 * sunflowerBound p l ^ 2 := by ring
            _ ≤ (l + 1) ^ 2 * ((p * l) ^ l) ^ 2 :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsf_le 2)
            _ = (l + 1) ^ 2 * ((p * l) ^ 2) ^ l := by rw [← pow_mul, ← pow_mul, mul_comm l 2]
            _ ≤ ((l + 1) ^ 2) ^ (l + 1) * ((p * l) ^ 2) ^ (l + 1) :=
                Nat.mul_le_mul (Nat.le_self_pow (by omega) _)
                  (Nat.pow_le_pow_right (by positivity) (Nat.le_succ l))
            _ = ((l + 1) ^ 2 * (p * l) ^ 2) ^ (l + 1) := by rw [← mul_pow]
        calc 2 ^ l * ((l + 1) * sunflowerBound p l) ^ 2 * k ^ (l + 1)
            ≤ 2 ^ (l + 1) * ((l + 1) ^ 2 * (p * l) ^ 2) ^ (l + 1) * k ^ (l + 1) :=
              Nat.mul_le_mul_right _
                (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ l)) hlp)
          _ = (2 * (l + 1) ^ 2 * (p * l) ^ 2 * k) ^ (l + 1) := by
              rw [← mul_pow, ← mul_pow]; congr 1; ring
      exact h1.trans_lt (Nat.pow_lt_pow_left hbase (by omega))
    have hbin := choose_sub_mul_pow_le (l + 1) hk_l hkn
    have hmul : C.size * (((l + 1) * sunflowerBound p l) ^ 2 *
        (n - (l + 1)).choose (k - (l + 1))) * (n - (l + 1) + 1) ^ (l + 1) <
        n.choose k * (n - (l + 1) + 1) ^ (l + 1) := by
      calc C.size * (((l + 1) * sunflowerBound p l) ^ 2 *
              (n - (l + 1)).choose (k - (l + 1))) * (n - (l + 1) + 1) ^ (l + 1)
          ≤ 2 ^ l * (((l + 1) * sunflowerBound p l) ^ 2 *
              (n - (l + 1)).choose (k - (l + 1))) * (n - (l + 1) + 1) ^ (l + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)
        _ = (2 ^ l * ((l + 1) * sunflowerBound p l) ^ 2) *
              ((n - (l + 1)).choose (k - (l + 1)) * (n - (l + 1) + 1) ^ (l + 1)) := by ring
        _ ≤ (2 ^ l * ((l + 1) * sunflowerBound p l) ^ 2) * (n.choose k * k ^ (l + 1)) :=
            Nat.mul_le_mul_left _ hbin
        _ = n.choose k * (2 ^ l * ((l + 1) * sunflowerBound p l) ^ 2 * k ^ (l + 1)) := by ring
        _ < n.choose k * (n - (l + 1) + 1) ^ (l + 1) :=
            Nat.mul_lt_mul_of_pos_left hpow_strict hchoose_pos
    exact Nat.lt_of_mul_lt_mul_right hmul
  -- Negative error budget check.
  have hneg : 2 * (C.size * ((n + 1) ^ (2 * l) * Negative.pluckErrorCap n r p l)) < r ^ n := by
    have hpn : p ≤ n := by
      have h1 : 1 ≤ 2 * (l + 1) ^ 2 * p * l ^ 2 * k := Nat.succ_le_of_lt (by positivity)
      have h2 : p ≤ 2 * (l + 1) ^ 2 * p ^ 2 * l ^ 2 * k := by
        calc p = 1 * p := (one_mul p).symm
          _ ≤ (2 * (l + 1) ^ 2 * p * l ^ 2 * k) * p := Nat.mul_le_mul_right p h1
          _ = 2 * (l + 1) ^ 2 * p ^ 2 * l ^ 2 * k := by ring
      omega
    have hlt_pow : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
    have h4p : 2 * (2 ^ l * (n + 1) ^ (2 * l)) < 4 ^ p := by
      have h1 : (n + 1) ^ (2 * l) ≤ (2 ^ (Nat.log 2 (n + 1) + 1)) ^ (2 * l) :=
        Nat.pow_le_pow_left hlt_pow.le (2 * l)
      have h2 : 2 * (2 ^ l * (n + 1) ^ (2 * l)) ≤
          2 ^ (1 + l + (Nat.log 2 (n + 1) + 1) * (2 * l)) := by
        calc 2 * (2 ^ l * (n + 1) ^ (2 * l))
            ≤ 2 ^ 1 * (2 ^ l * (2 ^ (Nat.log 2 (n + 1) + 1)) ^ (2 * l)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
          _ = 2 ^ (1 + l + (Nat.log 2 (n + 1) + 1) * (2 * l)) := by
              rw [← pow_mul, ← pow_add, ← pow_add, add_assoc]
      have h3 : 4 ^ p = 2 ^ (2 * p) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      have hexp : 1 + l + (Nat.log 2 (n + 1) + 1) * (2 * l) < 2 * p := by
        dsimp only [p]; nlinarith
      rw [h3]
      exact h2.trans_lt (Nat.pow_lt_pow_right (by norm_num) hexp)
    have hr_pos : 0 < r ^ (n - p) := Nat.pow_pos (by dsimp [r]; positivity)
    have hl2_pos : 0 < (l ^ 2) ^ p := Nat.pow_pos (by positivity)
    calc 2 * (C.size * ((n + 1) ^ (2 * l) * Negative.pluckErrorCap n r p l))
        ≤ 2 * (2 ^ l * ((n + 1) ^ (2 * l) * ((l ^ 2) ^ p * r ^ (n - p)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle)
      _ = (2 * (2 ^ l * (n + 1) ^ (2 * l))) * ((l ^ 2) ^ p * r ^ (n - p)) := by ring
      _ < 4 ^ p * ((l ^ 2) ^ p * r ^ (n - p)) :=
          Nat.mul_lt_mul_of_pos_right h4p (Nat.mul_pos hl2_pos hr_pos)
      _ = (4 * l ^ 2) ^ p * r ^ (n - p) := by rw [← mul_assoc, ← mul_pow]
      _ = r ^ n := by rw [← pow_add, Nat.add_sub_of_le hpn]
  exact monotoneRealCircuit_clique_lb_parametric hn_pos hp2 hl hk_l hr_l hsep hpos hneg


end CslibFrontier.Circuits.MonotoneReal
