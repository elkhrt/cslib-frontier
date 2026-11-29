module

public import CslibFrontier.Computability.Communication.Randomized
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density-Restoring Simulation of Deterministic Protocols by `γ`-Subcube-Like Trees

A subset `X ⊆ (ι → Bool)` is *`γ`-spread* on a set of free coordinates `F ⊆ ι` (`IsGammaSpreadOn`)
if every marginal on `S ⊆ F` has min-entropy at least `γ |S|`, i.e., every fiber of `S` has size at
most `|X| * 2^{-γ |S|}`. A combinatorial rectangle `X × Y` is *`γ`-subcube-like* (`IsSubcubeLike`)
with respect to fixed coordinate sets `I, J ⊆ ι` if `X` and `Y` are nonempty, fixed on `I` and `J`
respectively (`IsFixedOn`), and `γ`-spread on the remaining coordinates `univ \ I` and `univ \ J`.

Using greedy density-restoring partitions tracked by the potential
`Φ(Z, K) = |ι| - γ |K| - log₂ |Z|`, every deterministic two-party communication protocol `P` on
`(ι → Bool) × (ι → Bool)` of depth `c` can be simulated by a valid `γ`-subcube-like rectangle
partition tree `T : SubcubeTree ι Z` starting at `(univ, univ, ∅, ∅)` that agrees with `P` at every
leaf and has expected fixed coordinate count `𝔼[|I_ℓ| + |J_ℓ|] ≤ 3 c / (1 - γ)`
(`protocol_to_subcubeTree`).
-/

public section

namespace CslibFrontier.Computability.Communication

open Cslib.Communication Finset

/-! ### `γ`-Spreadness and `γ`-Subcube-Like Rectangle Trees -/

/-- A set `X ⊆ (ι → Bool)` is fixed on coordinate subset `I ⊆ ι` if all `x ∈ X` agree on `I`. -/
@[expose] def IsFixedOn {ι : Type*} (X : Finset (ι → Bool)) (I : Finset ι) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, ∀ i ∈ I, x i = x' i

/-- A set `X ⊆ (ι → Bool)` is `γ`-spread on free coordinates `F ⊆ ι` if every marginal on
`S ⊆ F` has min-entropy at least `γ |S|`, i.e., every fiber of `S` has size at most
`|X| * 2^{-γ |S|}`. -/
@[expose] def IsGammaSpreadOn {ι : Type*} (γ : ℝ)
    (X : Finset (ι → Bool)) (F : Finset ι) : Prop :=
  ∀ S : Finset ι, S ⊆ F → ∀ a : ι → Bool,
    ((X.filter fun x => ∀ i ∈ S, x i = a i).card : ℝ) ≤
      (X.card : ℝ) * (2 : ℝ) ^ (-(γ * (S.card : ℝ)))

/-- A rectangle `X × Y` is `γ`-subcube-like with respect to fixed coordinate sets
`I, J ⊆ ι`. -/
@[expose] def IsSubcubeLike {ι : Type*} [Fintype ι] [DecidableEq ι] (γ : ℝ)
    (X Y : Finset (ι → Bool)) (I J : Finset ι) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧ IsFixedOn X I ∧ IsFixedOn Y J ∧
    IsGammaSpreadOn γ X (Finset.univ \ I) ∧ IsGammaSpreadOn γ Y (Finset.univ \ J)

/-- A rectangle partition tree whose nodes carry `(X, Y, I, J)` and either output `z : Z` at a
leaf or partition `X` (Alice step, keeping `Y, J` fixed) or `Y` (Bob step, keeping `X, I` fixed)
into a list of child subtrees. -/
inductive SubcubeTree (ι Z : Type*) [DecidableEq ι] where
  | leaf (X Y : Finset (ι → Bool)) (I J : Finset ι) (out : Z)
  | splitX (X Y : Finset (ι → Bool)) (I J : Finset ι) (children : List (SubcubeTree ι Z))
  | splitY (X Y : Finset (ι → Bool)) (I J : Finset ι) (children : List (SubcubeTree ι Z))

namespace SubcubeTree

variable {ι Z : Type*} [DecidableEq ι]

/-- Alice's set at the root of a `SubcubeTree`. -/
@[expose] def rootX : SubcubeTree ι Z → Finset (ι → Bool)
  | leaf X _ _ _ _ => X
  | splitX X _ _ _ _ => X
  | splitY X _ _ _ _ => X

/-- Bob's set at the root of a `SubcubeTree`. -/
@[expose] def rootY : SubcubeTree ι Z → Finset (ι → Bool)
  | leaf _ Y _ _ _ => Y
  | splitX _ Y _ _ _ => Y
  | splitY _ Y _ _ _ => Y

/-- Fixed Alice coordinates at the root. -/
@[expose] def rootI : SubcubeTree ι Z → Finset ι
  | leaf _ _ I _ _ => I
  | splitX _ _ I _ _ => I
  | splitY _ _ I _ _ => I

/-- Fixed Bob coordinates at the root. -/
@[expose] def rootJ : SubcubeTree ι Z → Finset ι
  | leaf _ _ _ J _ => J
  | splitX _ _ _ J _ => J
  | splitY _ _ _ J _ => J

/-- Validity of a `γ`-subcube-like partition tree: every node is `γ`-subcube-like, `splitX`
partitions `X` while keeping `Y, J` unchanged and growing `I`, and `splitY` partitions `Y`
while keeping `X, I` unchanged and growing `J`. -/
@[expose] def IsValid [Fintype ι] (γ : ℝ) : SubcubeTree ι Z → Prop
  | leaf X Y I J _ => IsSubcubeLike γ X Y I J
  | splitX X Y I J cs =>
      IsSubcubeLike γ X Y I J ∧
      (∀ c ∈ cs, c.IsValid γ ∧ c.rootY = Y ∧ c.rootJ = J ∧ I ⊆ c.rootI) ∧
      (∀ x ∈ X, ∃ c ∈ cs, x ∈ c.rootX) ∧
      (∀ c ∈ cs, c.rootX ⊆ X) ∧
      cs.Pairwise (fun c₁ c₂ => Disjoint c₁.rootX c₂.rootX)
  | splitY X Y I J cs =>
      IsSubcubeLike γ X Y I J ∧
      (∀ c ∈ cs, c.IsValid γ ∧ c.rootX = X ∧ c.rootI = I ∧ J ⊆ c.rootJ) ∧
      (∀ y ∈ Y, ∃ c ∈ cs, y ∈ c.rootY) ∧
      (∀ c ∈ cs, c.rootY ⊆ Y) ∧
      cs.Pairwise (fun c₁ c₂ => Disjoint c₁.rootY c₂.rootY)

/-- Agreement of all leaves of a `SubcubeTree` with a deterministic protocol `P`. -/
@[expose] def AgreesWith (P : Protocol (ι → Bool) (ι → Bool) Z) : SubcubeTree ι Z → Prop
  | leaf X Y _ _ out => ∀ x ∈ X, ∀ y ∈ Y, P.run x y = out
  | splitX _ _ _ _ cs => ∀ c ∈ cs, c.AgreesWith P
  | splitY _ _ _ _ cs => ∀ c ∈ cs, c.AgreesWith P

/-- Weighted sum of `|I_ℓ| + |J_ℓ|` over all leaves `ℓ` of `T`, weighted by `|X_ℓ| * |Y_ℓ|`. -/
@[expose] def totalFixedWeight : SubcubeTree ι Z → ℝ
  | leaf X Y I J _ => ((X.card * Y.card : ℕ) : ℝ) * (((I.card + J.card : ℕ) : ℝ))
  | splitX _ _ _ _ cs => (cs.map totalFixedWeight).sum
  | splitY _ _ _ _ cs => (cs.map totalFixedWeight).sum

/-- Weighted sum of a potential `f(X_ℓ, Y_ℓ, I_ℓ, J_ℓ)` over all leaves of `T`. -/
@[expose] def leafSum (f : Finset (ι → Bool) → Finset (ι → Bool) → Finset ι → Finset ι → Z → ℝ) :
    SubcubeTree ι Z → ℝ
  | leaf X Y I J out => f X Y I J out
  | splitX _ _ _ _ cs => (cs.map (leafSum f)).sum
  | splitY _ _ _ _ cs => (cs.map (leafSum f)).sum

lemma rootX_leaf (X Y : Finset (ι → Bool)) (I J : Finset ι) (out : Z) :
    (leaf X Y I J out).rootX = X := rfl
lemma rootX_splitX (X Y : Finset (ι → Bool)) (I J : Finset ι) (cs : List (SubcubeTree ι Z)) :
    (splitX X Y I J cs).rootX = X := rfl
lemma rootX_splitY (X Y : Finset (ι → Bool)) (I J : Finset ι) (cs : List (SubcubeTree ι Z)) :
    (splitY X Y I J cs).rootX = X := rfl
lemma rootY_leaf (X Y : Finset (ι → Bool)) (I J : Finset ι) (out : Z) :
    (leaf X Y I J out).rootY = Y := rfl
lemma rootY_splitX (X Y : Finset (ι → Bool)) (I J : Finset ι) (cs : List (SubcubeTree ι Z)) :
    (splitX X Y I J cs).rootY = Y := rfl
lemma rootY_splitY (X Y : Finset (ι → Bool)) (I J : Finset ι) (cs : List (SubcubeTree ι Z)) :
    (splitY X Y I J cs).rootY = Y := rfl
lemma rootI_leaf (X Y : Finset (ι → Bool)) (I J : Finset ι) (out : Z) :
    (leaf X Y I J out).rootI = I := rfl
lemma rootI_splitX (X Y : Finset (ι → Bool)) (I J : Finset ι) (cs : List (SubcubeTree ι Z)) :
    (splitX X Y I J cs).rootI = I := rfl
lemma rootI_splitY (X Y : Finset (ι → Bool)) (I J : Finset ι) (cs : List (SubcubeTree ι Z)) :
    (splitY X Y I J cs).rootI = I := rfl
lemma rootJ_leaf (X Y : Finset (ι → Bool)) (I J : Finset ι) (out : Z) :
    (leaf X Y I J out).rootJ = J := rfl
lemma rootJ_splitX (X Y : Finset (ι → Bool)) (I J : Finset ι) (cs : List (SubcubeTree ι Z)) :
    (splitX X Y I J cs).rootJ = J := rfl
lemma rootJ_splitY (X Y : Finset (ι → Bool)) (I J : Finset ι) (cs : List (SubcubeTree ι Z)) :
    (splitY X Y I J cs).rootJ = J := rfl

lemma isValid_leaf_iff [Fintype ι] {γ : ℝ} (X Y : Finset (ι → Bool)) (I J : Finset ι) (out : Z) :
    (leaf X Y I J out).IsValid γ ↔ IsSubcubeLike γ X Y I J := by
  unfold IsValid; rfl

lemma isValid_splitX_iff [Fintype ι] {γ : ℝ} (X Y : Finset (ι → Bool)) (I J : Finset ι)
    (cs : List (SubcubeTree ι Z)) :
    (splitX X Y I J cs).IsValid γ ↔
      IsSubcubeLike γ X Y I J ∧
      (∀ c ∈ cs, c.IsValid γ ∧ c.rootY = Y ∧ c.rootJ = J ∧ I ⊆ c.rootI) ∧
      (∀ x ∈ X, ∃ c ∈ cs, x ∈ c.rootX) ∧
      (∀ c ∈ cs, c.rootX ⊆ X) ∧
      cs.Pairwise (fun c₁ c₂ => Disjoint c₁.rootX c₂.rootX) := by
  conv_lhs => unfold IsValid

lemma isValid_splitY_iff [Fintype ι] {γ : ℝ} (X Y : Finset (ι → Bool)) (I J : Finset ι)
    (cs : List (SubcubeTree ι Z)) :
    (splitY X Y I J cs).IsValid γ ↔
      IsSubcubeLike γ X Y I J ∧
      (∀ c ∈ cs, c.IsValid γ ∧ c.rootX = X ∧ c.rootI = I ∧ J ⊆ c.rootJ) ∧
      (∀ y ∈ Y, ∃ c ∈ cs, y ∈ c.rootY) ∧
      (∀ c ∈ cs, c.rootY ⊆ Y) ∧
      cs.Pairwise (fun c₁ c₂ => Disjoint c₁.rootY c₂.rootY) := by
  conv_lhs => unfold IsValid

lemma IsValid.root_subcube [Fintype ι] {γ : ℝ} {T : SubcubeTree ι Z} (h : T.IsValid γ) :
    IsSubcubeLike γ T.rootX T.rootY T.rootI T.rootJ := by
  cases T with
  | leaf _ _ _ _ _ => exact (isValid_leaf_iff ..).mp h
  | splitX _ _ _ _ _ => exact ((isValid_splitX_iff ..).mp h).1
  | splitY _ _ _ _ _ => exact ((isValid_splitY_iff ..).mp h).1

lemma agreesWith_leaf_iff (P : Protocol (ι → Bool) (ι → Bool) Z)
    (X Y : Finset (ι → Bool)) (I J : Finset ι) (out : Z) :
    (leaf X Y I J out).AgreesWith P ↔ ∀ x ∈ X, ∀ y ∈ Y, P.run x y = out := by
  conv_lhs => unfold AgreesWith

lemma agreesWith_splitX_iff (P : Protocol (ι → Bool) (ι → Bool) Z)
    (X Y : Finset (ι → Bool)) (I J : Finset ι) (cs : List (SubcubeTree ι Z)) :
    (splitX X Y I J cs).AgreesWith P ↔ ∀ c ∈ cs, c.AgreesWith P := by
  conv_lhs => unfold AgreesWith

lemma agreesWith_splitY_iff (P : Protocol (ι → Bool) (ι → Bool) Z)
    (X Y : Finset (ι → Bool)) (I J : Finset ι) (cs : List (SubcubeTree ι Z)) :
    (splitY X Y I J cs).AgreesWith P ↔ ∀ c ∈ cs, c.AgreesWith P := by
  conv_lhs => unfold AgreesWith

lemma leafSum_leaf (f : Finset (ι → Bool) → Finset (ι → Bool) → Finset ι → Finset ι → Z → ℝ)
    (X Y : Finset (ι → Bool)) (I J : Finset ι) (out : Z) :
    (leaf X Y I J out).leafSum f = f X Y I J out := by
  unfold leafSum; rfl

lemma leafSum_splitX (f : Finset (ι → Bool) → Finset (ι → Bool) → Finset ι → Finset ι → Z → ℝ)
    (X Y : Finset (ι → Bool)) (I J : Finset ι) (cs : List (SubcubeTree ι Z)) :
    (splitX X Y I J cs).leafSum f = (cs.map (leafSum f)).sum := by
  unfold leafSum; rfl

lemma leafSum_splitY (f : Finset (ι → Bool) → Finset (ι → Bool) → Finset ι → Finset ι → Z → ℝ)
    (X Y : Finset (ι → Bool)) (I J : Finset ι) (cs : List (SubcubeTree ι Z)) :
    (splitY X Y I J cs).leafSum f = (cs.map (leafSum f)).sum := by
  unfold leafSum; rfl

lemma totalFixedWeight_leaf (X Y : Finset (ι → Bool)) (I J : Finset ι) (out : Z) :
    (leaf X Y I J out).totalFixedWeight =
      ((X.card * Y.card : ℕ) : ℝ) * (((I.card + J.card : ℕ) : ℝ)) := by
  unfold totalFixedWeight; rfl

lemma totalFixedWeight_splitX (X Y : Finset (ι → Bool)) (I J : Finset ι)
    (cs : List (SubcubeTree ι Z)) :
    (splitX X Y I J cs).totalFixedWeight = (cs.map totalFixedWeight).sum := by
  unfold totalFixedWeight; rfl

lemma totalFixedWeight_splitY (X Y : Finset (ι → Bool)) (I J : Finset ι)
    (cs : List (SubcubeTree ι Z)) :
    (splitY X Y I J cs).totalFixedWeight = (cs.map totalFixedWeight).sum := by
  unfold totalFixedWeight; rfl

end SubcubeTree

lemma list_map_sum_mul_right {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih, add_mul]

/-! ### Greedy Density-Restoring Partition and Potential Analysis -/

/-- Elementary discrete-integral inequality: for nonnegative weights `a_1, ..., a_r` with suffix
sums `W_p = ∑_{q ≥ p} a_q` and total `S = W_1`, `∑ a_p * log₂(S / W_p) ≤ S / ln 2`. -/
lemma list_map_sum_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..))
      (ih fun x hx => h x (List.mem_cons_of_mem a hx))

lemma list_map_sum_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

lemma SubcubeTree.leafSum_add {ι Z : Type*} [DecidableEq ι]
    (f₁ f₂ : Finset (ι → Bool) → Finset (ι → Bool) → Finset ι → Finset ι → Z → ℝ) :
    ∀ T : SubcubeTree ι Z,
      T.leafSum (fun Xl Yl Il Jl out => f₁ Xl Yl Il Jl out + f₂ Xl Yl Il Jl out) =
        T.leafSum f₁ + T.leafSum f₂
  | .leaf _ _ _ _ _ => by simp [SubcubeTree.leafSum]
  | .splitX _ _ _ _ cs => by
    simp only [SubcubeTree.leafSum]
    rw [List.map_congr_left fun c _ => SubcubeTree.leafSum_add f₁ f₂ c, list_map_sum_add]
  | .splitY _ _ _ _ cs => by
    simp only [SubcubeTree.leafSum]
    rw [List.map_congr_left fun c _ => SubcubeTree.leafSum_add f₁ f₂ c, list_map_sum_add]

lemma SubcubeTree.leafSum_mono {ι Z : Type*} [DecidableEq ι]
    {f₁ f₂ : Finset (ι → Bool) → Finset (ι → Bool) → Finset ι → Finset ι → Z → ℝ}
    (h : ∀ Xl Yl Il Jl out, f₁ Xl Yl Il Jl out ≤ f₂ Xl Yl Il Jl out) :
    ∀ T : SubcubeTree ι Z, T.leafSum f₁ ≤ T.leafSum f₂
  | .leaf _ _ _ _ _ => by simpa [SubcubeTree.leafSum] using h _ _ _ _ _
  | .splitX _ _ _ _ cs => by
    simp only [SubcubeTree.leafSum]
    exact list_map_sum_le cs _ _ fun c _ => SubcubeTree.leafSum_mono h c
  | .splitY _ _ _ _ cs => by
    simp only [SubcubeTree.leafSum]
    exact list_map_sum_le cs _ _ fun c _ => SubcubeTree.leafSum_mono h c

lemma SubcubeTree.leafSum_zero {ι Z : Type*} [DecidableEq ι] :
    ∀ T : SubcubeTree ι Z,
      T.leafSum (fun _ _ _ _ _ => (0 : ℝ)) = 0
  | .leaf _ _ _ _ _ => by simp [SubcubeTree.leafSum]
  | .splitX _ _ _ _ cs => by
    simp only [SubcubeTree.leafSum]
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
      exact SubcubeTree.leafSum_zero c
  | .splitY _ _ _ _ cs => by
    simp only [SubcubeTree.leafSum]
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
      exact SubcubeTree.leafSum_zero c

lemma list_foldr_union_card_eq_sum {α : Type*}
    (l : List (Finset α)) (S : Finset α)
    (hcov : ∀ x ∈ S, ∃ A ∈ l, x ∈ A) (hsub : ∀ A ∈ l, A ⊆ S)
    (hdisj : l.Pairwise Disjoint) :
    (l.map fun A => (A.card : ℝ)).sum = (S.card : ℝ) := by
  classical
  have hbi : l.foldr (fun A (acc : Finset α) => A ∪ acc) ∅ = S := by
    ext x
    have hmf : ∀ (m : List (Finset α)),
        x ∈ m.foldr (fun A (acc : Finset α) => A ∪ acc) ∅ ↔ ∃ A ∈ m, x ∈ A := by
      intro m; induction m with
      | nil => simp
      | cons a as iha => simp [iha]
    rw [hmf]
    exact ⟨fun ⟨A, hA, hxA⟩ => hsub A hA hxA, fun hx => hcov x hx⟩
  have hcf : ∀ (m : List (Finset α)), m.Pairwise Disjoint →
      ((m.foldr (fun A (acc : Finset α) => A ∪ acc) ∅).card : ℝ) =
        (m.map fun A => (A.card : ℝ)).sum := by
    intro m hm
    induction m with
    | nil => simp
    | cons a as iha =>
      obtain ⟨hd1, hd2⟩ := List.pairwise_cons.mp hm
      have hd : Disjoint a (as.foldr (fun A (acc : Finset α) => A ∪ acc) ∅) := by
        rw [Finset.disjoint_left]
        intro x hxa hxas
        have hmf : ∀ (m' : List (Finset α)),
            x ∈ m'.foldr (fun A (acc : Finset α) => A ∪ acc) ∅ → ∃ A ∈ m', x ∈ A := by
          intro m'; induction m' with
          | nil => simp
          | cons u us ihu =>
            simp only [List.foldr_cons, Finset.mem_union]
            rintro (h | h)
            · exact ⟨u, List.mem_cons_self .., h⟩
            · obtain ⟨A, hA, hxA⟩ := ihu h; exact ⟨A, List.mem_cons_of_mem u hA, hxA⟩
        obtain ⟨A, hA, hxA⟩ := hmf as hxas
        exact Finset.disjoint_left.mp (hd1 A hA) hxa hxA
      have hcard : ((a ∪ as.foldr (fun A (acc : Finset α) => A ∪ acc) ∅).card : ℝ) =
          (a.card : ℝ) + ((as.foldr (fun A (acc : Finset α) => A ∪ acc) ∅).card : ℝ) := by
        rw [Finset.card_union_of_disjoint hd, Nat.cast_add]
      change ((a ∪ as.foldr (fun A (acc : Finset α) => A ∪ acc) ∅).card : ℝ) =
        (a.card : ℝ) + (as.map fun A => (A.card : ℝ)).sum
      rw [hcard, iha hd2]
  rw [← hbi, hcf l hdisj]

private noncomputable def suffixLogSum (S : ℝ) : List ℝ → ℝ
  | [] => 0
  | a :: rest => a * Real.log (S / (a + rest.sum)) + suffixLogSum S rest

private lemma suffixLogSum_shift {S₁ S₂ : ℝ} (h1 : 0 < S₁) (h2 : 0 < S₂) :
    ∀ (xs : List ℝ), (∀ x ∈ xs, 0 < x) →
      suffixLogSum S₁ xs = xs.sum * Real.log (S₁ / S₂) + suffixLogSum S₂ xs := by
  intro xs hxs
  induction xs with
  | nil => simp [suffixLogSum]
  | cons y ys ihy =>
    have hy : 0 < y := hxs y (List.mem_cons_self ..)
    have hys_nn : 0 ≤ ys.sum := List.sum_nonneg fun z hz =>
      (hxs z (List.mem_cons_of_mem y hz)).le
    have hW : 0 < y + ys.sum := by linarith
    have hlog : Real.log (S₁ / (y + ys.sum)) =
        Real.log (S₁ / S₂) + Real.log (S₂ / (y + ys.sum)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    have hiy := ihy fun z hz => hxs z (List.mem_cons_of_mem y hz)
    simp only [suffixLogSum, List.sum_cons]
    rw [hlog, hiy]; ring

private lemma suffix_log_sum_le : ∀ (l : List ℝ), (∀ x ∈ l, 0 < x) →
    suffixLogSum l.sum l ≤ l.sum := by
  intro l hl
  induction l with
  | nil => simp [suffixLogSum]
  | cons a rest ih =>
    have ha : 0 < a := hl a (List.mem_cons_self ..)
    have hrest_pos : ∀ x ∈ rest, 0 < x := fun x hx => hl x (List.mem_cons_of_mem a hx)
    have hih := ih hrest_pos
    rcases rest with _ | ⟨b, rest'⟩
    · simp [suffixLogSum, div_self ha.ne']
      linarith
    · have hb : 0 < b := hrest_pos b (List.mem_cons_self ..)
      have hsum_rest_pos : 0 < (b :: rest').sum := by
        have hnn : 0 ≤ rest'.sum := List.sum_nonneg fun x hx =>
          (hrest_pos x (List.mem_cons_of_mem b hx)).le
        simp only [List.sum_cons]; linarith
      have hS_pos : 0 < a + (b :: rest').sum := by linarith
      have hs := suffixLogSum_shift hS_pos hsum_rest_pos (b :: rest') hrest_pos
      have hlog_le : Real.log ((a + (b :: rest').sum) / (b :: rest').sum) ≤
          (a + (b :: rest').sum) / (b :: rest').sum - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hmul : (b :: rest').sum * Real.log ((a + (b :: rest').sum) / (b :: rest').sum) ≤ a := by
        have h1 := mul_le_mul_of_nonneg_left hlog_le hsum_rest_pos.le
        have h2 : (b :: rest').sum * ((a + (b :: rest').sum) / (b :: rest').sum - 1) = a := by
          field_simp [hsum_rest_pos.ne']; ring
        linarith
      simp only [suffixLogSum, List.sum_cons] at hs hih hmul ⊢
      have hfirst : a * Real.log ((a + (b + rest'.sum)) / (a + (b + rest'.sum))) = 0 := by
        have hne : a + (b + rest'.sum) ≠ 0 := by
          linarith [show (b :: rest').sum = b + rest'.sum from rfl]
        rw [div_self hne, Real.log_one, mul_zero]
      have hself : Real.log ((b + rest'.sum) / (b + rest'.sum)) = 0 := by
        have hne : b + rest'.sum ≠ 0 := by
          linarith [show (b :: rest').sum = b + rest'.sum from rfl]
        rw [div_self hne, Real.log_one]
      rw [hself, mul_zero, zero_add] at hih hs
      linarith

/-- Binary entropy bound: for `a, b > 0` with `a + b = S`,
`a * log₂(S / a) + b * log₂(S / b) ≤ S`. -/
private lemma binary_entropy_le_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.logb 2 ((a + b) / a) + b * Real.logb 2 ((a + b) / b) ≤ a + b := by
  have hS : 0 < a + b := by linarith
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Equivalently `a * ln((a+b)/(2a)) + b * ln((a+b)/(2b)) ≤ 0`, which follows from `ln x ≤ x - 1`!
  have h1 : Real.log ((a + b) / (2 * a)) ≤ (a + b) / (2 * a) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log ((a + b) / (2 * b)) ≤ (a + b) / (2 * b) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hm1 := mul_le_mul_of_nonneg_left h1 ha.le
  have hm2 := mul_le_mul_of_nonneg_left h2 hb.le
  have hsum_rhs : a * ((a + b) / (2 * a) - 1) + b * ((a + b) / (2 * b) - 1) = 0 := by
    field_simp [ha.ne', hb.ne']; ring
  have hlog1 : Real.log ((a + b) / (2 * a)) = Real.log ((a + b) / a) - Real.log 2 := by
    rw [show (a + b) / (2 * a) = ((a + b) / a) / 2 by ring,
      Real.log_div (by positivity) (by norm_num)]
  have hlog2 : Real.log ((a + b) / (2 * b)) = Real.log ((a + b) / b) - Real.log 2 := by
    rw [show (a + b) / (2 * b) = ((a + b) / b) / 2 by ring,
      Real.log_div (by positivity) (by norm_num)]
  rw [hlog1] at hm1
  rw [hlog2] at hm2
  have hln_bd : a * Real.log ((a + b) / a) + b * Real.log ((a + b) / b) ≤ (a + b) * Real.log 2 := by
    linarith
  unfold Real.logb
  have : a * (Real.log ((a + b) / a) / Real.log 2) + b * (Real.log ((a + b) / b) / Real.log 2) =
      (a * Real.log ((a + b) / a) + b * Real.log ((a + b) / b)) / Real.log 2 := by ring
  rw [this, div_le_iff₀ hln2]
  exact hln_bd

/-- Potential function `Φ_γ(Z, K) = |ι| - γ |K| - log₂ |Z|`. -/
private noncomputable def subcubePotential {ι : Type*} [Fintype ι] (γ : ℝ)
    (Z : Finset (ι → Bool)) (K : Finset ι) : ℝ :=
  (Fintype.card ι : ℝ) - γ * (K.card : ℝ) - Real.logb 2 (Z.card : ℝ)

/-- Size of a set `Z ⊆ (ι → Bool)` fixed on `K` is at most `2^{|ι| - |K|}`. -/
private lemma card_le_two_pow_of_isFixedOn {ι : Type*} [Fintype ι]
    {Z : Finset (ι → Bool)} {K : Finset ι} (hfix : IsFixedOn Z K) :
    Z.card ≤ 2 ^ (Fintype.card ι - K.card) := by
  classical
  by_cases hne : Z.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    let F : Finset ι := Finset.univ \ K
    let proj : (ι → Bool) → ({i // i ∈ F} → Bool) := fun z i => z i.1
    have hinj : Set.InjOn proj Z := by
      intro z₁ hz₁ z₂ hz₂ heq
      funext i
      by_cases hi : i ∈ K
      · exact (hfix z₁ hz₁ z₀ hz₀ i hi).trans (hfix z₂ hz₂ z₀ hz₀ i hi).symm
      · have hiF : i ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
        exact congrFun heq ⟨i, hiF⟩
    calc Z.card = (Z.image proj).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card ({i // i ∈ F} → Bool) := Finset.card_le_univ _
      _ = 2 ^ F.card := by simp
      _ = 2 ^ (Fintype.card ι - K.card) := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- Potential lower bound: `(1 - γ) |K| ≤ Φ_γ(Z, K)` for any nonempty `Z` fixed on `K`. -/
private lemma subcubePotential_ge_fixed {ι : Type*} [Fintype ι]
    {γ : ℝ} {Z : Finset (ι → Bool)} {K : Finset ι} (hne : Z.Nonempty) (hfix : IsFixedOn Z K) :
    (1 - γ) * (K.card : ℝ) ≤ subcubePotential γ Z K := by
  have hcard : (Z.card : ℝ) ≤ (2 : ℝ) ^ (Fintype.card ι - K.card) := by
    exact_mod_cast card_le_two_pow_of_isFixedOn hfix
  have hK_le : K.card ≤ Fintype.card ι := Finset.card_le_univ K
  have hlog : Real.logb 2 (Z.card : ℝ) ≤ ((Fintype.card ι - K.card : ℕ) : ℝ) := by
    calc Real.logb 2 (Z.card : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (Fintype.card ι - K.card)) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hne.card_pos) hcard
      _ = ((Fintype.card ι - K.card : ℕ) : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hsub : ((Fintype.card ι - K.card : ℕ) : ℝ) = (Fintype.card ι : ℝ) - (K.card : ℝ) :=
    Nat.cast_sub hK_le
  unfold subcubePotential
  linarith

/-- Greedy density-restoring partition of a nonempty set `X` fixed on `I` into pairwise disjoint
`γ`-spread pieces `(X_p, I_p)` with average potential increase at most `1 / ln 2`. -/
private lemma exists_densityRestoring_partition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ℝ} (_hγ0 : 0 ≤ γ) (I : Finset ι) :
    ∀ (m : ℕ) (X : Finset (ι → Bool)), X.card ≤ m → X.Nonempty → IsFixedOn X I →
    ∃ parts : List (Finset (ι → Bool) × Finset ι),
      (∀ p ∈ parts, p.1.Nonempty ∧ I ⊆ p.2 ∧ IsFixedOn p.1 p.2 ∧
        IsGammaSpreadOn γ p.1 (Finset.univ \ p.2)) ∧
      (∀ x ∈ X, ∃ p ∈ parts, x ∈ p.1) ∧
      (∀ p ∈ parts, p.1 ⊆ X) ∧
      parts.Pairwise (fun p₁ p₂ => Disjoint p₁.1 p₂.1) ∧
      (parts.map fun p => (p.1.card : ℝ) * subcubePotential γ p.1 p.2).sum ≤
        (X.card : ℝ) * (subcubePotential γ X I + 1 / Real.log 2) := by
  classical
  intro m
  -- Build the greedy extraction list iteratively and bound its potential via `suffix_log_sum_le`.
  suffices hbuild : ∀ (n : ℕ) (X : Finset (ι → Bool)), X.card ≤ n → IsFixedOn X I →
      ∃ parts : List (Finset (ι → Bool) × Finset ι),
        (∀ p ∈ parts, p.1.Nonempty ∧ I ⊆ p.2 ∧ IsFixedOn p.1 p.2 ∧
          IsGammaSpreadOn γ p.1 (Finset.univ \ p.2)) ∧
        (∀ x ∈ X, ∃ p ∈ parts, x ∈ p.1) ∧
        (∀ p ∈ parts, p.1 ⊆ X) ∧
        parts.Pairwise (fun p₁ p₂ => Disjoint p₁.1 p₂.1) ∧
        (parts.map fun p => (p.1.card : ℝ)).sum = (X.card : ℝ) ∧
        (∀ l₁ l₂ p, parts = l₁ ++ p :: l₂ →
          ((p.1.card : ℝ) + (l₂.map fun q => (q.1.card : ℝ)).sum) *
            (2 : ℝ) ^ (-(γ * ((p.2 \ I).card : ℝ))) ≤ (p.1.card : ℝ)) by
    intro X hXm hXne hXfix
    obtain ⟨parts, hvalid, hcov, hsub, hdisj, hsum_card, hstep⟩ := hbuild m X hXm hXfix
    refine ⟨parts, hvalid, hcov, hsub, hdisj, ?_⟩
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    -- Bound each term `|X_p| * (Φ(X_p, I_p) - Φ(X, I)) ≤ |X_p| * log₂(|X| / W_p)`.
    have hpot_diff : ∀ (l₁ l₂ : List (Finset (ι → Bool) × Finset ι))
        (p : Finset (ι → Bool) × Finset ι), parts = l₁ ++ p :: l₂ →
        (p.1.card : ℝ) * (subcubePotential γ p.1 p.2 - subcubePotential γ X I) ≤
          (p.1.card : ℝ) * Real.log ((X.card : ℝ) /
            ((p.1.card : ℝ) + (l₂.map fun q => (q.1.card : ℝ)).sum)) / Real.log 2 := by
      intro l₁ l₂ p heq
      have hp_mem : p ∈ parts := by rw [heq]; simp
      obtain ⟨hp_ne, hIp, _, _⟩ := hvalid p hp_mem
      have hcard_p : (0 : ℝ) < (p.1.card : ℝ) := by exact_mod_cast hp_ne.card_pos
      have hW_pos : (0 : ℝ) < (p.1.card : ℝ) + (l₂.map fun q => (q.1.card : ℝ)).sum := by
        have hnn : 0 ≤ (l₂.map fun q => (q.1.card : ℝ)).sum :=
          List.sum_nonneg fun x hx => by
            obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; positivity
        linarith
      have hXpos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hXne.card_pos
      have hst := hstep l₁ l₂ p heq
      -- Take `logb 2` of `W * 2^{-γ |p.2 \ I|} ≤ |p.1|`.
      have hlog_st : Real.logb 2 ((p.1.card : ℝ) + (l₂.map fun q => (q.1.card : ℝ)).sum) -
          γ * ((p.2 \ I).card : ℝ) ≤ Real.logb 2 (p.1.card : ℝ) := by
        have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
          (by positivity) hst
        rw [Real.logb_mul hW_pos.ne' (by positivity),
          Real.logb_rpow (by norm_num) (by norm_num)] at h1
        linarith
      have hcard_sdiff : ((p.2 \ I).card : ℝ) = (p.2.card : ℝ) - (I.card : ℝ) := by
        have h1 : (p.2 \ I).card + I.card = p.2.card := Finset.card_sdiff_add_card_eq_card hIp
        have h2 : ((p.2 \ I).card : ℝ) + (I.card : ℝ) = (p.2.card : ℝ) := by exact_mod_cast h1
        linarith
      have hdiff_le : subcubePotential γ p.1 p.2 - subcubePotential γ X I ≤
          Real.log ((X.card : ℝ) /
            ((p.1.card : ℝ) + (l₂.map fun q => (q.1.card : ℝ)).sum)) / Real.log 2 := by
        unfold subcubePotential
        rw [Real.log_div hXpos.ne' hW_pos.ne', sub_div]
        change _ ≤ Real.logb 2 (X.card : ℝ) -
          Real.logb 2 ((p.1.card : ℝ) + (l₂.map fun q => (q.1.card : ℝ)).sum)
        rw [hcard_sdiff] at hlog_st
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff_le hcard_p.le
      linarith [show (p.1.card : ℝ) * (Real.log ((X.card : ℝ) /
          ((p.1.card : ℝ) + (l₂.map fun q => (q.1.card : ℝ)).sum)) / Real.log 2) =
          (p.1.card : ℝ) * Real.log ((X.card : ℝ) /
          ((p.1.card : ℝ) + (l₂.map fun q => (q.1.card : ℝ)).sum)) / Real.log 2 by ring]
    -- Sum `hpot_diff` over `parts` and apply `suffix_log_sum_le`.
    have hsum_diff : ∀ (l₁ l₂ : List (Finset (ι → Bool) × Finset ι)), parts = l₁ ++ l₂ →
        (l₂.map fun p => (p.1.card : ℝ) * (subcubePotential γ p.1 p.2 -
          subcubePotential γ X I)).sum ≤
        suffixLogSum (X.card : ℝ) (l₂.map fun p => (p.1.card : ℝ)) / Real.log 2 := by
      intro l₁ l₂ heq
      induction l₂ generalizing l₁ with
      | nil => simp [suffixLogSum]
      | cons p rest ihr =>
        have hhead := hpot_diff l₁ rest p heq
        have htail := ihr (l₁ ++ [p]) (by simpa [List.append_assoc] using heq)
        simp only [List.map_cons, List.sum_cons, suffixLogSum] at htail ⊢
        rw [add_div]
        linarith
    have hall := hsum_diff [] parts rfl
    have hpos_list : ∀ x ∈ (parts.map fun p => (p.1.card : ℝ)), 0 < x := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact_mod_cast (hvalid p hp).1.card_pos
    have hsuf := suffix_log_sum_le (parts.map fun p => (p.1.card : ℝ)) hpos_list
    rw [hsum_card] at hsuf
    have hdiv_le : suffixLogSum (X.card : ℝ) (parts.map fun p => (p.1.card : ℝ)) / Real.log 2 ≤
        (X.card : ℝ) / Real.log 2 :=
      div_le_div_of_nonneg_right hsuf hln2.le
    have hlinear : (parts.map fun p => (p.1.card : ℝ) *
        (subcubePotential γ p.1 p.2 - subcubePotential γ X I)).sum =
        (parts.map fun p => (p.1.card : ℝ) * subcubePotential γ p.1 p.2).sum -
        (parts.map fun p => (p.1.card : ℝ)).sum * subcubePotential γ X I := by
      clear hall hsum_diff hpot_diff hstep hsum_card hsuf hdiv_le hpos_list hvalid hcov hsub hdisj
      induction parts with
      | nil => simp
      | cons p ps ihp =>
        simp only [List.map_cons, List.sum_cons] at ihp ⊢
        linarith
    rw [hlinear, hsum_card] at hall
    linarith [show (X.card : ℝ) * (subcubePotential γ X I + 1 / Real.log 2) =
      (X.card : ℝ) * subcubePotential γ X I + (X.card : ℝ) / Real.log 2 by ring]
  -- Now prove `hbuild` by strong induction on `n` via maximal violating subset `S ⊆ univ \ I`.
  intro n
  induction n with
  | zero =>
    intro X hX0 _
    have hemp : X = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hX0)
    subst hemp
    refine ⟨[], by simp, by simp, by simp, List.Pairwise.nil, by simp, ?_⟩
    intro l₁ l₂ p heq
    have : p ∈ ([] : List (Finset (ι → Bool) × Finset ι)) := by rw [heq]; simp
    exact nomatch this
  | succ n ih =>
    intro X hXle hXfix
    by_cases hXne : X.Nonempty
    · -- Consider all subsets `S ⊆ univ \ I` admitting a dense fiber `|X_S| ≥ |X| * 2^{-γ |S|}`.
      -- Note `S = ∅` always satisfies `|X| ≥ |X| * 2^0`!
      let validS : Finset (Finset ι) :=
        (Finset.univ \ I).powerset.filter fun S =>
          ∃ a : ι → Bool, (X.card : ℝ) * (2 : ℝ) ^ (-(γ * (S.card : ℝ))) ≤
            ((X.filter fun x => ∀ i ∈ S, x i = a i).card : ℝ)
      have hvalidS_ne : validS.Nonempty := by
        refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
          fun _ => false, by simp⟩⟩
      obtain ⟨S, hSmem, hSmax⟩ := validS.exists_max_image Finset.card hvalidS_ne
      obtain ⟨hSpow, a, ha_dense⟩ := Finset.mem_filter.mp hSmem
      have hSsub : S ⊆ Finset.univ \ I := Finset.mem_powerset.mp hSpow
      let Xp : Finset (ι → Bool) := X.filter fun x => ∀ i ∈ S, x i = a i
      have hXp_sub : Xp ⊆ X := Finset.filter_subset _ _
      have hXp_ne : Xp.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        change (X.card : ℝ) * (2 : ℝ) ^ (-(γ * (S.card : ℝ))) ≤ (Xp.card : ℝ) at ha_dense
        rw [hemp, Finset.card_empty, Nat.cast_zero] at ha_dense
        have hpos : (0 : ℝ) < (X.card : ℝ) * (2 : ℝ) ^ (-(γ * (S.card : ℝ))) := by
          have : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hXne.card_pos
          positivity
        linarith
      have hXp_fix : IsFixedOn Xp (I ∪ S) := by
        intro x hx x' hx' i hi
        rcases Finset.mem_union.mp hi with hiI | hiS
        · exact hXfix x (hXp_sub hx) x' (hXp_sub hx') i hiI
        · exact ((Finset.mem_filter.mp hx).2 i hiS).trans
            ((Finset.mem_filter.mp hx').2 i hiS).symm
      have hXp_spread : IsGammaSpreadOn γ Xp (Finset.univ \ (I ∪ S)) := by
        intro T hT b
        by_contra hgt
        push Not at hgt
        have hTdisj : Disjoint S T := by
          rw [Finset.disjoint_left]
          intro i hiS hiT
          have := (Finset.mem_sdiff.mp (hT hiT)).2
          exact this (Finset.mem_union_right I hiS)
        have hTne : T.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp; subst hemp
          simp at hgt
        let c : ι → Bool := fun i => if i ∈ S then a i else b i
        have hfilt_eq : (Xp.filter fun x => ∀ i ∈ T, x i = b i) =
            (X.filter fun x => ∀ i ∈ S ∪ T, x i = c i) := by
          ext x
          simp only [Xp, Finset.mem_filter, Finset.mem_union, c]
          constructor
          · rintro ⟨⟨hxX, hxS⟩, hxT⟩
            refine ⟨hxX, fun i hi => ?_⟩
            rcases hi with hiS | hiT
            · simp [hiS, hxS i hiS]
            · have hnotS : i ∉ S := Finset.disjoint_right.mp hTdisj hiT
              simp [hnotS, hxT i hiT]
          · rintro ⟨hxX, hxST⟩
            refine ⟨⟨hxX, fun i hiS => ?_⟩, fun i hiT => ?_⟩
            · simpa [hiS] using hxST i (Or.inl hiS)
            · have hnotS : i ∉ S := Finset.disjoint_right.mp hTdisj hiT
              simpa [hnotS] using hxST i (Or.inr hiT)
        have hST_sub : S ∪ T ⊆ Finset.univ \ I := by
          intro i hi
          rcases Finset.mem_union.mp hi with hiS | hiT
          · exact hSsub hiS
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiI =>
              (Finset.mem_sdiff.mp (hT hiT)).2 (Finset.mem_union_left S hiI)⟩
        have hST_card : (S ∪ T).card = S.card + T.card := Finset.card_union_of_disjoint hTdisj
        have hST_dense : (X.card : ℝ) * (2 : ℝ) ^ (-(γ * ((S ∪ T).card : ℝ))) ≤
            ((X.filter fun x => ∀ i ∈ S ∪ T, x i = c i).card : ℝ) := by
          rw [← hfilt_eq, hST_card, Nat.cast_add]
          calc (X.card : ℝ) * (2 : ℝ) ^ (-(γ * ((S.card : ℝ) + (T.card : ℝ))))
              = ((X.card : ℝ) * (2 : ℝ) ^ (-(γ * (S.card : ℝ)))) *
                  (2 : ℝ) ^ (-(γ * (T.card : ℝ))) := by
                rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                congr 2; ring
            _ ≤ (Xp.card : ℝ) * (2 : ℝ) ^ (-(γ * (T.card : ℝ))) :=
                mul_le_mul_of_nonneg_right ha_dense (by positivity)
            _ ≤ ((Xp.filter fun x => ∀ i ∈ T, x i = b i).card : ℝ) := by convert hgt.le
        have hST_mem : S ∪ T ∈ validS :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hST_sub, c, hST_dense⟩
        have hle := hSmax (S ∪ T) hST_mem
        have hTpos : 0 < T.card := hTne.card_pos
        omega
      -- Recurse on `X \ Xp`, which has strictly smaller cardinality (`≤ n`).
      let Xrem : Finset (ι → Bool) := X \ Xp
      have hXrem_card : Xrem.card + Xp.card = X.card := Finset.card_sdiff_add_card_eq_card hXp_sub
      have hXrem_le : Xrem.card ≤ n := by have := hXp_ne.card_pos; omega
      have hXrem_fix : IsFixedOn Xrem I := fun x hx x' hx' i hi =>
        hXfix x (Finset.sdiff_subset hx) x' (Finset.sdiff_subset hx') i hi
      obtain ⟨rest, hrest_v, hrest_cov, hrest_sub, hrest_disj, hrest_sum, hrest_step⟩ :=
        ih Xrem hXrem_le hXrem_fix
      refine ⟨(Xp, I ∪ S) :: rest, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hpr
        · exact ⟨hXp_ne, Finset.subset_union_left, hXp_fix, hXp_spread⟩
        · exact hrest_v p hpr
      · intro x hx
        by_cases hxp : x ∈ Xp
        · exact ⟨(Xp, I ∪ S), List.mem_cons_self .., hxp⟩
        · obtain ⟨p, hp, hxp'⟩ := hrest_cov x (Finset.mem_sdiff.mpr ⟨hx, hxp⟩)
          exact ⟨p, List.mem_cons_of_mem _ hp, hxp'⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hpr
        · exact hXp_sub
        · exact (hrest_sub p hpr).trans Finset.sdiff_subset
      · refine List.Pairwise.cons (fun q hq => ?_) hrest_disj
        exact Finset.disjoint_of_subset_right (hrest_sub q hq) disjoint_sdiff_self_right
      · simp only [List.map_cons, List.sum_cons, hrest_sum]
        have : (Xrem.card : ℝ) + (Xp.card : ℝ) = (X.card : ℝ) := by exact_mod_cast hXrem_card
        linarith
      · intro l₁ l₂ p heq
        rcases l₁ with _ | ⟨hd, tl⟩
        · simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          rw [hrest_sum]
          have hsum_eq : (Xp.card : ℝ) + (Xrem.card : ℝ) = (X.card : ℝ) := by
            have : (Xrem.card : ℝ) + (Xp.card : ℝ) = (X.card : ℝ) := by exact_mod_cast hXrem_card
            linarith
          have hsdiff_eq : (I ∪ S) \ I = S := by
            ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hiI | hiS, hnotI⟩
              · exact absurd hiI hnotI
              · exact hiS
            · intro hiS
              exact ⟨Or.inr hiS, (Finset.mem_sdiff.mp (hSsub hiS)).2⟩
          rw [hsum_eq, hsdiff_eq]
          exact ha_dense
        · simp only [List.cons_append, List.cons.injEq] at heq
          exact hrest_step tl l₂ p heq.2
    · have hemp : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hXne
      subst hemp
      refine ⟨[], by simp, by simp, by simp, List.Pairwise.nil, by simp, ?_⟩
      intro l₁ l₂ p heq
      have : p ∈ ([] : List (Finset (ι → Bool) × Finset ι)) := by rw [heq]; simp
      exact nomatch this

/-- Lift `AgreesWith` from a subprotocol on Alice-branching along a valid `SubcubeTree`. -/
private lemma subcubeTree_lift_alice {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ℝ} (send : (ι → Bool) → Bool) (p₀ p₁ : Protocol (ι → Bool) (ι → Bool) Z)
    (b : Bool) (pb : Protocol (ι → Bool) (ι → Bool) Z)
    (hpb : pb = if b = false then p₀ else p₁)
    (Xb : Finset (ι → Bool)) (hXb : ∀ x ∈ Xb, send x = b) :
    ∀ (T : SubcubeTree ι Z), T.IsValid γ → T.AgreesWith pb → T.rootX ⊆ Xb →
      T.AgreesWith (.alice send p₀ p₁)
  | .leaf Xl Yl Il Jl out, _, hTag, hTX => by
    unfold SubcubeTree.AgreesWith at hTag ⊢
    intro x hx y hy
    have hs : send x = b := hXb x (hTX hx)
    have ht : pb.run x y = out := hTag x hx y hy
    have hrun : Protocol.run (.alice send p₀ p₁) x y =
        cond (send x) (p₁.run x y) (p₀.run x y) := rfl
    rw [hrun, hs]
    cases b <;> simpa [hpb] using ht
  | .splitX Xl Yl Il Jl cs, hTv, hTag, hTX => by
    unfold SubcubeTree.IsValid at hTv
    unfold SubcubeTree.AgreesWith at hTag ⊢
    intro c hc
    exact subcubeTree_lift_alice send p₀ p₁ b pb hpb Xb hXb c
      (hTv.2.1 c hc).1 (hTag c hc) ((hTv.2.2.2.1 c hc).trans hTX)
  | .splitY Xl Yl Il Jl cs, hTv, hTag, hTX => by
    unfold SubcubeTree.IsValid at hTv
    unfold SubcubeTree.AgreesWith at hTag ⊢
    intro c hc
    exact subcubeTree_lift_alice send p₀ p₁ b pb hpb Xb hXb c
      (hTv.2.1 c hc).1 (hTag c hc) ((hTv.2.1 c hc).2.1.symm ▸ hTX)

/-- Lift `AgreesWith` from a subprotocol on Bob-branching along a valid `SubcubeTree`. -/
private lemma subcubeTree_lift_bob {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ℝ} (send : (ι → Bool) → Bool) (p₀ p₁ : Protocol (ι → Bool) (ι → Bool) Z)
    (b : Bool) (pb : Protocol (ι → Bool) (ι → Bool) Z)
    (hpb : pb = if b = false then p₀ else p₁)
    (Yb : Finset (ι → Bool)) (hYb : ∀ y ∈ Yb, send y = b) :
    ∀ (T : SubcubeTree ι Z), T.IsValid γ → T.AgreesWith pb → T.rootY ⊆ Yb →
      T.AgreesWith (.bob send p₀ p₁)
  | .leaf Xl Yl Il Jl out, _, hTag, hTY => by
    unfold SubcubeTree.AgreesWith at hTag ⊢
    intro x hx y hy
    have hs : send y = b := hYb y (hTY hy)
    have ht : pb.run x y = out := hTag x hx y hy
    have hrun : Protocol.run (.bob send p₀ p₁) x y =
        cond (send y) (p₁.run x y) (p₀.run x y) := rfl
    rw [hrun, hs]
    cases b <;> simpa [hpb] using ht
  | .splitX Xl Yl Il Jl cs, hTv, hTag, hTY => by
    unfold SubcubeTree.IsValid at hTv
    unfold SubcubeTree.AgreesWith at hTag ⊢
    intro c hc
    exact subcubeTree_lift_bob send p₀ p₁ b pb hpb Yb hYb c
      (hTv.2.1 c hc).1 (hTag c hc) ((hTv.2.1 c hc).2.1.symm ▸ hTY)
  | .splitY Xl Yl Il Jl cs, hTv, hTag, hTY => by
    unfold SubcubeTree.IsValid at hTv
    unfold SubcubeTree.AgreesWith at hTag ⊢
    intro c hc
    exact subcubeTree_lift_bob send p₀ p₁ b pb hpb Yb hYb c
      (hTv.2.1 c hc).1 (hTag c hc) ((hTv.2.2.2.1 c hc).trans hTY)

private lemma mul_list_sum_eq {α : Type*} (c : ℝ) (l : List α) (f : α → ℝ) :
    c * (l.map f).sum = (l.map fun x => c * f x).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

private lemma subcubeTree_totalFixedWeight_le_potential {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ℝ} :
    ∀ (T' : SubcubeTree ι Z), T'.IsValid γ →
      (1 - γ) * T'.totalFixedWeight ≤
        T'.leafSum (fun Xl Yl Il Jl _ =>
          ((Xl.card * Yl.card : ℕ) : ℝ) * (subcubePotential γ Xl Il + subcubePotential γ Yl Jl))
  | .leaf Xl Yl Il Jl out, hT' => by
    unfold SubcubeTree.IsValid at hT'
    simp only [SubcubeTree.totalFixedWeight, SubcubeTree.leafSum]
    have h1 := subcubePotential_ge_fixed (γ := γ) hT'.1 hT'.2.2.1
    have h2 := subcubePotential_ge_fixed (γ := γ) hT'.2.1 hT'.2.2.2.1
    have hsum : (1 - γ) * ((Il.card : ℝ) + (Jl.card : ℝ)) ≤
        subcubePotential γ Xl Il + subcubePotential γ Yl Jl := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ ((Xl.card * Yl.card : ℕ) : ℝ))
    push_cast at hmul ⊢
    linarith
  | .splitX Xl Yl Il Jl cs, hT' => by
    unfold SubcubeTree.IsValid at hT'
    simp only [SubcubeTree.totalFixedWeight, SubcubeTree.leafSum]
    rw [mul_list_sum_eq]
    refine list_map_sum_le cs _ _ fun c hc =>
      subcubeTree_totalFixedWeight_le_potential c (hT'.2.1 c hc).1
  | .splitY Xl Yl Il Jl cs, hT' => by
    unfold SubcubeTree.IsValid at hT'
    simp only [SubcubeTree.totalFixedWeight, SubcubeTree.leafSum]
    rw [mul_list_sum_eq]
    refine list_map_sum_le cs _ _ fun c hc =>
      subcubeTree_totalFixedWeight_le_potential c (hT'.2.1 c hc).1

private lemma parts_weighted_sum_left {α β : Type*} (l : List (Finset α × β))
    (ycard : ℕ) (pot : Finset α → β → ℝ) (c₁ c₂ : ℝ) :
    (l.map fun p => ((p.1.card * ycard : ℕ) : ℝ) * (pot p.1 p.2 + c₁ + c₂)).sum =
      (ycard : ℝ) * (l.map fun p => (p.1.card : ℝ) * pot p.1 p.2).sum +
      (ycard : ℝ) * (l.map fun p => (p.1.card : ℝ)).sum * (c₁ + c₂) := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_mul] at ih ⊢
    rw [ih]
    ring

private lemma parts_weighted_sum_right {α β : Type*} (l : List (Finset α × β))
    (xcard : ℕ) (pot : Finset α → β → ℝ) (c₁ c₂ : ℝ) :
    (l.map fun p => ((xcard * p.1.card : ℕ) : ℝ) * (c₁ + pot p.1 p.2 + c₂)).sum =
      (xcard : ℝ) * (l.map fun p => (p.1.card : ℝ) * pot p.1 p.2).sum +
      (xcard : ℝ) * (l.map fun p => (p.1.card : ℝ)).sum * (c₁ + c₂) := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_mul] at ih ⊢
    rw [ih]
    ring

private lemma combine_binary_potentials_left {n₀ n₁ n m d₀ d₁ : ℕ}
    {φ₀ φ₁ φ ψ : ℝ}
    (hn : n₀ + n₁ = n)
    (hsp : (n₀ : ℝ) * φ₀ + (n₁ : ℝ) * φ₁ ≤ (n : ℝ) * (φ + 1)) :
    ((n₀ * m : ℕ) : ℝ) * (φ₀ + ψ + 1 / Real.log 2 + (d₀ : ℝ) * (1 + 1 / Real.log 2)) +
    ((n₁ * m : ℕ) : ℝ) * (φ₁ + ψ + 1 / Real.log 2 + (d₁ : ℝ) * (1 + 1 / Real.log 2)) ≤
    ((n * m : ℕ) : ℝ) *
      (φ + ψ + (((max d₀ d₁ : ℕ) : ℝ) + 1) * (1 + 1 / Real.log 2)) := by
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1ln : 0 ≤ 1 + 1 / Real.log 2 := by positivity
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hd0 : (d₀ : ℝ) ≤ ((max d₀ d₁ : ℕ) : ℝ) := by exact_mod_cast le_max_left d₀ d₁
  have hd1 : (d₁ : ℝ) ≤ ((max d₀ d₁ : ℕ) : ℝ) := by exact_mod_cast le_max_right d₀ d₁
  have h0 : ((n₀ * m : ℕ) : ℝ) * (φ₀ + ψ + 1 / Real.log 2 + (d₀ : ℝ) * (1 + 1 / Real.log 2)) ≤
      ((n₀ * m : ℕ) : ℝ) *
        (φ₀ + ψ + 1 / Real.log 2 + ((max d₀ d₁ : ℕ) : ℝ) * (1 + 1 / Real.log 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [mul_le_mul_of_nonneg_right hd0 h1ln]
  have h1 : ((n₁ * m : ℕ) : ℝ) * (φ₁ + ψ + 1 / Real.log 2 + (d₁ : ℝ) * (1 + 1 / Real.log 2)) ≤
      ((n₁ * m : ℕ) : ℝ) *
        (φ₁ + ψ + 1 / Real.log 2 + ((max d₀ d₁ : ℕ) : ℝ) * (1 + 1 / Real.log 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [mul_le_mul_of_nonneg_right hd1 h1ln]
  have hmul_sp := mul_le_mul_of_nonneg_left hsp hm_nn
  have hnR : (n₀ : ℝ) + (n₁ : ℝ) = (n : ℝ) := by exact_mod_cast hn
  have hmid :
      ((n₀ * m : ℕ) : ℝ) *
          (φ₀ + ψ + 1 / Real.log 2 + ((max d₀ d₁ : ℕ) : ℝ) * (1 + 1 / Real.log 2)) +
      ((n₁ * m : ℕ) : ℝ) *
          (φ₁ + ψ + 1 / Real.log 2 + ((max d₀ d₁ : ℕ) : ℝ) * (1 + 1 / Real.log 2)) =
      (m : ℝ) * ((n₀ : ℝ) * φ₀ + (n₁ : ℝ) * φ₁) +
      (m : ℝ) * ((n₀ : ℝ) + (n₁ : ℝ)) *
        (ψ + 1 / Real.log 2 + ((max d₀ d₁ : ℕ) : ℝ) * (1 + 1 / Real.log 2)) := by
    push_cast; ring
  have hrhs :
      (m : ℝ) * ((n : ℝ) * (φ + 1)) +
      (m : ℝ) * (n : ℝ) *
        (ψ + 1 / Real.log 2 + ((max d₀ d₁ : ℕ) : ℝ) * (1 + 1 / Real.log 2)) =
      ((n * m : ℕ) : ℝ) *
        (φ + ψ + (((max d₀ d₁ : ℕ) : ℝ) + 1) * (1 + 1 / Real.log 2)) := by
    push_cast; ring
  calc ((n₀ * m : ℕ) : ℝ) * (φ₀ + ψ + 1 / Real.log 2 + (d₀ : ℝ) * (1 + 1 / Real.log 2)) +
      ((n₁ * m : ℕ) : ℝ) * (φ₁ + ψ + 1 / Real.log 2 + (d₁ : ℝ) * (1 + 1 / Real.log 2))
      ≤ ((n₀ * m : ℕ) : ℝ) *
          (φ₀ + ψ + 1 / Real.log 2 + ((max d₀ d₁ : ℕ) : ℝ) * (1 + 1 / Real.log 2)) +
        ((n₁ * m : ℕ) : ℝ) *
          (φ₁ + ψ + 1 / Real.log 2 + ((max d₀ d₁ : ℕ) : ℝ) * (1 + 1 / Real.log 2)) :=
        add_le_add h0 h1
    _ = (m : ℝ) * ((n₀ : ℝ) * φ₀ + (n₁ : ℝ) * φ₁) +
        (m : ℝ) * ((n₀ : ℝ) + (n₁ : ℝ)) *
          (ψ + 1 / Real.log 2 + ((max d₀ d₁ : ℕ) : ℝ) * (1 + 1 / Real.log 2)) := hmid
    _ ≤ (m : ℝ) * ((n : ℝ) * (φ + 1)) +
        (m : ℝ) * (n : ℝ) *
          (ψ + 1 / Real.log 2 + ((max d₀ d₁ : ℕ) : ℝ) * (1 + 1 / Real.log 2)) := by
        rw [hnR]; exact add_le_add hmul_sp le_rfl
    _ = ((n * m : ℕ) : ℝ) *
          (φ + ψ + (((max d₀ d₁ : ℕ) : ℝ) + 1) * (1 + 1 / Real.log 2)) := hrhs

private lemma combine_binary_potentials_right {n₀ n₁ n m d₀ d₁ : ℕ}
    {φ₀ φ₁ φ ψ : ℝ}
    (hn : n₀ + n₁ = n)
    (hsp : (n₀ : ℝ) * φ₀ + (n₁ : ℝ) * φ₁ ≤ (n : ℝ) * (φ + 1)) :
    ((m * n₀ : ℕ) : ℝ) * (ψ + φ₀ + 1 / Real.log 2 + (d₀ : ℝ) * (1 + 1 / Real.log 2)) +
    ((m * n₁ : ℕ) : ℝ) * (ψ + φ₁ + 1 / Real.log 2 + (d₁ : ℝ) * (1 + 1 / Real.log 2)) ≤
    ((m * n : ℕ) : ℝ) *
      (ψ + φ + (((max d₀ d₁ : ℕ) : ℝ) + 1) * (1 + 1 / Real.log 2)) := by
  rw [Nat.mul_comm m n₀, Nat.mul_comm m n₁, Nat.mul_comm m n,
    add_comm ψ φ₀, add_comm ψ φ₁, add_comm ψ φ]
  exact combine_binary_potentials_left hn hsp


/-- Recursive construction of a `γ`-subcube-like simulation tree from a deterministic protocol `P`,
tracking the total potential `Φ_γ(X, I) + Φ_γ(Y, J)`. -/
private lemma protocol_to_subcubeTree_aux {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ℝ} (_hγ0 : 0 ≤ γ) (P : Protocol (ι → Bool) (ι → Bool) Z) :
    ∀ (X Y : Finset (ι → Bool)) (I J : Finset ι),
      IsSubcubeLike γ X Y I J →
      ∃ T : SubcubeTree ι Z,
        T.rootX = X ∧ T.rootY = Y ∧ T.rootI = I ∧ T.rootJ = J ∧
        T.IsValid γ ∧ T.AgreesWith P ∧
        T.leafSum (fun Xl Yl Il Jl _ =>
          ((Xl.card * Yl.card : ℕ) : ℝ) * (subcubePotential γ Xl Il + subcubePotential γ Yl Jl)) ≤
        ((X.card * Y.card : ℕ) : ℝ) *
          (subcubePotential γ X I + subcubePotential γ Y J +
            (P.depth : ℝ) * (1 + 1 / Real.log 2)) := by
  classical
  induction P with
  | output z =>
    intro X Y I J hsub
    have hvalid : (SubcubeTree.leaf X Y I J z).IsValid γ := by
      simpa [SubcubeTree.IsValid] using hsub
    have hag : (SubcubeTree.leaf X Y I J z).AgreesWith (.output z) := by
      unfold SubcubeTree.AgreesWith; intro x _ y _; rfl
    refine ⟨.leaf X Y I J z, rfl, rfl, rfl, rfl, hvalid, hag, ?_⟩
    simp [SubcubeTree.leafSum]
  | alice send p₀ p₁ ih₀ ih₁ =>
    intro X Y I J hsub
    obtain ⟨hXne, hYne, hXfix, hYfix, hXsp, hYsp⟩ := hsub
    have hsub : IsSubcubeLike γ X Y I J := ⟨hXne, hYne, hXfix, hYfix, hXsp, hYsp⟩
    let X₀ : Finset (ι → Bool) := X.filter fun x => send x = false
    let X₁ : Finset (ι → Bool) := X.filter fun x => send x = true
    have hXdisj : Disjoint X₀ X₁ := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have h0 := (Finset.mem_filter.mp hx0).2
      have h1 := (Finset.mem_filter.mp hx1).2
      rw [h0] at h1; exact nomatch h1
    have hXunion : X₀ ∪ X₁ = X := by
      ext x; simp only [X₀, X₁, Finset.mem_union, Finset.mem_filter]
      cases send x <;> simp
    have hXcard : X₀.card + X₁.card = X.card := by
      rw [← Finset.card_union_of_disjoint hXdisj, hXunion]
    have hbranch : ∀ (b : Bool) (Xb : Finset (ι → Bool)) (pb : Protocol (ι → Bool) (ι → Bool) Z),
        (∀ X' Y' I' J', IsSubcubeLike γ X' Y' I' J' →
          ∃ T : SubcubeTree ι Z, T.rootX = X' ∧ T.rootY = Y' ∧ T.rootI = I' ∧ T.rootJ = J' ∧
            T.IsValid γ ∧ T.AgreesWith pb ∧
            T.leafSum (fun Xl Yl Il Jl _ =>
              ((Xl.card * Yl.card : ℕ) : ℝ) *
                (subcubePotential γ Xl Il + subcubePotential γ Yl Jl)) ≤
            ((X'.card * Y'.card : ℕ) : ℝ) *
              (subcubePotential γ X' I' + subcubePotential γ Y' J' +
                (pb.depth : ℝ) * (1 + 1 / Real.log 2))) →
        Xb ⊆ X → (∀ x ∈ Xb, send x = b) →
        ∃ cs : List (SubcubeTree ι Z),
          (∀ c ∈ cs, c.IsValid γ ∧ c.rootY = Y ∧ c.rootJ = J ∧ I ⊆ c.rootI ∧
            c.AgreesWith pb ∧ c.rootX ⊆ Xb) ∧
          (∀ x ∈ Xb, ∃ c ∈ cs, x ∈ c.rootX) ∧
          cs.Pairwise (fun c₁ c₂ => Disjoint c₁.rootX c₂.rootX) ∧
          (cs.map (SubcubeTree.leafSum fun Xl Yl Il Jl _ =>
            ((Xl.card * Yl.card : ℕ) : ℝ) *
              (subcubePotential γ Xl Il + subcubePotential γ Yl Jl))).sum ≤
          ((Xb.card * Y.card : ℕ) : ℝ) *
            ((if Xb.Nonempty then subcubePotential γ Xb I else 0) + subcubePotential γ Y J +
              (1 / Real.log 2) + (pb.depth : ℝ) * (1 + 1 / Real.log 2)) := by
      intro b Xb pb ihb hXb_sub _
      by_cases hXb_ne : Xb.Nonempty
      · have hXb_fix : IsFixedOn Xb I := fun x hx x' hx' i hi =>
          hXfix x (hXb_sub hx) x' (hXb_sub hx') i hi
        obtain ⟨parts, hp_v, hp_cov, hp_sub, hp_disj, hp_pot⟩ :=
          exists_densityRestoring_partition _hγ0 I Xb.card Xb le_rfl hXb_ne hXb_fix
        have hmk : ∀ p : Finset (ι → Bool) × Finset ι,
            ∃ T : SubcubeTree ι Z,
              p ∈ parts →
                T.rootX = p.1 ∧ T.rootY = Y ∧ T.rootI = p.2 ∧ T.rootJ = J ∧
                T.IsValid γ ∧ T.AgreesWith pb ∧
                T.leafSum (fun Xl Yl Il Jl _ =>
                  ((Xl.card * Yl.card : ℕ) : ℝ) *
                    (subcubePotential γ Xl Il + subcubePotential γ Yl Jl)) ≤
                ((p.1.card * Y.card : ℕ) : ℝ) *
                  (subcubePotential γ p.1 p.2 + subcubePotential γ Y J +
                    (pb.depth : ℝ) * (1 + 1 / Real.log 2)) := by
          intro p
          by_cases hp : p ∈ parts
          · obtain ⟨hpne, _, hpfix, hpspread⟩ := hp_v p hp
            obtain ⟨T, hT⟩ := ihb p.1 Y p.2 J ⟨hpne, hYne, hpfix, hYfix, hpspread, hYsp⟩
            exact ⟨T, fun _ => hT⟩
          · exact ⟨.leaf X Y I J (pb.run (fun _ => false) (fun _ => false)), fun h => absurd h hp⟩
        let mkT (p : Finset (ι → Bool) × Finset ι) : SubcubeTree ι Z := Classical.choose (hmk p)
        let cs := parts.map mkT
        have hmk_spec : ∀ p ∈ parts,
            (mkT p).rootX = p.1 ∧ (mkT p).rootY = Y ∧ (mkT p).rootI = p.2 ∧ (mkT p).rootJ = J ∧
            (mkT p).IsValid γ ∧ (mkT p).AgreesWith pb ∧
            (mkT p).leafSum (fun Xl Yl Il Jl _ =>
              ((Xl.card * Yl.card : ℕ) : ℝ) *
                (subcubePotential γ Xl Il + subcubePotential γ Yl Jl)) ≤
            ((p.1.card * Y.card : ℕ) : ℝ) *
              (subcubePotential γ p.1 p.2 + subcubePotential γ Y J +
                (pb.depth : ℝ) * (1 + 1 / Real.log 2)) :=
          fun p hp => Classical.choose_spec (hmk p) hp
        refine ⟨cs, ?_, ?_, ?_, ?_⟩
        · intro c hc
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
          obtain ⟨hX', hY', hI', hJ', hv, hag, _⟩ := hmk_spec p hp
          exact ⟨hv, hY', hJ', hI' ▸ (hp_v p hp).2.1, hag, hX' ▸ hp_sub p hp⟩
        · intro x hx
          obtain ⟨p, hp, hxp⟩ := hp_cov x hx
          exact ⟨mkT p, List.mem_map.mpr ⟨p, hp, rfl⟩, (hmk_spec p hp).1 ▸ hxp⟩
        · rw [List.pairwise_map]
          exact hp_disj.imp_of_mem fun {p₁ p₂} hp₁ hp₂ hd => by
            rw [(hmk_spec p₁ hp₁).1, (hmk_spec p₂ hp₂).1]; exact hd
        · simp only [cs, List.map_map, hXb_ne, ↓reduceIte]
          have hsum_le : (parts.map fun p => (mkT p).leafSum (fun Xl Yl Il Jl _ =>
              ((Xl.card * Yl.card : ℕ) : ℝ) *
                (subcubePotential γ Xl Il + subcubePotential γ Yl Jl))).sum ≤
              (parts.map fun p => ((p.1.card * Y.card : ℕ) : ℝ) *
                (subcubePotential γ p.1 p.2 + subcubePotential γ Y J +
                  (pb.depth : ℝ) * (1 + 1 / Real.log 2))).sum := by
            refine list_map_sum_le parts _ _ ?_
            intro p hp; exact (hmk_spec p hp).2.2.2.2.2.2
          have hsum_Xb : (parts.map fun p => (p.1.card : ℝ)).sum = (Xb.card : ℝ) := by
            have h1 := list_foldr_union_card_eq_sum (parts.map Prod.fst) Xb
              (fun x hx => by
                obtain ⟨q, hq, hxq⟩ := hp_cov x hx
                exact ⟨q.1, List.mem_map.mpr ⟨q, hq, rfl⟩, hxq⟩)
              (fun A hA => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hA; exact hp_sub q hq)
              (List.pairwise_map.mpr hp_disj)
            rw [List.map_map] at h1
            exact h1
          have hfact := parts_weighted_sum_left parts Y.card (subcubePotential γ)
            (subcubePotential γ Y J) ((pb.depth : ℝ) * (1 + 1 / Real.log 2))
          rw [hfact, hsum_Xb] at hsum_le
          have hmul_pot := mul_le_mul_of_nonneg_left hp_pot (by positivity : (0 : ℝ) ≤ (Y.card : ℝ))
          change (parts.map fun p => (mkT p).leafSum (fun Xl Yl Il Jl _ =>
            ((Xl.card * Yl.card : ℕ) : ℝ) *
              (subcubePotential γ Xl Il + subcubePotential γ Yl Jl))).sum ≤ _
          have hrhs : (Y.card : ℝ) * (Xb.card : ℝ) * (subcubePotential γ Xb I + 1 / Real.log 2) +
              (Y.card : ℝ) * (Xb.card : ℝ) *
                (subcubePotential γ Y J + (pb.depth : ℝ) * (1 + 1 / Real.log 2)) =
              ((Xb.card * Y.card : ℕ) : ℝ) *
                (subcubePotential γ Xb I + subcubePotential γ Y J +
                  (1 / Real.log 2) + (pb.depth : ℝ) * (1 + 1 / Real.log 2)) := by
            push_cast; ring
          linarith
      · have hemp : Xb = ∅ := Finset.not_nonempty_iff_eq_empty.mp hXb_ne
        subst hemp
        exact ⟨[], by simp, by simp, List.Pairwise.nil, by simp⟩
    obtain ⟨cs₀, hcs₀_v, hcs₀_cov, hcs₀_disj, hcs₀_pot⟩ :=
      hbranch false X₀ p₀ ih₀ (Finset.filter_subset _ _) (fun x hx => (Finset.mem_filter.mp hx).2)
    obtain ⟨cs₁, hcs₁_v, hcs₁_cov, hcs₁_disj, hcs₁_pot⟩ :=
      hbranch true X₁ p₁ ih₁ (Finset.filter_subset _ _) (fun x hx => (Finset.mem_filter.mp hx).2)
    let cs := cs₀ ++ cs₁
    refine ⟨.splitX X Y I J cs, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · unfold SubcubeTree.IsValid
      refine ⟨hsub, ?_, ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with hc0 | hc1
        · obtain ⟨hv, hY', hJ', hI', _, _⟩ := hcs₀_v c hc0
          exact ⟨hv, hY', hJ', hI'⟩
        · obtain ⟨hv, hY', hJ', hI', _, _⟩ := hcs₁_v c hc1
          exact ⟨hv, hY', hJ', hI'⟩
      · intro x hx
        cases hsend : send x
        · obtain ⟨c, hc, hxc⟩ := hcs₀_cov x (Finset.mem_filter.mpr ⟨hx, hsend⟩)
          exact ⟨c, List.mem_append_left cs₁ hc, hxc⟩
        · obtain ⟨c, hc, hxc⟩ := hcs₁_cov x (Finset.mem_filter.mpr ⟨hx, hsend⟩)
          exact ⟨c, List.mem_append_right cs₀ hc, hxc⟩
      · intro c hc
        rcases List.mem_append.mp hc with hc0 | hc1
        · exact (hcs₀_v c hc0).2.2.2.2.2.trans (Finset.filter_subset _ _)
        · exact (hcs₁_v c hc1).2.2.2.2.2.trans (Finset.filter_subset _ _)
      · rw [List.pairwise_append]
        refine ⟨hcs₀_disj, hcs₁_disj, fun c₀ hc₀ c₁ hc₁ => ?_⟩
        exact Disjoint.mono (hcs₀_v c₀ hc₀).2.2.2.2.2
          (hcs₁_v c₁ hc₁).2.2.2.2.2 hXdisj
    · unfold SubcubeTree.AgreesWith
      intro c hc
      rcases List.mem_append.mp hc with hc0 | hc1
      · exact subcubeTree_lift_alice send p₀ p₁ false p₀ rfl X₀
          (fun x hx => (Finset.mem_filter.mp hx).2) c (hcs₀_v c hc0).1
          (hcs₀_v c hc0).2.2.2.2.1 (hcs₀_v c hc0).2.2.2.2.2
      · exact subcubeTree_lift_alice send p₀ p₁ true p₁ rfl X₁
          (fun x hx => (Finset.mem_filter.mp hx).2) c (hcs₁_v c hc1).1
          (hcs₁_v c hc1).2.2.2.2.1 (hcs₁_v c hc1).2.2.2.2.2
    · have hsplit_pot :
          (X₀.card : ℝ) * (if X₀.Nonempty then subcubePotential γ X₀ I else 0) +
          (X₁.card : ℝ) * (if X₁.Nonempty then subcubePotential γ X₁ I else 0) ≤
          (X.card : ℝ) * (subcubePotential γ X I + 1) := by
        by_cases h0 : X₀.Nonempty
        · by_cases h1 : X₁.Nonempty
          · simp only [h0, h1, ↓reduceIte]
            have ha : (0 : ℝ) < (X₀.card : ℝ) := by exact_mod_cast h0.card_pos
            have hb : (0 : ℝ) < (X₁.card : ℝ) := by exact_mod_cast h1.card_pos
            have hXeq : (X₀.card : ℝ) + (X₁.card : ℝ) = (X.card : ℝ) := by exact_mod_cast hXcard
            have hent := binary_entropy_le_one ha hb
            rw [hXeq] at hent
            have hlog0 : Real.logb 2 ((X.card : ℝ) / (X₀.card : ℝ)) =
                Real.logb 2 (X.card : ℝ) - Real.logb 2 (X₀.card : ℝ) :=
              Real.logb_div (by linarith) ha.ne'
            have hlog1 : Real.logb 2 ((X.card : ℝ) / (X₁.card : ℝ)) =
                Real.logb 2 (X.card : ℝ) - Real.logb 2 (X₁.card : ℝ) :=
              Real.logb_div (by linarith) hb.ne'
            unfold subcubePotential
            rw [hlog0, hlog1] at hent
            have hexp :
                (X₀.card : ℝ) * ((Fintype.card ι : ℝ) - γ * (I.card : ℝ) -
                  Real.logb 2 (X₀.card : ℝ)) +
                (X₁.card : ℝ) * ((Fintype.card ι : ℝ) - γ * (I.card : ℝ) -
                  Real.logb 2 (X₁.card : ℝ)) =
                ((X₀.card : ℝ) + (X₁.card : ℝ)) * ((Fintype.card ι : ℝ) - γ * (I.card : ℝ)) -
                  ((X₀.card : ℝ) * Real.logb 2 (X₀.card : ℝ) +
                    (X₁.card : ℝ) * Real.logb 2 (X₁.card : ℝ)) := by
              ring
            have hexp2 :
                (X.card : ℝ) * ((Fintype.card ι : ℝ) - γ * (I.card : ℝ) - Real.logb 2 (X.card : ℝ) +
                  1) =
                (X.card : ℝ) * ((Fintype.card ι : ℝ) - γ * (I.card : ℝ)) -
                  ((X₀.card : ℝ) + (X₁.card : ℝ)) * Real.logb 2 (X.card : ℝ) + (X.card : ℝ) := by
              rw [← hXeq]; ring
            rw [hexp, hexp2, hXeq]
            linarith
          · have h1e : X₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1
            have h0eq : X₀ = X := by rw [← hXunion, h1e, Finset.union_empty]
            rw [h1e, h0eq]; simp only [hXne, ↓reduceIte, Finset.not_nonempty_empty,
              Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
            linarith [show (0 : ℝ) ≤ (X.card : ℝ) by positivity]
        · have h0e : X₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
          have h1eq : X₁ = X := by rw [← hXunion, h0e, Finset.empty_union]
          rw [h0e, h1eq]; simp only [hXne, ↓reduceIte, Finset.not_nonempty_empty,
            Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
          linarith [show (0 : ℝ) ≤ (X.card : ℝ) by positivity]
      simp only [SubcubeTree.leafSum, cs, List.map_append, List.sum_append]
      have hdepth_a : (Protocol.alice send p₀ p₁).depth = max p₀.depth p₁.depth + 1 := rfl
      rw [hdepth_a, Nat.cast_add, Nat.cast_one]
      have hcomb := combine_binary_potentials_left (m := Y.card) hXcard hsplit_pot
        (ψ := subcubePotential γ Y J) (d₀ := p₀.depth) (d₁ := p₁.depth)
      exact (add_le_add hcs₀_pot hcs₁_pot).trans hcomb
  | bob send p₀ p₁ ih₀ ih₁ =>
    intro X Y I J hsub
    obtain ⟨hXne, hYne, hXfix, hYfix, hXsp, hYsp⟩ := hsub
    have hsub : IsSubcubeLike γ X Y I J := ⟨hXne, hYne, hXfix, hYfix, hXsp, hYsp⟩
    let Y₀ : Finset (ι → Bool) := Y.filter fun y => send y = false
    let Y₁ : Finset (ι → Bool) := Y.filter fun y => send y = true
    have hYdisj : Disjoint Y₀ Y₁ := by
      rw [Finset.disjoint_left]
      intro y hy0 hy1
      have h0 := (Finset.mem_filter.mp hy0).2
      have h1 := (Finset.mem_filter.mp hy1).2
      rw [h0] at h1; exact nomatch h1
    have hYunion : Y₀ ∪ Y₁ = Y := by
      ext y; simp only [Y₀, Y₁, Finset.mem_union, Finset.mem_filter]
      cases send y <;> simp
    have hYcard : Y₀.card + Y₁.card = Y.card := by
      rw [← Finset.card_union_of_disjoint hYdisj, hYunion]
    have hbranch : ∀ (b : Bool) (Yb : Finset (ι → Bool)) (pb : Protocol (ι → Bool) (ι → Bool) Z),
        (∀ X' Y' I' J', IsSubcubeLike γ X' Y' I' J' →
          ∃ T : SubcubeTree ι Z, T.rootX = X' ∧ T.rootY = Y' ∧ T.rootI = I' ∧ T.rootJ = J' ∧
            T.IsValid γ ∧ T.AgreesWith pb ∧
            T.leafSum (fun Xl Yl Il Jl _ =>
              ((Xl.card * Yl.card : ℕ) : ℝ) *
                (subcubePotential γ Xl Il + subcubePotential γ Yl Jl)) ≤
            ((X'.card * Y'.card : ℕ) : ℝ) *
              (subcubePotential γ X' I' + subcubePotential γ Y' J' +
                (pb.depth : ℝ) * (1 + 1 / Real.log 2))) →
        Yb ⊆ Y → (∀ y ∈ Yb, send y = b) →
        ∃ cs : List (SubcubeTree ι Z),
          (∀ c ∈ cs, c.IsValid γ ∧ c.rootX = X ∧ c.rootI = I ∧ J ⊆ c.rootJ ∧
            c.AgreesWith pb ∧ c.rootY ⊆ Yb) ∧
          (∀ y ∈ Yb, ∃ c ∈ cs, y ∈ c.rootY) ∧
          cs.Pairwise (fun c₁ c₂ => Disjoint c₁.rootY c₂.rootY) ∧
          (cs.map (SubcubeTree.leafSum fun Xl Yl Il Jl _ =>
            ((Xl.card * Yl.card : ℕ) : ℝ) *
              (subcubePotential γ Xl Il + subcubePotential γ Yl Jl))).sum ≤
          ((X.card * Yb.card : ℕ) : ℝ) *
            (subcubePotential γ X I + (if Yb.Nonempty then subcubePotential γ Yb J else 0) +
              (1 / Real.log 2) + (pb.depth : ℝ) * (1 + 1 / Real.log 2)) := by
      intro b Yb pb ihb hYb_sub _
      by_cases hYb_ne : Yb.Nonempty
      · have hYb_fix : IsFixedOn Yb J := fun y hy y' hy' j hj =>
          hYfix y (hYb_sub hy) y' (hYb_sub hy') j hj
        obtain ⟨parts, hp_v, hp_cov, hp_sub, hp_disj, hp_pot⟩ :=
          exists_densityRestoring_partition _hγ0 J Yb.card Yb le_rfl hYb_ne hYb_fix
        have hmk : ∀ p : Finset (ι → Bool) × Finset ι,
            ∃ T : SubcubeTree ι Z,
              p ∈ parts →
                T.rootX = X ∧ T.rootY = p.1 ∧ T.rootI = I ∧ T.rootJ = p.2 ∧
                T.IsValid γ ∧ T.AgreesWith pb ∧
                T.leafSum (fun Xl Yl Il Jl _ =>
                  ((Xl.card * Yl.card : ℕ) : ℝ) *
                    (subcubePotential γ Xl Il + subcubePotential γ Yl Jl)) ≤
                ((X.card * p.1.card : ℕ) : ℝ) *
                  (subcubePotential γ X I + subcubePotential γ p.1 p.2 +
                    (pb.depth : ℝ) * (1 + 1 / Real.log 2)) := by
          intro p
          by_cases hp : p ∈ parts
          · obtain ⟨hpne, _, hpfix, hpspread⟩ := hp_v p hp
            obtain ⟨T, hT⟩ := ihb X p.1 I p.2 ⟨hXne, hpne, hXfix, hpfix, hXsp, hpspread⟩
            exact ⟨T, fun _ => hT⟩
          · exact ⟨.leaf X Y I J (pb.run (fun _ => false) (fun _ => false)), fun h => absurd h hp⟩
        let mkT (p : Finset (ι → Bool) × Finset ι) : SubcubeTree ι Z := Classical.choose (hmk p)
        let cs := parts.map mkT
        have hmk_spec : ∀ p ∈ parts,
            (mkT p).rootX = X ∧ (mkT p).rootY = p.1 ∧ (mkT p).rootI = I ∧ (mkT p).rootJ = p.2 ∧
            (mkT p).IsValid γ ∧ (mkT p).AgreesWith pb ∧
            (mkT p).leafSum (fun Xl Yl Il Jl _ =>
              ((Xl.card * Yl.card : ℕ) : ℝ) *
                (subcubePotential γ Xl Il + subcubePotential γ Yl Jl)) ≤
            ((X.card * p.1.card : ℕ) : ℝ) *
              (subcubePotential γ X I + subcubePotential γ p.1 p.2 +
                (pb.depth : ℝ) * (1 + 1 / Real.log 2)) :=
          fun p hp => Classical.choose_spec (hmk p) hp
        refine ⟨cs, ?_, ?_, ?_, ?_⟩
        · intro c hc
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
          obtain ⟨hX', hY', hI', hJ', hv, hag, _⟩ := hmk_spec p hp
          exact ⟨hv, hX', hI', hJ' ▸ (hp_v p hp).2.1, hag, hY' ▸ hp_sub p hp⟩
        · intro y hy
          obtain ⟨p, hp, hyp⟩ := hp_cov y hy
          exact ⟨mkT p, List.mem_map.mpr ⟨p, hp, rfl⟩, (hmk_spec p hp).2.1 ▸ hyp⟩
        · rw [List.pairwise_map]
          exact hp_disj.imp_of_mem fun {p₁ p₂} hp₁ hp₂ hd => by
            rw [(hmk_spec p₁ hp₁).2.1, (hmk_spec p₂ hp₂).2.1]; exact hd
        · simp only [cs, List.map_map, hYb_ne, ↓reduceIte]
          have hsum_le : (parts.map fun p => (mkT p).leafSum (fun Xl Yl Il Jl _ =>
              ((Xl.card * Yl.card : ℕ) : ℝ) *
                (subcubePotential γ Xl Il + subcubePotential γ Yl Jl))).sum ≤
              (parts.map fun p => ((X.card * p.1.card : ℕ) : ℝ) *
                (subcubePotential γ X I + subcubePotential γ p.1 p.2 +
                  (pb.depth : ℝ) * (1 + 1 / Real.log 2))).sum := by
            refine list_map_sum_le parts _ _ ?_
            intro p hp; exact (hmk_spec p hp).2.2.2.2.2.2
          have hsum_Yb : (parts.map fun p => (p.1.card : ℝ)).sum = (Yb.card : ℝ) := by
            have h1 := list_foldr_union_card_eq_sum (parts.map Prod.fst) Yb
              (fun y hy => by
                obtain ⟨q, hq, hyq⟩ := hp_cov y hy
                exact ⟨q.1, List.mem_map.mpr ⟨q, hq, rfl⟩, hyq⟩)
              (fun A hA => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hA; exact hp_sub q hq)
              (List.pairwise_map.mpr hp_disj)
            rw [List.map_map] at h1
            exact h1
          have hfact := parts_weighted_sum_right parts X.card (subcubePotential γ)
            (subcubePotential γ X I) ((pb.depth : ℝ) * (1 + 1 / Real.log 2))
          rw [hfact, hsum_Yb] at hsum_le
          have hmul_pot := mul_le_mul_of_nonneg_left hp_pot (by positivity : (0 : ℝ) ≤ (X.card : ℝ))
          change (parts.map fun p => (mkT p).leafSum (fun Xl Yl Il Jl _ =>
            ((Xl.card * Yl.card : ℕ) : ℝ) *
              (subcubePotential γ Xl Il + subcubePotential γ Yl Jl))).sum ≤ _
          have hrhs : (X.card : ℝ) * (Yb.card : ℝ) * (subcubePotential γ Yb J + 1 / Real.log 2) +
              (X.card : ℝ) * (Yb.card : ℝ) *
                (subcubePotential γ X I + (pb.depth : ℝ) * (1 + 1 / Real.log 2)) =
              ((X.card * Yb.card : ℕ) : ℝ) *
                (subcubePotential γ X I + subcubePotential γ Yb J +
                  (1 / Real.log 2) + (pb.depth : ℝ) * (1 + 1 / Real.log 2)) := by
            push_cast; ring
          linarith
      · have hemp : Yb = ∅ := Finset.not_nonempty_iff_eq_empty.mp hYb_ne
        subst hemp
        exact ⟨[], by simp, by simp, List.Pairwise.nil, by simp⟩
    obtain ⟨cs₀, hcs₀_v, hcs₀_cov, hcs₀_disj, hcs₀_pot⟩ :=
      hbranch false Y₀ p₀ ih₀ (Finset.filter_subset _ _) (fun y hy => (Finset.mem_filter.mp hy).2)
    obtain ⟨cs₁, hcs₁_v, hcs₁_cov, hcs₁_disj, hcs₁_pot⟩ :=
      hbranch true Y₁ p₁ ih₁ (Finset.filter_subset _ _) (fun y hy => (Finset.mem_filter.mp hy).2)
    let cs := cs₀ ++ cs₁
    refine ⟨.splitY X Y I J cs, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · unfold SubcubeTree.IsValid
      refine ⟨hsub, ?_, ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with hc0 | hc1
        · obtain ⟨hv, hX', hI', hJ', _, _⟩ := hcs₀_v c hc0
          exact ⟨hv, hX', hI', hJ'⟩
        · obtain ⟨hv, hX', hI', hJ', _, _⟩ := hcs₁_v c hc1
          exact ⟨hv, hX', hI', hJ'⟩
      · intro y hy
        cases hsend : send y
        · obtain ⟨c, hc, hyc⟩ := hcs₀_cov y (Finset.mem_filter.mpr ⟨hy, hsend⟩)
          exact ⟨c, List.mem_append_left cs₁ hc, hyc⟩
        · obtain ⟨c, hc, hyc⟩ := hcs₁_cov y (Finset.mem_filter.mpr ⟨hy, hsend⟩)
          exact ⟨c, List.mem_append_right cs₀ hc, hyc⟩
      · intro c hc
        rcases List.mem_append.mp hc with hc0 | hc1
        · exact (hcs₀_v c hc0).2.2.2.2.2.trans (Finset.filter_subset _ _)
        · exact (hcs₁_v c hc1).2.2.2.2.2.trans (Finset.filter_subset _ _)
      · rw [List.pairwise_append]
        refine ⟨hcs₀_disj, hcs₁_disj, fun c₀ hc₀ c₁ hc₁ => ?_⟩
        exact Disjoint.mono (hcs₀_v c₀ hc₀).2.2.2.2.2
          (hcs₁_v c₁ hc₁).2.2.2.2.2 hYdisj
    · unfold SubcubeTree.AgreesWith
      intro c hc
      rcases List.mem_append.mp hc with hc0 | hc1
      · exact subcubeTree_lift_bob send p₀ p₁ false p₀ rfl Y₀
          (fun y hy => (Finset.mem_filter.mp hy).2) c (hcs₀_v c hc0).1
          (hcs₀_v c hc0).2.2.2.2.1 (hcs₀_v c hc0).2.2.2.2.2
      · exact subcubeTree_lift_bob send p₀ p₁ true p₁ rfl Y₁
          (fun y hy => (Finset.mem_filter.mp hy).2) c (hcs₁_v c hc1).1
          (hcs₁_v c hc1).2.2.2.2.1 (hcs₁_v c hc1).2.2.2.2.2
    · have hsplit_pot :
          (Y₀.card : ℝ) * (if Y₀.Nonempty then subcubePotential γ Y₀ J else 0) +
          (Y₁.card : ℝ) * (if Y₁.Nonempty then subcubePotential γ Y₁ J else 0) ≤
          (Y.card : ℝ) * (subcubePotential γ Y J + 1) := by
        by_cases h0 : Y₀.Nonempty
        · by_cases h1 : Y₁.Nonempty
          · simp only [h0, h1, ↓reduceIte]
            have ha : (0 : ℝ) < (Y₀.card : ℝ) := by exact_mod_cast h0.card_pos
            have hb : (0 : ℝ) < (Y₁.card : ℝ) := by exact_mod_cast h1.card_pos
            have hYeq : (Y₀.card : ℝ) + (Y₁.card : ℝ) = (Y.card : ℝ) := by exact_mod_cast hYcard
            have hent := binary_entropy_le_one ha hb
            rw [hYeq] at hent
            have hlog0 : Real.logb 2 ((Y.card : ℝ) / (Y₀.card : ℝ)) =
                Real.logb 2 (Y.card : ℝ) - Real.logb 2 (Y₀.card : ℝ) :=
              Real.logb_div (by linarith) ha.ne'
            have hlog1 : Real.logb 2 ((Y.card : ℝ) / (Y₁.card : ℝ)) =
                Real.logb 2 (Y.card : ℝ) - Real.logb 2 (Y₁.card : ℝ) :=
              Real.logb_div (by linarith) hb.ne'
            unfold subcubePotential
            rw [hlog0, hlog1] at hent
            have hexp :
                (Y₀.card : ℝ) * ((Fintype.card ι : ℝ) - γ * (J.card : ℝ) -
                  Real.logb 2 (Y₀.card : ℝ)) +
                (Y₁.card : ℝ) * ((Fintype.card ι : ℝ) - γ * (J.card : ℝ) -
                  Real.logb 2 (Y₁.card : ℝ)) =
                ((Y₀.card : ℝ) + (Y₁.card : ℝ)) * ((Fintype.card ι : ℝ) - γ * (J.card : ℝ)) -
                  ((Y₀.card : ℝ) * Real.logb 2 (Y₀.card : ℝ) +
                    (Y₁.card : ℝ) * Real.logb 2 (Y₁.card : ℝ)) := by
              ring
            have hexp2 :
                (Y.card : ℝ) * ((Fintype.card ι : ℝ) - γ * (J.card : ℝ) - Real.logb 2 (Y.card : ℝ) +
                  1) =
                (Y.card : ℝ) * ((Fintype.card ι : ℝ) - γ * (J.card : ℝ)) -
                  ((Y₀.card : ℝ) + (Y₁.card : ℝ)) * Real.logb 2 (Y.card : ℝ) + (Y.card : ℝ) := by
              rw [← hYeq]; ring
            rw [hexp, hexp2, hYeq]
            linarith
          · have h1e : Y₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1
            have h0eq : Y₀ = Y := by rw [← hYunion, h1e, Finset.union_empty]
            rw [h1e, h0eq]; simp only [hYne, ↓reduceIte, Finset.not_nonempty_empty,
              Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
            linarith [show (0 : ℝ) ≤ (Y.card : ℝ) by positivity]
        · have h0e : Y₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
          have h1eq : Y₁ = Y := by rw [← hYunion, h0e, Finset.empty_union]
          rw [h0e, h1eq]; simp only [hYne, ↓reduceIte, Finset.not_nonempty_empty,
            Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
          linarith [show (0 : ℝ) ≤ (Y.card : ℝ) by positivity]
      simp only [SubcubeTree.leafSum, cs, List.map_append, List.sum_append]
      have hdepth_b : (Protocol.bob send p₀ p₁).depth = max p₀.depth p₁.depth + 1 := rfl
      rw [hdepth_b, Nat.cast_add, Nat.cast_one]
      have hcomb := combine_binary_potentials_right (m := X.card) hYcard hsplit_pot
        (ψ := subcubePotential γ X I) (d₀ := p₀.depth) (d₁ := p₁.depth)
      exact (add_le_add hcs₀_pot hcs₁_pot).trans hcomb

/-- Every deterministic communication protocol `P` on
`(ι → Bool) × (ι → Bool)` of depth `c` admits, for any `0 ≤ γ < 1`, a valid `γ`-subcube-like
rectangle partition tree `T` starting at `(univ, univ, ∅, ∅)` that agrees with `P` at every leaf
and satisfies `𝔼[|I_ℓ| + |J_ℓ|] ≤ 3 * c / (1 - γ)`. (Truncating at `d = ⌈3 c / ((1 - γ) ε)⌉`
immediately gives disagreement probability `≤ ε` by Markov's inequality.) -/
theorem protocol_to_subcubeTree {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : Protocol (ι → Bool) (ι → Bool) Z) :
    ∃ T : SubcubeTree ι Z,
      T.rootX = Finset.univ ∧ T.rootY = Finset.univ ∧ T.rootI = ∅ ∧ T.rootJ = ∅ ∧
      T.IsValid γ ∧ T.AgreesWith P ∧
      T.totalFixedWeight ≤
        ((Fintype.card (ι → Bool) * Fintype.card (ι → Bool) : ℕ) : ℝ) *
          (3 * (P.depth : ℝ) / (1 - γ)) := by
  have huniv_ne : (Finset.univ : Finset (ι → Bool)).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  have huniv_spread : IsGammaSpreadOn γ (Finset.univ : Finset (ι → Bool)) (Finset.univ \ ∅) := by
    intro S _ a
    have hS_le : S.card ≤ Fintype.card ι := Finset.card_le_univ S
    have hcard_univ : ((Finset.univ : Finset (ι → Bool)).card : ℝ) = (2 : ℝ) ^ (Fintype.card ι) :=
      by simp
    rw [hcard_univ]
    refine le_trans (Nat.cast_le.mpr (card_le_two_pow_of_isFixedOn (K := S)
      fun x hx x' hx' i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
        exact (hx i hi).trans (hx' i hi).symm)) ?_
    calc ((2 ^ (Fintype.card ι - S.card) : ℕ) : ℝ)
        = (2 : ℝ) ^ (Fintype.card ι - S.card) := by push_cast; rfl
      _ = (2 : ℝ) ^ (((Fintype.card ι : ℝ) - (S.card : ℝ))) := by
          rw [← Real.rpow_natCast, Nat.cast_sub hS_le]
      _ ≤ (2 : ℝ) ^ ((Fintype.card ι : ℝ) - γ * (S.card : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          nlinarith [show (0 : ℝ) ≤ (S.card : ℝ) by positivity]
      _ = (2 : ℝ) ^ (Fintype.card ι) * (2 : ℝ) ^ (-(γ * (S.card : ℝ))) := by
          rw [← Real.rpow_natCast (2 : ℝ) (Fintype.card ι),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          rfl
  have hroot_sub : IsSubcubeLike γ Finset.univ Finset.univ ∅ ∅ :=
    ⟨huniv_ne, huniv_ne, by simp [IsFixedOn], by simp [IsFixedOn], huniv_spread, huniv_spread⟩
  obtain ⟨T, hX, hY, hI, hJ, hvalid, hag, hpot⟩ :=
    protocol_to_subcubeTree_aux hγ0 P Finset.univ Finset.univ ∅ ∅ hroot_sub
  refine ⟨T, hX, hY, hI, hJ, hvalid, hag, ?_⟩
  have hfw_le := subcubeTree_totalFixedWeight_le_potential (ι := ι) (Z := Z) (γ := γ) T hvalid
  have hpot_root : subcubePotential γ (Finset.univ : Finset (ι → Bool)) ∅ = 0 := by
    unfold subcubePotential
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, sub_self]
  rw [hpot_root, zero_add, zero_add] at hpot
  have hln2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have hlog := Real.log_lt_log (Real.exp_pos 1) hexp1
    rw [Real.log_exp, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at hlog
    push_cast at hlog; linarith
  have h1ln_le3 : 1 + 1 / Real.log 2 ≤ 3 := by
    have : 1 / Real.log 2 ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have h1 := hfw_le
  have htot : (1 - γ) * T.totalFixedWeight ≤
      ((Fintype.card (ι → Bool) * Fintype.card (ι → Bool) : ℕ) : ℝ) * (3 * (P.depth : ℝ)) := by
    have hcard_u : (Finset.univ : Finset (ι → Bool)).card = Fintype.card (ι → Bool) :=
      Finset.card_univ
    rw [hcard_u] at hpot
    refine h1.trans (hpot.trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [show (0 : ℝ) ≤ (P.depth : ℝ) by positivity]
  rw [show ((Fintype.card (ι → Bool) * Fintype.card (ι → Bool) : ℕ) : ℝ) *
      (3 * (P.depth : ℝ) / (1 - γ)) =
      (((Fintype.card (ι → Bool) * Fintype.card (ι → Bool) : ℕ) : ℝ) * (3 * (P.depth : ℝ))) /
        (1 - γ) by ring,
    le_div_iff₀ (by linarith : 0 < 1 - γ)]
  linarith [htot]

end CslibFrontier.Computability.Communication
