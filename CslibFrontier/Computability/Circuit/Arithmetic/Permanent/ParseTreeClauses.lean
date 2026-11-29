module

public import CslibFrontier.Computability.Circuit.Arithmetic.ClauseSum
public import CslibFrontier.Computability.Circuit.Arithmetic.VNP
public import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.AffineElimination
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Parse-Tree Clause System for Boolean Sums of Arithmetic Circuits

Defines the interval parse-tree domain (`IntIdx`, `PTDom`, `PTFib`), clause system (`PTClause`,
`ptLits`, `ptWeight`), bounded-fuel reachability (`IsReachableFrom`, `AllSpawned`), literal-count
bounds (`card_ptDomSigma_le`, `sum_card_ptLits_le`), and clause-factorization lemmas expressing
Boolean sums of bounded-degree arithmetic circuits as polynomial-size clause sums.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Cslib.Circuits Cslib.Circuits.Arithmetic Finset MvPolynomial


section ParseTreeClauseSum

/-- Nonempty half-open subintervals `[a, b)` of `{0, …, d - 1}`. -/
abbrev IntIdx (d : ℕ) : Type :=
  { ab : Fin (d + 1) × Fin (d + 1) // ab.1.1 < ab.2.1 }

/-- Length `b - a` of a nonempty half-open interval `I = [a, b)`. -/
@[expose] def IntIdx.len {d : ℕ} (I : IntIdx d) : ℕ := I.1.2.1 - I.1.1.1

/-- Length characterization `I.len = I.1.2.1 - I.1.1.1`. -/
theorem IntIdx.len_eq {d : ℕ} (I : IntIdx d) : I.len = I.1.2.1 - I.1.1.1 := rfl

/-- Every interval `I : IntIdx d` has positive length `1 ≤ I.len`. -/
theorem IntIdx.one_le_len {d : ℕ} (I : IntIdx d) : 1 ≤ I.len := by
  have := I.2; unfold IntIdx.len; omega

/-- Every interval `I : IntIdx d` has length at most `d`. -/
theorem IntIdx.len_le {d : ℕ} (I : IntIdx d) : I.len ≤ d := by
  have := I.1.2.2; unfold IntIdx.len; omega

/-- Left child subinterval `[a, a + r₁ + 1)` obtained by splitting `I = [a, b)` at `r₁ + 1`. -/
@[expose] def IntIdx.leftChild {d : ℕ} (I : IntIdx d) (r₁ : Fin d) (h : r₁.1 + 1 < I.len) :
    IntIdx d :=
  ⟨(I.1.1, ⟨I.1.1.1 + (r₁.1 + 1), by have := I.1.2.2; unfold IntIdx.len at h; omega⟩), by
    dsimp only; omega⟩

/-- Right child subinterval `[a + r₁ + 1, b)` obtained by splitting `I = [a, b)` at `r₁ + 1`. -/
@[expose] def IntIdx.rightChild {d : ℕ} (I : IntIdx d) (r₁ : Fin d) (h : r₁.1 + 1 < I.len) :
    IntIdx d :=
  ⟨(⟨I.1.1.1 + (r₁.1 + 1), by have := I.1.2.2; unfold IntIdx.len at h; omega⟩, I.1.2), by
    dsimp only; unfold IntIdx.len at h; omega⟩

/-- Length of `I.leftChild r₁ h` is `r₁ + 1`. -/
theorem IntIdx.len_leftChild {d : ℕ} (I : IntIdx d) (r₁ : Fin d) (h : r₁.1 + 1 < I.len) :
    (I.leftChild r₁ h).len = r₁.1 + 1 := by
  simp only [IntIdx.len, IntIdx.leftChild]; omega

/-- Length of `I.rightChild r₁ h` is `I.len - (r₁ + 1)`. -/
theorem IntIdx.len_rightChild {d : ℕ} (I : IntIdx d) (r₁ : Fin d) (h : r₁.1 + 1 < I.len) :
    (I.rightChild r₁ h).len = I.len - (r₁.1 + 1) := by
  simp only [IntIdx.len, IntIdx.rightChild]; unfold IntIdx.len at h; omega

/-- Parse-tree node label: either an input variable index (`Fin (k + m)`) or an internal
multiplication gate paired with a split offset (`Fin s × Fin d`). -/
abbrev PTLabel (k m s d : ℕ) : Type :=
  Fin (k + m) ⊕ (Fin s × Fin d)

/-- Finite domain indexing the variables of the parse-tree assignment (root degree, Boolean
witness bits, and per-interval parse-tree labels). -/
abbrev PTDom (m d : ℕ) : Type :=
  Unit ⊕ Fin m ⊕ IntIdx d

/-- Fiber type of each coordinate in `PTDom m d`. -/
abbrev PTFib (k m s d : ℕ) : PTDom m d → Type
  | .inl () => Fin (d + 1)
  | .inr (.inl _) => Bool
  | .inr (.inr _) => Option (PTLabel k m s d)

instance instFintypePTFib (k m s d : ℕ) (x : PTDom m d) : Fintype (PTFib k m s d x) := by
  rcases x with ⟨⟩ | _ | _ <;> dsimp only [PTFib] <;> infer_instance

instance instDecidableEqPTFib (k m s d : ℕ) (x : PTDom m d) :
    DecidableEq (PTFib k m s d x) := by
  rcases x with ⟨⟩ | _ | _ <;> dsimp only [PTFib] <;> infer_instance

instance instNonemptyPTFib (k m s d : ℕ) (x : PTDom m d) :
    Nonempty (PTFib k m s d x) := by
  rcases x with ⟨⟩ | _ | _
  · exact ⟨0⟩
  · exact ⟨false⟩
  · exact ⟨none⟩

theorem card_intIdx_le (d : ℕ) : Fintype.card (IntIdx d) ≤ (d + 1) ^ 2 := by
  calc
    Fintype.card (IntIdx d) ≤ Fintype.card (Fin (d + 1) × Fin (d + 1)) :=
      Fintype.card_subtype_le _
    _ = (d + 1) ^ 2 := by simp [sq]

/-- Clause index type for the parse-tree clause sum. -/
inductive PTClause (k m s d : ℕ) : Type
  | rootZero
  | rootActive (r : { r : Fin (d + 1) // 0 < r.1 }) (opt : Option (PTLabel k m s d))
  | leafVar (I : IntIdx d) (p : Fin k)
  | leafBit (I : IntIdx d) (q : Fin m)
  | badSplit (I : IntIdx d) (g : Fin s) (r₁ : Fin d)
  | leftChild (I : IntIdx d) (g : Fin s) (r₁ : Fin d) (opt : Option (PTLabel k m s d))
  | rightChild (I : IntIdx d) (g : Fin s) (r₁ : Fin d) (opt : Option (PTLabel k m s d))
  | unspawned (I : IntIdx d)
  deriving DecidableEq

/-- Equivalence decomposing `PTClause k m s d` into a finite disjoint union of products. -/
@[expose] def ptClauseEquiv (k m s d : ℕ) :
    PTClause k m s d ≃
      Unit ⊕
      ({ r : Fin (d + 1) // 0 < r.1 } × Option (PTLabel k m s d)) ⊕
      (IntIdx d × Fin k) ⊕
      (IntIdx d × Fin m) ⊕
      (IntIdx d × Fin s × Fin d) ⊕
      (IntIdx d × Fin s × Fin d × Option (PTLabel k m s d)) ⊕
      (IntIdx d × Fin s × Fin d × Option (PTLabel k m s d)) ⊕
      IntIdx d where
  toFun
    | .rootZero => .inl ()
    | .rootActive r opt => .inr (.inl (r, opt))
    | .leafVar I p => .inr (.inr (.inl (I, p)))
    | .leafBit I q => .inr (.inr (.inr (.inl (I, q))))
    | .badSplit I g r₁ => .inr (.inr (.inr (.inr (.inl (I, g, r₁)))))
    | .leftChild I g r₁ opt => .inr (.inr (.inr (.inr (.inr (.inl (I, g, r₁, opt))))))
    | .rightChild I g r₁ opt => .inr (.inr (.inr (.inr (.inr (.inr (.inl (I, g, r₁, opt)))))))
    | .unspawned I => .inr (.inr (.inr (.inr (.inr (.inr (.inr I))))))
  invFun
    | .inl () => .rootZero
    | .inr (.inl (r, opt)) => .rootActive r opt
    | .inr (.inr (.inl (I, p))) => .leafVar I p
    | .inr (.inr (.inr (.inl (I, q)))) => .leafBit I q
    | .inr (.inr (.inr (.inr (.inl (I, g, r₁))))) => .badSplit I g r₁
    | .inr (.inr (.inr (.inr (.inr (.inl (I, g, r₁, opt)))))) => .leftChild I g r₁ opt
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (I, g, r₁, opt))))))) => .rightChild I g r₁ opt
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr I)))))) => .unspawned I
  left_inv κ := by cases κ <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | _ <;> rfl

instance instFintypePTClause (k m s d : ℕ) : Fintype (PTClause k m s d) :=
  Fintype.ofEquiv _ (ptClauseEquiv k m s d).symm

/-- Predicate checking whether `P` with split `(g, r₁)` spawns `I` as its left or right child. -/
@[expose] def spawnsChild {d : ℕ} (P I : IntIdx d) (r₁ : Fin d) : Prop :=
  r₁.1 + 1 < P.len ∧
    ((P.1.1 = I.1.1 ∧ P.1.1.1 + (r₁.1 + 1) = I.1.2.1) ∨
     (P.1.1.1 + (r₁.1 + 1) = I.1.1.1 ∧ P.1.2 = I.1.2))

instance instDecidableSpawnsChild {d : ℕ} (P I : IntIdx d) (r₁ : Fin d) :
    Decidable (spawnsChild P I r₁) := by
  unfold spawnsChild
  infer_instance

theorem spawnsChild_iff {d : ℕ} (P I : IntIdx d) (r₁ : Fin d) :
    spawnsChild P I r₁ ↔
      ∃ h : r₁.1 + 1 < P.len, I = P.leftChild r₁ h ∨ I = P.rightChild r₁ h := by
  constructor
  · rintro ⟨h, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨h, Or.inl ?_⟩
      ext
      · exact congrArg Fin.val h1.symm
      · simp [IntIdx.leftChild, h2]
    · refine ⟨h, Or.inr ?_⟩
      ext
      · simp [IntIdx.rightChild, h1]
      · exact congrArg Fin.val h2.symm
  · rintro ⟨h, rfl | rfl⟩
    · exact ⟨h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨h, Or.inr ⟨rfl, rfl⟩⟩

theorem len_lt_of_spawnsChild {d : ℕ} {P I : IntIdx d} {r₁ : Fin d}
    (h : spawnsChild P I r₁) : I.len < P.len := by
  rcases (spawnsChild_iff P I r₁).mp h with ⟨hlt, rfl | rfl⟩ <;>
    simp only [IntIdx.len, IntIdx.leftChild, IntIdx.rightChild] at hlt ⊢ <;> omega

/-- Unified edge weight from wire `w` at degree `len` into label `lbl`. -/
@[expose] def edgeWeight {K : Type*} [CommSemiring K] {k m s d : ℕ}
    (α₁ : Wire (k + m) s → Fin (k + m) → K)
    (α : Wire (k + m) s → ℕ → Fin s → ℕ → K)
    (w : Wire (k + m) s) (len : ℕ) : PTLabel k m s d → K
  | .inl i => if len = 1 then α₁ w i else 0
  | .inr (g, r₁) => if 2 ≤ len ∧ r₁.1 + 1 < len then α w len g (r₁.1 + 1) else 0

/-- Edge weight on a leaf label `.inl i`. -/
theorem edgeWeight_inl {K : Type*} [CommSemiring K] {k m s d : ℕ}
    (α₁ : Wire (k + m) s → Fin (k + m) → K)
    (α : Wire (k + m) s → ℕ → Fin s → ℕ → K)
    (w : Wire (k + m) s) (len : ℕ) (i : Fin (k + m)) :
    edgeWeight (d := d) α₁ α w len (.inl i) = if len = 1 then α₁ w i else 0 := rfl

/-- Edge weight on an internal-node label `.inr (g, r₁)`. -/
theorem edgeWeight_inr {K : Type*} [CommSemiring K] {k m s d : ℕ}
    (α₁ : Wire (k + m) s → Fin (k + m) → K)
    (α : Wire (k + m) s → ℕ → Fin s → ℕ → K)
    (w : Wire (k + m) s) (len : ℕ) (g : Fin s) (r₁ : Fin d) :
    edgeWeight α₁ α w len (.inr (g, r₁)) =
      if 2 ≤ len ∧ r₁.1 + 1 < len then α w len g (r₁.1 + 1) else 0 := rfl

/-- Helper building the literal list of a `PTClause`. -/
@[expose] noncomputable def ptLits {k m s d : ℕ} :
    PTClause k m s d → List ((Empty ⊕ Σ x : PTDom m d, PTFib k m s d x) × Bool)
  | .rootZero =>
    [(.inr ⟨.inl (), (0 : Fin (d + 1))⟩, true)]
  | .rootActive r opt =>
    let I_r : IntIdx d := ⟨(0, r.1), r.2⟩
    [(.inr ⟨.inl (), r.1⟩, true), (.inr ⟨.inr (.inr I_r), opt⟩, true)]
  | .leafVar I p =>
    [(.inr ⟨.inr (.inr I), some (.inl (Fin.castAdd m p))⟩, true)]
  | .leafBit I q =>
    [(.inr ⟨.inr (.inr I), some (.inl (Fin.natAdd k q))⟩, true),
     (.inr ⟨.inr (.inl q), false⟩, true)]
  | .badSplit I g r₁ =>
    [(.inr ⟨.inr (.inr I), some (.inr (g, r₁))⟩, true)]
  | .leftChild I g r₁ opt =>
    if h : r₁.1 + 1 < I.len then
      [(.inr ⟨.inr (.inr I), some (.inr (g, r₁))⟩, true),
       (.inr ⟨.inr (.inr (I.leftChild r₁ h)), opt⟩, true)]
    else
      [(.inr ⟨.inr (.inr I), some (.inr (g, r₁))⟩, true)]
  | .rightChild I g r₁ opt =>
    if h : r₁.1 + 1 < I.len then
      [(.inr ⟨.inr (.inr I), some (.inr (g, r₁))⟩, true),
       (.inr ⟨.inr (.inr (I.rightChild r₁ h)), opt⟩, true)]
    else
      [(.inr ⟨.inr (.inr I), some (.inr (g, r₁))⟩, true)]
  | .unspawned I =>
    let base : List ((Empty ⊕ Σ x : PTDom m d, PTFib k m s d x) × Bool) :=
      [(.inr ⟨.inr (.inr I), (none : Option (PTLabel k m s d))⟩, false)]
    let rootLit : List ((Empty ⊕ Σ x : PTDom m d, PTFib k m s d x) × Bool) :=
      if I.1.1.1 = 0 then [(.inr ⟨.inl (), I.1.2⟩, false)] else []
    let parentLits : List ((Empty ⊕ Σ x : PTDom m d, PTFib k m s d x) × Bool) :=
      ((Finset.univ : Finset (IntIdx d × Fin s × Fin d)).filter
        fun t ↦ spawnsChild t.1 I t.2.2).toList.map
        fun t ↦ (.inr ⟨.inr (.inr t.1), some (.inr (t.2.1, t.2.2))⟩, false)
    base ++ rootLit ++ parentLits

/-- Helper building the polynomial weight of a `PTClause`. -/
@[expose] noncomputable def ptWeight {K : Type*} [CommSemiring K] {k m s d : ℕ}
    (prog : Program (arithSignature K) (k + m) s) (out : Wire (k + m) s)
    (c0 : Wire (k + m) s → K) (α₁ : Wire (k + m) s → Fin (k + m) → K)
    (α : Wire (k + m) s → ℕ → Fin s → ℕ → K) :
    PTClause k m s d → MvPolynomial (Fin k) K
  | .rootZero => C (c0 out)
  | .rootActive r opt =>
    match opt with
    | none => C 0
    | some lbl => C (edgeWeight α₁ α out r.1.1 lbl)
  | .leafVar _ p => X p
  | .leafBit _ _ => C 0
  | .badSplit I g r₁ =>
    match (prog.lines g).op with
    | .mul => if r₁.1 + 1 < I.len then C 1 else C 0
    | _ => C 0
  | .leftChild I g r₁ opt =>
    if h : r₁.1 + 1 < I.len then
      match prog.lines g with
      | ⟨.mul, ws⟩ =>
        match opt with
        | none => C 0
        | some lbl => C (edgeWeight α₁ α (ws 0) (I.leftChild r₁ h).len lbl)
      | _ => C 1
    else C 1
  | .rightChild I g r₁ opt =>
    if h : r₁.1 + 1 < I.len then
      match prog.lines g with
      | ⟨.mul, ws⟩ =>
        match opt with
        | none => C 0
        | some lbl => C (edgeWeight α₁ α (ws 1) (I.rightChild r₁ h).len lbl)
      | _ => C 1
    else C 1
  | .unspawned _ => C 0

/-- Every `ptLits` literal list is nonempty. -/
theorem ptLits_ne_nil {k m s d : ℕ} (κ : PTClause k m s d) : ptLits κ ≠ [] := by
  cases κ <;> simp [ptLits] <;> split_ifs <;> simp

/-- Every `ptWeight` is either a variable `X p` or a constant `C a`. -/
theorem ptWeight_isVarOrConst {K : Type*} [CommSemiring K] {k m s d : ℕ}
    (prog : Program (arithSignature K) (k + m) s) (out : Wire (k + m) s)
    (c0 : Wire (k + m) s → K) (α₁ : Wire (k + m) s → Fin (k + m) → K)
    (α : Wire (k + m) s → ℕ → Fin s → ℕ → K) (κ : PTClause k m s d) :
    (∃ p : Fin k, ptWeight prog out c0 α₁ α κ = X p) ∨
      ∃ a : K, ptWeight prog out c0 α₁ α κ = C a := by
  cases κ with
  | rootZero => exact Or.inr ⟨_, rfl⟩
  | rootActive r opt => cases opt <;> exact Or.inr ⟨_, rfl⟩
  | leafVar I p => exact Or.inl ⟨p, rfl⟩
  | leafBit I q => exact Or.inr ⟨0, rfl⟩
  | badSplit I g r₁ =>
    simp only [ptWeight]
    cases (prog.lines g).op with
    | mul => split_ifs <;> exact Or.inr ⟨_, rfl⟩
    | _ => exact Or.inr ⟨_, rfl⟩
  | leftChild I g r₁ opt =>
    simp only [ptWeight]
    split_ifs
    · cases hL : prog.lines g with
      | mk op ws => cases op <;> [exact Or.inr ⟨_, rfl⟩; (cases opt <;> exact Or.inr ⟨_, rfl⟩);
          exact Or.inr ⟨_, rfl⟩]
    · exact Or.inr ⟨_, rfl⟩
  | rightChild I g r₁ opt =>
    simp only [ptWeight]
    split_ifs
    · cases hL : prog.lines g with
      | mk op ws => cases op <;> [exact Or.inr ⟨_, rfl⟩; (cases opt <;> exact Or.inr ⟨_, rfl⟩);
          exact Or.inr ⟨_, rfl⟩]
    · exact Or.inr ⟨_, rfl⟩
  | unspawned I => exact Or.inr ⟨0, rfl⟩

/-- Clause contribution of a single clause `κ` under an assignment `g : ∀ x, PTFib k m s d x`. -/
@[expose] noncomputable def ptTerm {K : Type*} [CommSemiring K] {k m s d : ℕ}
    (prog : Program (arithSignature K) (k + m) s) (out : Wire (k + m) s)
    (c0 : Wire (k + m) s → K) (α₁ : Wire (k + m) s → Fin (k + m) → K)
    (α : Wire (k + m) s → ℕ → Fin s → ℕ → K)
    (τ : ∀ x : PTDom m d, PTFib k m s d x) (κ : PTClause k m s d) : MvPolynomial (Fin k) K :=
  if ∀ l ∈ ptLits κ, Sum.elim Empty.elim (Pi.oneHot τ) l.1 = l.2 then
    ptWeight prog out c0 α₁ α κ
  else 1

/-- Bounded-fuel reachability from interval `I` to `J` along internal split nodes of `N`. -/
@[expose] def IsReachableFrom {k m s d : ℕ}
    (N : IntIdx d → Option (PTLabel k m s d)) : ℕ → IntIdx d → IntIdx d → Prop
  | 0, _, _ => False
  | fuel + 1, I, J =>
    J = I ∨
      ∃ (g : Fin s) (r₁ : Fin d) (h : r₁.1 + 1 < I.len),
        N I = some (.inr (g, r₁)) ∧
        (IsReachableFrom N fuel (I.leftChild r₁ h) J ∨
         IsReachableFrom N fuel (I.rightChild r₁ h) J)

/-- Computable decidability of bounded-fuel parse-tree reachability `IsReachableFrom`. -/
instance instDecidableIsReachableFrom {k m s d : ℕ}
    (N : IntIdx d → Option (PTLabel k m s d)) :
    ∀ (fuel : ℕ) (I J : IntIdx d), Decidable (IsReachableFrom N fuel I J)
  | 0, _, _ => isFalse id
  | fuel + 1, I, J =>
    let _ : ∀ A B, Decidable (IsReachableFrom N fuel A B) :=
      instDecidableIsReachableFrom N fuel
    let _ (g : Fin s) (r₁ : Fin d) : Decidable (∃ h : r₁.1 + 1 < I.len,
        N I = some (.inr (g, r₁)) ∧
        (IsReachableFrom N fuel (I.leftChild r₁ h) J ∨
         IsReachableFrom N fuel (I.rightChild r₁ h) J)) :=
      if h : r₁.1 + 1 < I.len then
        if hq : N I = some (.inr (g, r₁)) ∧
            (IsReachableFrom N fuel (I.leftChild r₁ h) J ∨
             IsReachableFrom N fuel (I.rightChild r₁ h) J) then
          isTrue ⟨h, hq⟩
        else isFalse fun ⟨_, hq'⟩ ↦ hq hq'
      else isFalse fun ⟨h', _⟩ ↦ h h'
    inferInstanceAs (Decidable (J = I ∨
      ∃ (g : Fin s) (r₁ : Fin d) (h : r₁.1 + 1 < I.len),
        N I = some (.inr (g, r₁)) ∧
        (IsReachableFrom N fuel (I.leftChild r₁ h) J ∨
         IsReachableFrom N fuel (I.rightChild r₁ h) J)))

theorem isReachableFrom_sub {k m s d : ℕ}
    {N : IntIdx d → Option (PTLabel k m s d)} {fuel : ℕ} {I J : IntIdx d}
    (h : IsReachableFrom N fuel I J) :
    I.1.1.1 ≤ J.1.1.1 ∧ J.1.2.1 ≤ I.1.2.1 := by
  induction fuel generalizing I with
  | zero => exact h.elim
  | succ fuel ih =>
    rcases h with rfl | ⟨g, r₁, hlt, _, hL | hR⟩
    · exact ⟨le_rfl, le_rfl⟩
    · obtain ⟨h1, h2⟩ := ih hL
      simp only [IntIdx.leftChild] at h1 h2
      unfold IntIdx.len at hlt
      exact ⟨h1, by omega⟩
    · obtain ⟨h1, h2⟩ := ih hR
      simp only [IntIdx.rightChild] at h1 h2
      unfold IntIdx.len at hlt
      exact ⟨by omega, h2⟩

theorem isReachableFrom_mono {k m s d : ℕ}
    {N : IntIdx d → Option (PTLabel k m s d)} {f₁ f₂ : ℕ} (hf : f₁ ≤ f₂) {I J : IntIdx d}
    (h : IsReachableFrom N f₁ I J) : IsReachableFrom N f₂ I J := by
  induction f₁ generalizing f₂ I with
  | zero => exact h.elim
  | succ f₁ ih =>
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      rcases h with rfl | ⟨g, r₁, hlt, hNI, hL | hR⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨g, r₁, hlt, hNI, Or.inl (ih (by omega) hL)⟩
      · exact Or.inr ⟨g, r₁, hlt, hNI, Or.inr (ih (by omega) hR)⟩

theorem isReachableFrom_len_le {k m s d : ℕ}
    {N : IntIdx d → Option (PTLabel k m s d)} {fuel : ℕ} {I J : IntIdx d}
    (h : IsReachableFrom N fuel I J) : J.len ≤ I.len := by
  obtain ⟨h1, h2⟩ := isReachableFrom_sub h
  unfold IntIdx.len
  omega

theorem isReachableFrom_step {k m s d : ℕ}
    {N : IntIdx d → Option (PTLabel k m s d)} {fuel : ℕ} {I P J : IntIdx d}
    {g : Fin s} {r₁ : Fin d}
    (hP : IsReachableFrom N fuel I P) (hNP : N P = some (.inr (g, r₁)))
    (hsp : spawnsChild P J r₁) :
    IsReachableFrom N (fuel + 1) I J := by
  induction fuel generalizing I with
  | zero => exact hP.elim
  | succ fuel ih =>
    rcases hP with rfl | ⟨g', r₁', hlt', hNI, hL | hR⟩
    · obtain ⟨hlt, hch⟩ := (spawnsChild_iff P J r₁).mp hsp
      refine Or.inr ⟨g, r₁, hlt, hNP, ?_⟩
      rcases hch with rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr ⟨g', r₁', hlt', hNI, Or.inl (ih hL)⟩
    · exact Or.inr ⟨g', r₁', hlt', hNI, Or.inr (ih hR)⟩

/-- Any reachable interval has depth bounded by `I.len`, so `fuel = d + 1` is always sufficient. -/
theorem isReachableFrom_of_len {k m s d : ℕ}
    {N : IntIdx d → Option (PTLabel k m s d)} :
    ∀ {fuel : ℕ} {I J : IntIdx d}, IsReachableFrom N fuel I J →
      IsReachableFrom N I.len I J := by
  intro fuel
  induction fuel with
  | zero => intro I J h; exact h.elim
  | succ fuel ih =>
    intro I J h
    have hIpos : 1 ≤ I.len := by unfold IntIdx.len; have := I.2; omega
    cases hlen : I.len with
    | zero => omega
    | succ m =>
      rcases h with rfl | ⟨g, r₁, hlt, hNI, hL | hR⟩
      · exact Or.inl rfl
      · have hL' := ih hL
        have hlenL : (I.leftChild r₁ hlt).len ≤ m := by
          simp only [IntIdx.len, IntIdx.leftChild] at hlt hlen ⊢
          omega
        exact Or.inr ⟨g, r₁, hlt, hNI, Or.inl (isReachableFrom_mono hlenL hL')⟩
      · have hR' := ih hR
        have hlenR : (I.rightChild r₁ hlt).len ≤ m := by
          simp only [IntIdx.len, IntIdx.rightChild] at hlt hlen ⊢
          omega
        exact Or.inr ⟨g, r₁, hlt, hNI, Or.inr (isReachableFrom_mono hlenR hR')⟩

/-- Exact evaluation of `ptTerm` for `rootZero`. -/
theorem ptTerm_rootZero {K : Type*} [CommSemiring K] {k m s d : ℕ}
    (prog : Program (arithSignature K) (k + m) s) (out : Wire (k + m) s)
    (c0 : Wire (k + m) s → K) (α₁ : Wire (k + m) s → Fin (k + m) → K)
    (α : Wire (k + m) s → ℕ → Fin s → ℕ → K)
    (τ : ∀ x : PTDom m d, PTFib k m s d x) :
    ptTerm prog out c0 α₁ α τ .rootZero =
      if τ (.inl ()) = (0 : Fin (d + 1)) then C (c0 out) else 1 := by
  simp [ptTerm, ptLits, ptWeight, Pi.oneHot_apply]

/-- Product of `ptTerm` over all `leafVar` and `leafBit` clauses at a single interval `I`. -/
theorem prod_leaf_clauses {K : Type*} [CommSemiring K] {k m s d : ℕ}
    (prog : Program (arithSignature K) (k + m) s) (out : Wire (k + m) s)
    (c0 : Wire (k + m) s → K) (α₁ : Wire (k + m) s → Fin (k + m) → K)
    (α : Wire (k + m) s → ℕ → Fin s → ℕ → K)
    (τ : ∀ x : PTDom m d, PTFib k m s d x) (I : IntIdx d) :
    (∏ p : Fin k, ptTerm prog out c0 α₁ α τ (.leafVar I p)) *
      (∏ q : Fin m, ptTerm prog out c0 α₁ α τ (.leafBit I q)) =
      match τ (.inr (.inr I)) with
      | some (.inl i) => projection (booleanAssignment fun q ↦ τ (.inr (.inl q))) (X i)
      | _ => 1 := by
  cases hI : τ (.inr (.inr I)) with
  | none =>
    have h1 : ∏ p : Fin k, ptTerm prog out c0 α₁ α τ (.leafVar I p) = 1 :=
      Finset.prod_eq_one fun p _ ↦ by simp [ptTerm, ptLits, Pi.oneHot_apply, hI]
    have h2 : ∏ q : Fin m, ptTerm prog out c0 α₁ α τ (.leafBit I q) = 1 :=
      Finset.prod_eq_one fun q _ ↦ by simp [ptTerm, ptLits, Pi.oneHot_apply, hI]
    rw [h1, h2, mul_one]
  | some lbl =>
    cases lbl with
    | inr gr =>
      have h1 : ∏ p : Fin k, ptTerm prog out c0 α₁ α τ (.leafVar I p) = 1 :=
        Finset.prod_eq_one fun p _ ↦ by simp [ptTerm, ptLits, Pi.oneHot_apply, hI]
      have h2 : ∏ q : Fin m, ptTerm prog out c0 α₁ α τ (.leafBit I q) = 1 :=
        Finset.prod_eq_one fun q _ ↦ by simp [ptTerm, ptLits, Pi.oneHot_apply, hI]
      rw [h1, h2, mul_one]
    | inl i =>
      induction i using Fin.addCases with
      | left p =>
        have h1 : ∏ p' : Fin k, ptTerm prog out c0 α₁ α τ (.leafVar I p') = X p := by
          rw [Finset.prod_eq_single p]
          · simp [ptTerm, ptLits, ptWeight, Pi.oneHot_apply, hI]
          · intro p' _ hp'
            have hne : (Fin.castAdd m p : Fin (k + m)) ≠ Fin.castAdd m p' :=
              fun h ↦ hp' (Fin.castAdd_injective k m h).symm
            simp [ptTerm, ptLits, Pi.oneHot_apply, hI, hne]
          · intro hnot; exact absurd (Finset.mem_univ p) hnot
        have h2 : ∏ q : Fin m, ptTerm prog out c0 α₁ α τ (.leafBit I q) = 1 :=
          Finset.prod_eq_one fun q _ ↦ by
            have hne : (Fin.castAdd m p : Fin (k + m)) ≠ Fin.natAdd k q := by
              intro h
              have hv := congrArg Fin.val h
              simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
              omega
            simp [ptTerm, ptLits, Pi.oneHot_apply, hI, hne]
        dsimp only
        rw [h1, h2, mul_one, projection_X, booleanAssignment, Fin.append_left, Sum.elim_inl]
      | right q =>
        have h1 : ∏ p : Fin k, ptTerm prog out c0 α₁ α τ (.leafVar I p) = 1 :=
          Finset.prod_eq_one fun p _ ↦ by
            have hne : (Fin.natAdd k q : Fin (k + m)) ≠ Fin.castAdd m p := by
              intro h
              have hv := congrArg Fin.val h
              simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
              omega
            simp [ptTerm, ptLits, Pi.oneHot_apply, hI, hne]
        have h2 : ∏ q' : Fin m, ptTerm prog out c0 α₁ α τ (.leafBit I q') =
            if τ (.inr (.inl q)) = false then C 0 else 1 := by
          rw [Finset.prod_eq_single q]
          · simp [ptTerm, ptLits, ptWeight, Pi.oneHot_apply, hI]
          · intro q' _ hq'
            have hne : (Fin.natAdd k q : Fin (k + m)) ≠ Fin.natAdd k q' :=
              fun h ↦ hq' (Fin.natAdd_injective m k h).symm
            simp [ptTerm, ptLits, Pi.oneHot_apply, hI, hne]
          · intro hnot; exact absurd (Finset.mem_univ q) hnot
        dsimp only
        rw [h1, one_mul, h2, projection_X, booleanAssignment, Fin.append_right, Sum.elim_inr]
        cases τ (.inr (.inl q)) <;> simp

/-- Product of `badSplit`, `leftChild`, and `rightChild` clauses at a single interval `I`. -/
theorem prod_node_clauses {K : Type*} [CommSemiring K] {k m s d : ℕ}
    (prog : Program (arithSignature K) (k + m) s) (out : Wire (k + m) s)
    (c0 : Wire (k + m) s → K) (α₁ : Wire (k + m) s → Fin (k + m) → K)
    (α : Wire (k + m) s → ℕ → Fin s → ℕ → K)
    (τ : ∀ x : PTDom m d, PTFib k m s d x) (I : IntIdx d) :
    (∏ g : Fin s, ∏ r₁ : Fin d,
      ptTerm prog out c0 α₁ α τ (.badSplit I g r₁) *
      (∏ opt : Option (PTLabel k m s d), ptTerm prog out c0 α₁ α τ (.leftChild I g r₁ opt)) *
      (∏ opt : Option (PTLabel k m s d), ptTerm prog out c0 α₁ α τ (.rightChild I g r₁ opt))) =
      match τ (.inr (.inr I)) with
      | some (.inr (g, r₁)) =>
        if h : r₁.1 + 1 < I.len then
          match prog.lines g with
          | ⟨.mul, ws⟩ =>
            (match τ (.inr (.inr (I.leftChild r₁ h))) with
             | none => C 0
             | some lbl => C (edgeWeight α₁ α (ws 0) (I.leftChild r₁ h).len lbl)) *
            (match τ (.inr (.inr (I.rightChild r₁ h))) with
             | none => C 0
             | some lbl => C (edgeWeight α₁ α (ws 1) (I.rightChild r₁ h).len lbl))
          | _ => 0
        else 0
      | _ => 1 := by
  have hnot : ∀ (g : Fin s) (r₁ : Fin d), τ (.inr (.inr I)) ≠ some (.inr (g, r₁)) →
      ptTerm prog out c0 α₁ α τ (.badSplit I g r₁) *
      (∏ opt : Option (PTLabel k m s d), ptTerm prog out c0 α₁ α τ (.leftChild I g r₁ opt)) *
      (∏ opt : Option (PTLabel k m s d),
        ptTerm prog out c0 α₁ α τ (.rightChild I g r₁ opt)) = 1 := by
    intro g r₁ hne
    have h1 : ptTerm prog out c0 α₁ α τ (.badSplit I g r₁) = 1 := by
      simp [ptTerm, ptLits, Pi.oneHot_apply, hne]
    have h2 : ∏ opt : Option (PTLabel k m s d),
        ptTerm prog out c0 α₁ α τ (.leftChild I g r₁ opt) = 1 :=
      Finset.prod_eq_one fun opt _ ↦ by
        by_cases hlt : r₁.1 + 1 < I.len <;>
          simp [ptTerm, ptLits, hlt, Pi.oneHot_apply, hne]
    have h3 : ∏ opt : Option (PTLabel k m s d),
        ptTerm prog out c0 α₁ α τ (.rightChild I g r₁ opt) = 1 :=
      Finset.prod_eq_one fun opt _ ↦ by
        by_cases hlt : r₁.1 + 1 < I.len <;>
          simp [ptTerm, ptLits, hlt, Pi.oneHot_apply, hne]
    rw [h1, h2, h3, mul_one, mul_one]
  cases hI : τ (.inr (.inr I)) with
  | none =>
    exact Finset.prod_eq_one fun g _ ↦ Finset.prod_eq_one fun r₁ _ ↦
      hnot g r₁ (by simp [hI])
  | some lbl =>
    cases lbl with
    | inl i =>
      exact Finset.prod_eq_one fun g _ ↦ Finset.prod_eq_one fun r₁ _ ↦
        hnot g r₁ (by simp [hI])
    | inr gr =>
      rcases gr with ⟨g₀, r₀⟩
      rw [Finset.prod_eq_single g₀]
      · rw [Finset.prod_eq_single r₀]
        · dsimp only
          by_cases hlt : r₀.1 + 1 < I.len
          · rw [dite_eq_left hlt]
            cases hL : prog.lines g₀ with
            | mk op ws =>
              cases op with
              | add =>
                have hb : ptTerm prog out c0 α₁ α τ (.badSplit I g₀ r₀) = 0 := by
                  simp [ptTerm, ptLits, ptWeight, Pi.oneHot_apply, hI, hL]
                rw [hb, zero_mul, zero_mul]
              | const a =>
                have hb : ptTerm prog out c0 α₁ α τ (.badSplit I g₀ r₀) = 0 := by
                  simp [ptTerm, ptLits, ptWeight, Pi.oneHot_apply, hI, hL]
                rw [hb, zero_mul, zero_mul]
              | mul =>
                have hb : ptTerm prog out c0 α₁ α τ (.badSplit I g₀ r₀) = 1 := by
                  simp [ptTerm, ptLits, ptWeight, Pi.oneHot_apply, hI, hlt, hL]
                have hleft : ∏ opt : Option (PTLabel k m s d),
                    ptTerm prog out c0 α₁ α τ (.leftChild I g₀ r₀ opt) =
                    match τ (.inr (.inr (I.leftChild r₀ hlt))) with
                    | none => C 0
                    | some lbl => C (edgeWeight α₁ α (ws 0) (I.leftChild r₀ hlt).len lbl) := by
                  rw [Finset.prod_eq_single (τ (.inr (.inr (I.leftChild r₀ hlt))))]
                  · simp [ptTerm, ptLits, ptWeight, Pi.oneHot_apply, hI, hlt, hL]
                    cases τ (.inr (.inr (I.leftChild r₀ hlt))) <;> rfl
                  · intro opt _ hopt
                    simp [ptTerm, ptLits, Pi.oneHot_apply, hI, hlt, Ne.symm hopt]
                  · intro hnot'; exact absurd (Finset.mem_univ _) hnot'
                have hright : ∏ opt : Option (PTLabel k m s d),
                    ptTerm prog out c0 α₁ α τ (.rightChild I g₀ r₀ opt) =
                    match τ (.inr (.inr (I.rightChild r₀ hlt))) with
                    | none => C 0
                    | some lbl => C (edgeWeight α₁ α (ws 1) (I.rightChild r₀ hlt).len lbl) := by
                  rw [Finset.prod_eq_single (τ (.inr (.inr (I.rightChild r₀ hlt))))]
                  · simp [ptTerm, ptLits, ptWeight, Pi.oneHot_apply, hI, hlt, hL]
                    cases τ (.inr (.inr (I.rightChild r₀ hlt))) <;> rfl
                  · intro opt _ hopt
                    simp [ptTerm, ptLits, Pi.oneHot_apply, hI, hlt, Ne.symm hopt]
                  · intro hnot'; exact absurd (Finset.mem_univ _) hnot'
                rw [hb, one_mul, hleft, hright]
          · rw [dite_eq_right hlt]
            have hb : ptTerm prog out c0 α₁ α τ (.badSplit I g₀ r₀) = 0 := by
              cases hL : (prog.lines g₀).op <;>
                simp [ptTerm, ptLits, ptWeight, Pi.oneHot_apply, hI, hlt, hL]
            rw [hb, zero_mul, zero_mul]
        · intro r₁ _ hr₁
          exact hnot g₀ r₁ (by simp [hI, Ne.symm hr₁])
        · intro hnot'; exact absurd (Finset.mem_univ r₀) hnot'
      · intro g _ hg
        exact Finset.prod_eq_one fun r₁ _ ↦ hnot g r₁ (by simp [hI, Ne.symm hg])
      · intro hnot'; exact absurd (Finset.mem_univ g₀) hnot'

/-- Product of `rootZero` and all `rootActive` clauses. -/
theorem prod_root_clauses {K : Type*} [CommSemiring K] {k m s d : ℕ}
    (prog : Program (arithSignature K) (k + m) s) (out : Wire (k + m) s)
    (c0 : Wire (k + m) s → K) (α₁ : Wire (k + m) s → Fin (k + m) → K)
    (α : Wire (k + m) s → ℕ → Fin s → ℕ → K)
    (τ : ∀ x : PTDom m d, PTFib k m s d x) :
    ptTerm prog out c0 α₁ α τ .rootZero *
      (∏ r : { r : Fin (d + 1) // 0 < r.1 }, ∏ opt : Option (PTLabel k m s d),
        ptTerm prog out c0 α₁ α τ (.rootActive r opt)) =
      if h : 0 < (τ (.inl ())).1 then
        match τ (.inr (.inr ⟨(0, τ (.inl ())), h⟩)) with
        | none => C 0
        | some lbl => C (edgeWeight α₁ α out (τ (.inl ())).1 lbl)
      else C (c0 out) := by
  rw [ptTerm_rootZero]
  by_cases hpos : 0 < (τ (.inl ())).1
  · have hne0 : τ (.inl ()) ≠ (0 : Fin (d + 1)) := fun h ↦ by simp [h] at hpos
    rw [dite_eq_left hpos, ite_eq_right hne0, one_mul]
    let r₀ : { r : Fin (d + 1) // 0 < r.1 } := ⟨τ (.inl ()), hpos⟩
    rw [Finset.prod_eq_single r₀]
    · rw [Finset.prod_eq_single (τ (.inr (.inr ⟨(0, τ (.inl ())), hpos⟩)))]
      · simp only [ptTerm, ptLits, ptWeight, Pi.oneHot_apply, r₀, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq, Sum.elim_inr, decide_true, and_self, ite_true]
        cases τ (.inr (.inr ⟨(0, τ (.inl ())), hpos⟩)) <;> rfl
      · intro opt _ hopt
        simp [ptTerm, ptLits, Pi.oneHot_apply, r₀, Ne.symm hopt]
      · intro hnot'; exact absurd (Finset.mem_univ _) hnot'
    · intro r _ hr
      refine Finset.prod_eq_one fun opt _ ↦ ?_
      have hner : τ (.inl ()) ≠ r.1 := fun h ↦ hr (Subtype.ext h.symm)
      simp [ptTerm, ptLits, Pi.oneHot_apply, hner]
    · intro hnot'; exact absurd (Finset.mem_univ r₀) hnot'
  · have heq0 : τ (.inl ()) = (0 : Fin (d + 1)) := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [dite_eq_right hpos, ite_eq_left heq0]
    have hprod : (∏ r : { r : Fin (d + 1) // 0 < r.1 }, ∏ opt : Option (PTLabel k m s d),
        ptTerm prog out c0 α₁ α τ (.rootActive r opt)) = 1 :=
      Finset.prod_eq_one fun r _ ↦ Finset.prod_eq_one fun opt _ ↦ by
        have hner : τ (.inl ()) ≠ r.1 := by
          rw [heq0]
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_zero] at hv
          have hr := r.2
          omega
        simp [ptTerm, ptLits, Pi.oneHot_apply, hner]
    rw [hprod, mul_one]

/-- Exact evaluation of `ptTerm` for `unspawned I`. -/
theorem ptTerm_unspawned {K : Type*} [CommSemiring K] {k m s d : ℕ}
    (prog : Program (arithSignature K) (k + m) s) (out : Wire (k + m) s)
    (c0 : Wire (k + m) s → K) (α₁ : Wire (k + m) s → Fin (k + m) → K)
    (α : Wire (k + m) s → ℕ → Fin s → ℕ → K)
    (τ : ∀ x : PTDom m d, PTFib k m s d x) (I : IntIdx d) :
    ptTerm prog out c0 α₁ α τ (.unspawned I) =
      if (τ (.inr (.inr I)) ≠ none) ∧
         (I.1.1.1 = 0 → τ (.inl ()) ≠ I.1.2) ∧
         (∀ (P : IntIdx d) (g : Fin s) (r₁ : Fin d),
            spawnsChild P I r₁ → τ (.inr (.inr P)) ≠ some (.inr (g, r₁)))
      then 0 else 1 := by
  classical
  simp only [ptTerm, ptLits, ptWeight, map_zero]
  refine if_congr ?_ rfl rfl
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have h1 := h (.inr ⟨.inr (.inr I), none⟩, false) (Or.inl (Or.inl rfl))
      simpa [Pi.oneHot_apply] using h1
    · intro h0
      have h2 := h (.inr ⟨.inl (), I.1.2⟩, false) (Or.inl (Or.inr (by simp [h0])))
      simpa [Pi.oneHot_apply] using h2
    · intro P g r₁ hsp
      have h3 := h (.inr ⟨.inr (.inr P), some (.inr (g, r₁))⟩, false)
        (Or.inr ⟨(P, g, r₁), hsp, rfl⟩)
      simpa [Pi.oneHot_apply] using h3
  · rintro ⟨h1, h2, h3⟩ l hl
    rcases hl with (rfl | hl) | ⟨⟨P, g, r₁⟩, hsp, rfl⟩
    · simpa [Pi.oneHot_apply] using h1
    · split_ifs at hl with h0
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl
        simpa [Pi.oneHot_apply] using h2 h0
      · simp at hl
    · simpa [Pi.oneHot_apply] using h3 P g r₁ hsp

/-- Splitting the full product `∏ κ : PTClause k m s d, ptTerm ... τ κ` into its four structured
components (`root`, `leaf`, `node`, `unspawned`). -/
theorem prod_ptClause_eq {K : Type*} [CommSemiring K] {k m s d : ℕ}
    (prog : Program (arithSignature K) (k + m) s) (out : Wire (k + m) s)
    (c0 : Wire (k + m) s → K) (α₁ : Wire (k + m) s → Fin (k + m) → K)
    (α : Wire (k + m) s → ℕ → Fin s → ℕ → K)
    (τ : ∀ x : PTDom m d, PTFib k m s d x) :
    (∏ κ : PTClause k m s d, ptTerm prog out c0 α₁ α τ κ) =
      (ptTerm prog out c0 α₁ α τ .rootZero *
        ∏ r : { r : Fin (d + 1) // 0 < r.1 }, ∏ opt : Option (PTLabel k m s d),
          ptTerm prog out c0 α₁ α τ (.rootActive r opt)) *
      (∏ I : IntIdx d,
        ((∏ p : Fin k, ptTerm prog out c0 α₁ α τ (.leafVar I p)) *
         (∏ q : Fin m, ptTerm prog out c0 α₁ α τ (.leafBit I q))) *
        (∏ g : Fin s, ∏ r₁ : Fin d,
          ptTerm prog out c0 α₁ α τ (.badSplit I g r₁) *
          (∏ opt : Option (PTLabel k m s d), ptTerm prog out c0 α₁ α τ (.leftChild I g r₁ opt)) *
          (∏ opt : Option (PTLabel k m s d), ptTerm prog out c0 α₁ α τ (.rightChild I g r₁ opt))) *
        ptTerm prog out c0 α₁ α τ (.unspawned I)) := by
  rw [← (ptClauseEquiv k m s d).symm.prod_comp]
  simp only [ptClauseEquiv, Equiv.coe_fn_symm_mk, Fintype.prod_sum_type, Fintype.prod_unique,
    Fintype.prod_prod_type]
  simp only [Finset.prod_mul_distrib]
  ac_rfl

/-- Per-interval local weight factor (excluding the `unspawned` filter). -/
@[expose] noncomputable def intervalWeight {K : Type*} [CommSemiring K] {k m s d : ℕ}
    (prog : Program (arithSignature K) (k + m) s)
    (α₁ : Wire (k + m) s → Fin (k + m) → K)
    (α : Wire (k + m) s → ℕ → Fin s → ℕ → K)
    (e : Fin m → Bool) (N : IntIdx d → Option (PTLabel k m s d)) (I : IntIdx d) :
    MvPolynomial (Fin k) K :=
  (match N I with
   | some (.inl i) => projection (booleanAssignment e) (X i)
   | _ => 1) *
  (match N I with
   | some (.inr (g, r₁)) =>
     if h : r₁.1 + 1 < I.len then
       match prog.lines g with
       | ⟨.mul, ws⟩ =>
         (match N (I.leftChild r₁ h) with
          | none => C 0
          | some lbl => C (edgeWeight α₁ α (ws 0) (I.leftChild r₁ h).len lbl)) *
         (match N (I.rightChild r₁ h) with
          | none => C 0
          | some lbl => C (edgeWeight α₁ α (ws 1) (I.rightChild r₁ h).len lbl))
       | _ => 0
     else 0
   | _ => 1)

theorem intervalWeight_none {K : Type*} [CommSemiring K] {k m s d : ℕ}
    (prog : Program (arithSignature K) (k + m) s)
    (α₁ : Wire (k + m) s → Fin (k + m) → K)
    (α : Wire (k + m) s → ℕ → Fin s → ℕ → K)
    (e : Fin m → Bool) (N : IntIdx d → Option (PTLabel k m s d)) {I : IntIdx d}
    (h : N I = none) :
    intervalWeight prog α₁ α e N I = 1 := by
  simp [intervalWeight, h]

theorem intervalWeight_inl {K : Type*} [CommSemiring K] {k m s d : ℕ}
    (prog : Program (arithSignature K) (k + m) s)
    (α₁ : Wire (k + m) s → Fin (k + m) → K)
    (α : Wire (k + m) s → ℕ → Fin s → ℕ → K)
    (e : Fin m → Bool) (N : IntIdx d → Option (PTLabel k m s d)) {I : IntIdx d} {i : Fin (k + m)}
    (h : N I = some (.inl i)) :
    intervalWeight prog α₁ α e N I = projection (booleanAssignment e) (X i) := by
  simp [intervalWeight, h]

theorem intervalWeight_inr_mul {K : Type*} [CommSemiring K] {k m s d : ℕ}
    (prog : Program (arithSignature K) (k + m) s)
    (α₁ : Wire (k + m) s → Fin (k + m) → K)
    (α : Wire (k + m) s → ℕ → Fin s → ℕ → K)
    (e : Fin m → Bool) (N : IntIdx d → Option (PTLabel k m s d)) {I : IntIdx d}
    {g : Fin s} {r₁ : Fin d} {ws : Fin 2 → Wire (k + m) s}
    (hNI : N I = some (.inr (g, r₁))) (hlt : r₁.1 + 1 < I.len)
    (hLg : prog.lines g = ⟨.mul, ws⟩) :
    intervalWeight prog α₁ α e N I =
      (match N (I.leftChild r₁ hlt) with
       | none => C 0
       | some lbl => C (edgeWeight α₁ α (ws 0) (I.leftChild r₁ hlt).len lbl)) *
      (match N (I.rightChild r₁ hlt) with
       | none => C 0
       | some lbl => C (edgeWeight α₁ α (ws 1) (I.rightChild r₁ hlt).len lbl)) := by
  simp only [intervalWeight, hNI, hlt, ↓reduceDIte, hLg, one_mul]

theorem intervalWeight_congr {K : Type*} [CommSemiring K] {k m s d : ℕ}
    (prog : Program (arithSignature K) (k + m) s)
    (α₁ : Wire (k + m) s → Fin (k + m) → K)
    (α : Wire (k + m) s → ℕ → Fin s → ℕ → K)
    (e : Fin m → Bool) {N₁ N₂ : IntIdx d → Option (PTLabel k m s d)} {J : IntIdx d}
    (hJ : N₁ J = N₂ J)
    (hL : ∀ (r₁ : Fin d) (h : r₁.1 + 1 < J.len), N₁ (J.leftChild r₁ h) = N₂ (J.leftChild r₁ h))
    (hR : ∀ (r₁ : Fin d) (h : r₁.1 + 1 < J.len),
      N₁ (J.rightChild r₁ h) = N₂ (J.rightChild r₁ h)) :
    intervalWeight prog α₁ α e N₁ J = intervalWeight prog α₁ α e N₂ J := by
  simp only [intervalWeight, hJ]
  rcases N₂ J with _ | (i | ⟨g, r₁⟩)
  · rfl
  · rfl
  · congr 1
    dsimp only
    split_ifs with hlt
    · rw [hL r₁ hlt, hR r₁ hlt]
    · rfl

theorem prod_leaf_mul_node_eq_intervalWeight {K : Type*} [CommSemiring K] {k m s d : ℕ}
    (prog : Program (arithSignature K) (k + m) s) (out : Wire (k + m) s)
    (c0 : Wire (k + m) s → K) (α₁ : Wire (k + m) s → Fin (k + m) → K)
    (α : Wire (k + m) s → ℕ → Fin s → ℕ → K)
    (τ : ∀ x : PTDom m d, PTFib k m s d x) (I : IntIdx d) :
    ((∏ p : Fin k, ptTerm prog out c0 α₁ α τ (.leafVar I p)) *
     (∏ q : Fin m, ptTerm prog out c0 α₁ α τ (.leafBit I q))) *
    (∏ g : Fin s, ∏ r₁ : Fin d,
      ptTerm prog out c0 α₁ α τ (.badSplit I g r₁) *
      (∏ opt : Option (PTLabel k m s d), ptTerm prog out c0 α₁ α τ (.leftChild I g r₁ opt)) *
      (∏ opt : Option (PTLabel k m s d), ptTerm prog out c0 α₁ α τ (.rightChild I g r₁ opt))) =
      intervalWeight prog α₁ α (fun q ↦ τ (.inr (.inl q))) (fun J ↦ τ (.inr (.inr J))) I := by
  rw [prod_leaf_clauses, prod_node_clauses]
  rcases hNI : τ (.inr (.inr I)) with _ | (i | ⟨g, r₁⟩)
  · simp only [intervalWeight, hNI, mul_one]
  · simp only [intervalWeight, hNI, mul_one]
  · simp only [intervalWeight, hNI, one_mul]
    split_ifs with hlt
    · obtain ⟨op, ws⟩ := prog.lines g
      cases op <;> try rfl
      cases τ (.inr (.inr (I.leftChild r₁ hlt))) <;>
        cases τ (.inr (.inr (I.rightChild r₁ hlt))) <;> rfl
    · rfl

/-- Unspawned check condition on `N` with root degree `r`. -/
@[expose] def AllSpawned {k m s d : ℕ} (r : Fin (d + 1))
    (N : IntIdx d → Option (PTLabel k m s d)) : Prop :=
  ∀ I : IntIdx d, N I ≠ none →
    (I.1.1.1 = 0 ∧ r = I.1.2) ∨
      ∃ (P : IntIdx d) (g : Fin s) (r₁ : Fin d),
        spawnsChild P I r₁ ∧ N P = some (.inr (g, r₁))

instance instDecidableAllSpawned {k m s d : ℕ} (r : Fin (d + 1))
    (N : IntIdx d → Option (PTLabel k m s d)) : Decidable (AllSpawned r N) := by
  unfold AllSpawned
  infer_instance

theorem prod_unspawned_eq {K : Type*} [CommSemiring K] {k m s d : ℕ}
    (prog : Program (arithSignature K) (k + m) s) (out : Wire (k + m) s)
    (c0 : Wire (k + m) s → K) (α₁ : Wire (k + m) s → Fin (k + m) → K)
    (α : Wire (k + m) s → ℕ → Fin s → ℕ → K)
    (τ : ∀ x : PTDom m d, PTFib k m s d x) :
    (∏ I : IntIdx d, ptTerm prog out c0 α₁ α τ (.unspawned I)) =
      if AllSpawned (τ (.inl ())) (fun I ↦ τ (.inr (.inr I))) then 1 else 0 := by
  classical
  by_cases hall : AllSpawned (τ (.inl ())) (fun I ↦ τ (.inr (.inr I)))
  · rw [ite_eq_left hall]
    refine Finset.prod_eq_one fun I _ ↦ ?_
    rw [ptTerm_unspawned, ite_eq_right]
    rintro ⟨hne, hroot, hpar⟩
    rcases hall I hne with ⟨h0, hr⟩ | ⟨P, g, r₁, hsp, hNP⟩
    · exact hroot h0 hr
    · exact hpar P g r₁ hsp hNP
  · rw [ite_eq_right hall]
    simp only [AllSpawned, not_forall, not_or, not_and, not_exists] at hall
    obtain ⟨I, hne, hroot, hpar⟩ := hall
    refine Finset.prod_eq_zero (Finset.mem_univ I) ?_
    rw [ptTerm_unspawned, ite_eq_left]
    exact ⟨hne, hroot, fun P g r₁ hsp ↦ hpar P g r₁ hsp⟩

/-- Maximal-length proof: if `AllSpawned r N` holds, then for `r = 0` every interval is `none`,
and for `r > 0` every active interval is reachable from `I_r = [0, r)`. -/
theorem allSpawned_zero {k m s d : ℕ} {N : IntIdx d → Option (PTLabel k m s d)}
    (h : AllSpawned (0 : Fin (d + 1)) N) (I : IntIdx d) : N I = none := by
  suffices ∀ m : ℕ, ∀ J : IntIdx d, d - J.len ≤ m → N J = none from this d I (by omega)
  intro m
  induction m with
  | zero =>
    intro J hlen
    by_contra hne
    rcases h J hne with ⟨_, hr⟩ | ⟨P, _, r₁, hsp, hNP⟩
    · have hJ := J.2
      have h0 := congrArg Fin.val hr
      simp only [Fin.val_zero] at h0
      omega
    · have hlt := len_lt_of_spawnsChild hsp
      have hPle : P.len ≤ d := by unfold IntIdx.len; have := P.1.2.2; omega
      omega
  | succ m ih =>
    intro J hlen
    by_contra hne
    rcases h J hne with ⟨_, hr⟩ | ⟨P, _, r₁, hsp, hNP⟩
    · have hJ := J.2
      have h0 := congrArg Fin.val hr
      simp only [Fin.val_zero] at h0
      omega
    · have hlt := len_lt_of_spawnsChild hsp
      have hPle : d - P.len ≤ m := by omega
      have hP0 := ih P hPle
      rw [hP0] at hNP
      simp at hNP

theorem allSpawned_reachable {k m s d : ℕ} {r : Fin (d + 1)} (hr : 0 < r.1)
    {N : IntIdx d → Option (PTLabel k m s d)} (h : AllSpawned r N)
    (I : IntIdx d) (hI : N I ≠ none) :
    IsReachableFrom N (d + 1) ⟨(0, r), hr⟩ I := by
  let I_r : IntIdx d := ⟨(0, r), hr⟩
  suffices ∀ m : ℕ, ∀ J : IntIdx d, d - J.len ≤ m → N J ≠ none →
      IsReachableFrom N (d + 1) I_r J from this d I (by omega) hI
  intro m
  induction m with
  | zero =>
    intro J hlen hne
    rcases h J hne with ⟨h0, hreq⟩ | ⟨P, _, r₁, hsp, _⟩
    · have hJI : J = I_r := by
        ext
        · exact h0
        · exact congrArg Fin.val hreq.symm
      rw [hJI]
      exact Or.inl rfl
    · have hlt := len_lt_of_spawnsChild hsp
      have hPle : P.len ≤ d := by unfold IntIdx.len; have := P.1.2.2; omega
      omega
  | succ m ih =>
    intro J hlen hne
    rcases h J hne with ⟨h0, hreq⟩ | ⟨P, g, r₁, hsp, hNP⟩
    · have hJI : J = I_r := by
        ext
        · exact h0
        · exact congrArg Fin.val hreq.symm
      rw [hJI]
      exact Or.inl rfl
    · have hlt := len_lt_of_spawnsChild hsp
      have hPle : d - P.len ≤ m := by omega
      have hPne : N P ≠ none := by simp [hNP]
      have hPreach := isReachableFrom_of_len (ih P hPle hPne)
      have hstep := isReachableFrom_step hPreach hNP hsp
      have hIlen : I_r.len + 1 ≤ d + 1 := by
        simp only [I_r, IntIdx.len, Fin.val_zero, Nat.sub_zero]
        have := r.2
        omega
      exact isReachableFrom_mono hIlen hstep

/-- A subinterval of `I` (with `I` itself included) is `J` with `I.a ≤ J.a` and `J.b ≤ I.b`. -/
@[expose] def subIntervals {d : ℕ} (I : IntIdx d) : Finset (IntIdx d) :=
  Finset.univ.filter fun J : IntIdx d ↦ I.1.1.1 ≤ J.1.1.1 ∧ J.1.2.1 ≤ I.1.2.1

theorem mem_subIntervals {d : ℕ} {I J : IntIdx d} :
    J ∈ subIntervals I ↔ I.1.1.1 ≤ J.1.1.1 ∧ J.1.2.1 ≤ I.1.2.1 := by
  simp [subIntervals]

theorem self_mem_subIntervals {d : ℕ} (I : IntIdx d) : I ∈ subIntervals I :=
  mem_subIntervals.mpr ⟨le_rfl, le_rfl⟩

/-- If `A ∈ subIntervals C`, then every left child of `A` lies in `subIntervals C`. -/
theorem leftChild_mem_subIntervals {d : ℕ} {C A : IntIdx d} (hA : A ∈ subIntervals C)
    (r₁ : Fin d) (hlt : r₁.1 + 1 < A.len) :
    A.leftChild r₁ hlt ∈ subIntervals C := by
  have hsub := mem_subIntervals.mp hA
  rw [mem_subIntervals]
  simp only [IntIdx.leftChild]
  unfold IntIdx.len at hlt
  exact ⟨hsub.1, by omega⟩

/-- If `A ∈ subIntervals C`, then every right child of `A` lies in `subIntervals C`. -/
theorem rightChild_mem_subIntervals {d : ℕ} {C A : IntIdx d} (hA : A ∈ subIntervals C)
    (r₁ : Fin d) (hlt : r₁.1 + 1 < A.len) :
    A.rightChild r₁ hlt ∈ subIntervals C := by
  have hsub := mem_subIntervals.mp hA
  rw [mem_subIntervals]
  simp only [IntIdx.rightChild]
  unfold IntIdx.len at hlt
  exact ⟨by omega, hsub.2⟩

/-- Subintervals of the left and right children of `I` are disjoint and strictly inside
`subIntervals I \ {I}`. -/
theorem children_subIntervals_disjoint {d : ℕ} (I : IntIdx d) (r₁ : Fin d)
    (h : r₁.1 + 1 < I.len) :
    Disjoint (subIntervals (I.leftChild r₁ h)) (subIntervals (I.rightChild r₁ h)) ∧
    I ∉ subIntervals (I.leftChild r₁ h) ∧
    I ∉ subIntervals (I.rightChild r₁ h) ∧
    subIntervals (I.leftChild r₁ h) ⊆ (subIntervals I).erase I ∧
    subIntervals (I.rightChild r₁ h) ⊆ (subIntervals I).erase I := by
  unfold IntIdx.len at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro J hL hR
    rw [mem_subIntervals] at hL hR
    simp only [IntIdx.leftChild, IntIdx.rightChild] at hL hR
    have hJ := J.2
    omega
  · rw [mem_subIntervals]
    simp only [IntIdx.leftChild]
    omega
  · rw [mem_subIntervals]
    simp only [IntIdx.rightChild]
    omega
  · intro J hJ
    rw [mem_subIntervals] at hJ
    simp only [IntIdx.leftChild] at hJ
    rw [Finset.mem_erase, mem_subIntervals]
    exact ⟨fun heq ↦ by subst heq; omega, hJ.1, by omega⟩
  · intro J hJ
    rw [mem_subIntervals] at hJ
    simp only [IntIdx.rightChild] at hJ
    rw [Finset.mem_erase, mem_subIntervals]
    exact ⟨fun heq ↦ by subst heq; omega, by omega, hJ.2⟩

/-- Conversely, any `N` whose active intervals are all reachable from `I_r = [0, r)` satisfies
`AllSpawned r N`. -/
theorem allSpawned_of_reachable {k m s d : ℕ} {r : Fin (d + 1)} (hr : 0 < r.1)
    {N : IntIdx d → Option (PTLabel k m s d)}
    (h : ∀ J, N J ≠ none → IsReachableFrom N (d + 1) ⟨(0, r), hr⟩ J) :
    AllSpawned r N := by
  have hreach_sp : ∀ {fuel : ℕ} {A J : IntIdx d},
      IsReachableFrom N fuel A J →
      J = A ∨ ∃ (P : IntIdx d) (g : Fin s) (r₁ : Fin d),
        spawnsChild P J r₁ ∧ N P = some (.inr (g, r₁)) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ h; exact h.elim
    | succ fuel ih =>
      intro A J hAJ
      rcases hAJ with rfl | ⟨g, r₁, hlt, hNA, hL | hR⟩
      · exact Or.inl rfl
      · rcases ih hL with rfl | hpar
        · exact Or.inr ⟨A, g, r₁, (spawnsChild_iff A _ r₁).mpr ⟨hlt, Or.inl rfl⟩, hNA⟩
        · exact Or.inr hpar
      · rcases ih hR with rfl | hpar
        · exact Or.inr ⟨A, g, r₁, (spawnsChild_iff A _ r₁).mpr ⟨hlt, Or.inr rfl⟩, hNA⟩
        · exact Or.inr hpar
  intro I hI
  rcases hreach_sp (h I hI) with rfl | hpar
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr hpar

/-- Upper bound on the total number of sigma-coordinates in the parse-tree variable domain. -/
theorem card_ptDomSigma_le (k m s d : ℕ) :
    Fintype.card (Σ x : PTDom m d, PTFib k m s d x) ≤
      (d + 1) + 2 * m + (d + 1) ^ 2 * (k + m + s * d + 1) := by
  have hcardI : Fintype.card (IntIdx d) ≤ (d + 1) ^ 2 := card_intIdx_le d
  rw [Fintype.card_sigma, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type]
  simp only [PTFib, Fintype.card_fin, Fintype.card_bool, Fintype.card_option, Fintype.card_sum,
    Fintype.card_prod, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have h1 := Nat.mul_le_mul_right (k + m + s * d + 1) hcardI
  omega

/-- Upper bound on the total literal count across all parse-tree clauses `PTClause k m s d`. -/
theorem sum_card_ptLits_le (k m s d : ℕ) :
    ∑ κ : PTClause k m s d, (ptLits (k := k) (m := m) (s := s) (d := d) κ).length ≤
      1 + 2 * (d + 1) * (k + m + s * d + 1) +
      (d + 1) ^ 2 * (k + 2 * m) +
      (d + 1) ^ 2 * s * d * (1 + 4 * (k + m + s * d + 1)) +
      (d + 1) ^ 2 * (2 + (d + 1) ^ 2 * s * d) := by
  have hcardI : Fintype.card (IntIdx d) ≤ (d + 1) ^ 2 := card_intIdx_le d
  rw [← (ptClauseEquiv k m s d).symm.sum_comp]
  simp only [ptClauseEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_sum_type, Fintype.sum_unique,
    Fintype.sum_prod_type]
  have h1 : (ptLits (k := k) (m := m) (s := s) (d := d) .rootZero).length = 1 := rfl
  have h2 : ∑ r : { r : Fin (d + 1) // 0 < r.1 }, ∑ opt : Option (PTLabel k m s d),
      (ptLits (.rootActive r opt)).length ≤ 2 * (d + 1) * (k + m + s * d + 1) := by
    have hcardR : Fintype.card { r : Fin (d + 1) // 0 < r.1 } ≤ d + 1 :=
      (Fintype.card_subtype_le _).trans (by simp)
    simp only [ptLits, List.length_cons, List.length_nil, Finset.sum_const, Finset.card_univ,
      Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, smul_eq_mul]
    calc
      Fintype.card { r : Fin (d + 1) // 0 < r.1 } * ((k + m + s * d + 1) * 2)
          ≤ (d + 1) * ((k + m + s * d + 1) * 2) := Nat.mul_le_mul_right _ hcardR
      _ = 2 * (d + 1) * (k + m + s * d + 1) := by ring
  have h3 : (∑ I : IntIdx d, ∑ p : Fin k,
        (ptLits (k := k) (m := m) (s := s) (d := d) (.leafVar I p)).length) +
      (∑ I : IntIdx d, ∑ q : Fin m,
        (ptLits (k := k) (m := m) (s := s) (d := d) (.leafBit I q)).length) ≤
      (d + 1) ^ 2 * (k + 2 * m) := by
    simp only [ptLits, List.length_cons, List.length_nil, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    calc
      Fintype.card (IntIdx d) * (k * 1) + Fintype.card (IntIdx d) * (m * 2)
          = Fintype.card (IntIdx d) * (k + 2 * m) := by ring
      _ ≤ (d + 1) ^ 2 * (k + 2 * m) := Nat.mul_le_mul_right _ hcardI
  have h4 : (∑ I : IntIdx d, ∑ g : Fin s, ∑ r₁ : Fin d,
        (ptLits (k := k) (m := m) (s := s) (d := d) (.badSplit I g r₁)).length) +
      (∑ I : IntIdx d, ∑ g : Fin s, ∑ r₁ : Fin d, ∑ opt : Option (PTLabel k m s d),
        (ptLits (.leftChild I g r₁ opt)).length) +
      (∑ I : IntIdx d, ∑ g : Fin s, ∑ r₁ : Fin d, ∑ opt : Option (PTLabel k m s d),
        (ptLits (.rightChild I g r₁ opt)).length) ≤
      (d + 1) ^ 2 * s * d * (1 + 4 * (k + m + s * d + 1)) := by
    have hb : ∑ I : IntIdx d, ∑ g : Fin s, ∑ r₁ : Fin d,
        (ptLits (k := k) (m := m) (s := s) (d := d) (.badSplit I g r₁)).length =
        Fintype.card (IntIdx d) * s * d := by
      simp only [ptLits, List.length_cons, List.length_nil, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      ring
    have hl : ∑ I : IntIdx d, ∑ g : Fin s, ∑ r₁ : Fin d, ∑ opt : Option (PTLabel k m s d),
        (ptLits (.leftChild I g r₁ opt)).length ≤
        Fintype.card (IntIdx d) * s * d * (2 * (k + m + s * d + 1)) := by
      calc
        _ ≤ ∑ _I : IntIdx d, ∑ _g : Fin s, ∑ _r₁ : Fin d,
              ∑ _opt : Option (PTLabel k m s d), 2 := by
          refine Finset.sum_le_sum fun I _ ↦ Finset.sum_le_sum fun g _ ↦
            Finset.sum_le_sum fun r₁ _ ↦ Finset.sum_le_sum fun opt _ ↦ ?_
          simp only [ptLits]
          split_ifs <;> simp
        _ = Fintype.card (IntIdx d) * s * d * (2 * (k + m + s * d + 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_sum,
            Fintype.card_fin, Fintype.card_prod, smul_eq_mul]
          ring
    have hr' : ∑ I : IntIdx d, ∑ g : Fin s, ∑ r₁ : Fin d, ∑ opt : Option (PTLabel k m s d),
        (ptLits (.rightChild I g r₁ opt)).length ≤
        Fintype.card (IntIdx d) * s * d * (2 * (k + m + s * d + 1)) := by
      calc
        _ ≤ ∑ _I : IntIdx d, ∑ _g : Fin s, ∑ _r₁ : Fin d,
              ∑ _opt : Option (PTLabel k m s d), 2 := by
          refine Finset.sum_le_sum fun I _ ↦ Finset.sum_le_sum fun g _ ↦
            Finset.sum_le_sum fun r₁ _ ↦ Finset.sum_le_sum fun opt _ ↦ ?_
          simp only [ptLits]
          split_ifs <;> simp
        _ = Fintype.card (IntIdx d) * s * d * (2 * (k + m + s * d + 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_sum,
            Fintype.card_fin, Fintype.card_prod, smul_eq_mul]
          ring
    have hmul : Fintype.card (IntIdx d) * s * d ≤ (d + 1) ^ 2 * s * d :=
      Nat.mul_le_mul_right d (Nat.mul_le_mul_right s hcardI)
    calc
      _ ≤ Fintype.card (IntIdx d) * s * d +
            Fintype.card (IntIdx d) * s * d * (2 * (k + m + s * d + 1)) +
            Fintype.card (IntIdx d) * s * d * (2 * (k + m + s * d + 1)) := by omega
      _ = Fintype.card (IntIdx d) * s * d * (1 + 4 * (k + m + s * d + 1)) := by ring
      _ ≤ (d + 1) ^ 2 * s * d * (1 + 4 * (k + m + s * d + 1)) := Nat.mul_le_mul_right _ hmul
  have h5 : ∑ I : IntIdx d, (ptLits (k := k) (m := m) (s := s) (d := d) (.unspawned I)).length ≤
      (d + 1) ^ 2 * (2 + (d + 1) ^ 2 * s * d) := by
    calc
      _ ≤ ∑ _I : IntIdx d, (2 + (d + 1) ^ 2 * s * d) := by
        refine Finset.sum_le_sum fun I _ ↦ ?_
        simp only [ptLits, List.length_append, List.length_cons, List.length_nil, List.length_map,
          Finset.length_toList]
        have hrl : (if I.1.1.1 = 0 then [((Sum.inr ⟨.inl (), I.1.2⟩ :
            Empty ⊕ Σ x : PTDom m d, PTFib k m s d x), false)] else []).length ≤ 1 := by
          split_ifs <;> simp
        have hfilt : ((Finset.univ : Finset (IntIdx d × Fin s × Fin d)).filter
            fun t ↦ spawnsChild t.1 I t.2.2).card ≤ (d + 1) ^ 2 * s * d := by
          calc
            _ ≤ (Finset.univ : Finset (IntIdx d × Fin s × Fin d)).card :=
              Finset.card_filter_le _ _
            _ = Fintype.card (IntIdx d) * (s * d) := by simp
            _ = Fintype.card (IntIdx d) * s * d := by ring
            _ ≤ (d + 1) ^ 2 * s * d := Nat.mul_le_mul_right d (Nat.mul_le_mul_right s hcardI)
        omega
      _ = Fintype.card (IntIdx d) * (2 + (d + 1) ^ 2 * s * d) := by simp
      _ ≤ (d + 1) ^ 2 * (2 + (d + 1) ^ 2 * s * d) := Nat.mul_le_mul_right _ hcardI
  omega

end ParseTreeClauseSum

end CslibFrontier.Computability.Circuit.Arithmetic
