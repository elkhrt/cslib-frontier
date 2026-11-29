module

public import CslibFrontier.Computability.Circuit.Boolean.Hastad.BlockSwitching
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Depth Hierarchy Lower Bound for Alternating Sipser Trees

This module proves that a depth-`d` layered alternating circuit (`LayeredCircuit`) of gate count
at most `G` on top of decision trees of depth at most `s` cannot compute the depth-`(d + 1)`
alternating Sipser tree `sipserEval topOr d W b` once `W` and `b` are sufficiently large relative
to `s`, `log G`, and `d`.

The proof proceeds by induction on `d`:
* Base case `d = 0`: `sipserEval topOr 0 W b` is an OR or AND of `b` bits, which has sensitivity
  `b`, so no decision tree of depth `< b` computes it.
* Inductive step `d + 1`: apply `blockSwitching_bound_general` to every depth-1 subtree of the
  circuit, together with `allTrueBlock_weight_bound` and `fewAliveBlocks_weight_bound` on the
  Sipser tree. Since the sum of the three bad-event weights is strictly less than the total weight,
  there exists a good block restriction `(s, v)` that collapses the circuit depth from `d + 1` to
  `d` while reducing the Sipser tree from `sipserEval topOr (d + 1) W b` to
  `sipserEval topOr d W (W / (2 * Q))`.
-/

public section

namespace CslibFrontier.Circuits.Boolean.Hastad

open Cslib Finset

/-! ### Alternating Sipser Trees -/

/-- Gate type (`true` = OR, `false` = AND) at level `d` below a root of type `topOr`. -/
@[expose] def botOr (topOr : Bool) (d : ℕ) : Bool :=
  if d % 2 = 0 then topOr else !topOr

theorem botOr_def (topOr : Bool) (d : ℕ) :
    botOr topOr d = if d % 2 = 0 then topOr else !topOr := rfl

theorem botOr_succ (topOr : Bool) (d : ℕ) : botOr topOr (d + 1) = !(botOr topOr d) := by
  unfold botOr
  by_cases h : d % 2 = 0
  · have h1 : (d + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (d + 1) % 2 = 0 := by omega
    simp [h, h1]

/-- Evaluate an OR (`isOr = true`) or AND (`isOr = false`) gate of fan-in `b`. -/
@[expose] def botGate (isOr : Bool) {b : ℕ} (f : Fin b → Bool) : Bool :=
  if isOr then decide (∃ j : Fin b, f j = true) else decide (∀ j : Fin b, f j = true)

theorem botGate_def (isOr : Bool) {b : ℕ} (f : Fin b → Bool) :
    botGate isOr f =
      if isOr then decide (∃ j : Fin b, f j = true) else decide (∀ j : Fin b, f j = true) := rfl

/-- Evaluate the depth-`(d + 1)` alternating Sipser tree with top gate `topOr`, upper fan-ins `W`,
and bottom fan-in `b`, on input `x : Fin (W ^ d) × Fin b → Bool`. -/
@[expose] def sipserEval (topOr : Bool) : (d W b : ℕ) → (Fin (W ^ d) × Fin b → Bool) → Bool
  | 0, _, b, x => botGate topOr fun j : Fin b => x (⟨0, by simp⟩, j)
  | d + 1, W, b, x =>
    sipserEval topOr d W W fun p =>
      botGate (botOr topOr (d + 1)) fun j : Fin b => x (finProdFinEquiv p, j)

theorem sipserEval_zero (topOr : Bool) (W b : ℕ) (x : Fin (W ^ 0) × Fin b → Bool) :
    sipserEval topOr 0 W b x = botGate topOr fun j : Fin b => x (⟨0, by simp⟩, j) := rfl

theorem sipserEval_succ (topOr : Bool) (d W b : ℕ) (x : Fin (W ^ (d + 1)) × Fin b → Bool) :
    sipserEval topOr (d + 1) W b x =
      sipserEval topOr d W W fun p =>
        botGate (botOr topOr (d + 1)) fun j : Fin b => x (finProdFinEquiv p, j) := rfl

/-- Collect the list of queried coordinates along the path of `x₀` in a decision tree. -/
private def pathQueries {b : ℕ} (x₀ : Fin b → Bool) : DecisionTree (Fin b) Bool → List (Fin b)
  | .leaf _ => []
  | .node i t₀ t₁ => i :: if x₀ i then pathQueries x₀ t₁ else pathQueries x₀ t₀

/-- A decision tree of depth `< b` cannot compute `botGate isOr` of fan-in `b`. -/
theorem exists_ne_botGate_of_depth_lt {b : ℕ} (isOr : Bool) (T : DecisionTree (Fin b) Bool)
    (hdepth : T.depth < b) :
    ∃ x : Fin b → Bool, T.eval x ≠ botGate isOr x := by
  let neutral : Bool := !isOr
  let x₀ : Fin b → Bool := fun _ => neutral
  have hlen : ∀ T' : DecisionTree (Fin b) Bool, (pathQueries x₀ T').length ≤ T'.depth := by
    intro T'
    induction T' with
    | leaf _ => simp [pathQueries]
    | node i t₀ t₁ ih₀ ih₁ =>
      simp only [pathQueries, List.length_cons, DecisionTree.depth]
      split_ifs <;> omega
  have hagree : ∀ (T' : DecisionTree (Fin b) Bool) (x : Fin b → Bool),
      (∀ i ∈ pathQueries x₀ T', x i = x₀ i) → T'.eval x = T'.eval x₀ := by
    intro T'
    induction T' with
    | leaf _ => intro _ _; rfl
    | node i t₀ t₁ ih₀ ih₁ =>
      intro x hx
      have hi : x i = x₀ i := hx i (by simp [pathQueries])
      simp only [DecisionTree.eval, hi]
      cases hxi : x₀ i
      · simp only [Bool.cond_false]
        apply ih₀
        intro j hj
        exact hx j (by simp [pathQueries, hxi, hj])
      · simp only [Bool.cond_true]
        apply ih₁
        intro j hj
        exact hx j (by simp [pathQueries, hxi, hj])
  have hlt : (pathQueries x₀ T).toFinset.card < Fintype.card (Fin b) := by
    calc (pathQueries x₀ T).toFinset.card ≤ (pathQueries x₀ T).length := List.toFinset_card_le _
      _ ≤ T.depth := hlen T
      _ < b := hdepth
      _ = Fintype.card (Fin b) := (Fintype.card_fin b).symm
  have hex : ∃ j₀ : Fin b, j₀ ∉ pathQueries x₀ T := by
    by_contra hall
    push Not at hall
    have huniv : (pathQueries x₀ T).toFinset = Finset.univ := by
      ext j; simp [hall j]
    rw [huniv, Finset.card_univ] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨j₀, hj₀⟩ := hex
  let x₁ : Fin b → Bool := fun j => if j = j₀ then !neutral else neutral
  have hevalEq : T.eval x₁ = T.eval x₀ := by
    apply hagree
    intro i hi
    have hne : i ≠ j₀ := fun h => hj₀ (h ▸ hi)
    simp [x₁, x₀, hne]
  have hgateNe : botGate isOr x₁ ≠ botGate isOr x₀ := by
    cases isOr
    · -- AND: `x₀` is all `true` (`botGate = true`), `x₁` has `false` at `j₀` (`botGate = false`)
      have h0 : botGate false x₀ = true := by simp [botGate, x₀, neutral]
      have h1 : botGate false x₁ = false := by
        simp only [botGate, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_forall]
        exact ⟨j₀, by simp [x₁, neutral]⟩
      rw [h0, h1]; decide
    · -- OR: `x₀` is all `false` (`botGate = false`), `x₁` has `true` at `j₀` (`botGate = true`)
      have h0 : botGate true x₀ = false := by simp [botGate, x₀, neutral]
      have h1 : botGate true x₁ = true := by
        simp only [botGate, ↓reduceIte, decide_eq_true_eq]
        exact ⟨j₀, by simp [x₁, neutral]⟩
      rw [h0, h1]; decide
  by_cases h0 : T.eval x₀ = botGate isOr x₀
  · exact ⟨x₁, by rw [hevalEq, h0]; exact hgateNe.symm⟩
  · exact ⟨x₀, h0⟩

/-! ### Layered Alternating Circuits over Decision Trees -/

/-- A depth-`d` alternating tree circuit on top of decision trees over variable type `ι`:
depth `0` is a `DecisionTree ι Bool`, and depth `d + 1` is a pair `(isOr, children)` of a gate
polarity (`true` = OR, `false` = AND) and a list of depth-`d` subcircuits. -/
@[expose] def LayeredCircuit (ι : Type*) : ℕ → Type _
  | 0 => DecisionTree ι Bool
  | d + 1 => Bool × List (LayeredCircuit ι d)

/-- Evaluate a `LayeredCircuit` on an input `x : ι → Bool`. -/
@[expose] def LayeredCircuit.eval {ι : Type*} : ∀ {d : ℕ}, LayeredCircuit ι d → (ι → Bool) → Bool
  | 0, T, x => DecisionTree.eval T x
  | _ + 1, (true, cs), x => cs.any fun c => LayeredCircuit.eval c x
  | _ + 1, (false, cs), x => cs.all fun c => LayeredCircuit.eval c x

theorem LayeredCircuit.eval_zero {ι : Type*} (T : DecisionTree ι Bool) (x : ι → Bool) :
    LayeredCircuit.eval (d := 0) T x = DecisionTree.eval T x := rfl

theorem LayeredCircuit.eval_succ_true {ι : Type*} {d : ℕ} (cs : List (LayeredCircuit ι d))
    (x : ι → Bool) :
    LayeredCircuit.eval (d := d + 1) (true, cs) x = cs.any fun c => LayeredCircuit.eval c x := rfl

theorem LayeredCircuit.eval_succ_false {ι : Type*} {d : ℕ} (cs : List (LayeredCircuit ι d))
    (x : ι → Bool) :
    LayeredCircuit.eval (d := d + 1) (false, cs) x = cs.all fun c => LayeredCircuit.eval c x := rfl

/-- Number of unbounded-fan-in gates (levels `1..d`) in a `LayeredCircuit`. -/
@[expose] def LayeredCircuit.gateCount {ι : Type*} : ∀ {d : ℕ}, LayeredCircuit ι d → ℕ
  | 0, _ => 0
  | _ + 1, (_, cs) => 1 + (cs.map fun c => LayeredCircuit.gateCount c).sum

theorem LayeredCircuit.gateCount_zero {ι : Type*} (T : DecisionTree ι Bool) :
    LayeredCircuit.gateCount (d := 0) T = 0 := rfl

theorem LayeredCircuit.gateCount_succ {ι : Type*} {d : ℕ} (b : Bool)
    (cs : List (LayeredCircuit ι d)) :
    LayeredCircuit.gateCount (d := d + 1) (b, cs) =
      1 + (cs.map fun c => LayeredCircuit.gateCount c).sum := rfl

/-- Maximum depth of any base decision tree in a `LayeredCircuit`. -/
@[expose] def LayeredCircuit.baseDepth {ι : Type*} : ∀ {d : ℕ}, LayeredCircuit ι d → ℕ
  | 0, T => T.depth
  | _ + 1, (_, cs) => (cs.map fun c => LayeredCircuit.baseDepth c).foldl max 0

theorem LayeredCircuit.baseDepth_zero {ι : Type*} (T : DecisionTree ι Bool) :
    LayeredCircuit.baseDepth (d := 0) T = T.depth := rfl

theorem LayeredCircuit.baseDepth_succ {ι : Type*} {d : ℕ} (b : Bool)
    (cs : List (LayeredCircuit ι d)) :
    LayeredCircuit.baseDepth (d := d + 1) (b, cs) =
      (cs.map fun c => LayeredCircuit.baseDepth c).foldl max 0 := rfl

theorem foldl_max_le {l : List ℕ} {a b : ℕ} (ha : a ≤ b) (hl : ∀ x ∈ l, x ≤ b) :
    l.foldl max a ≤ b := by
  induction l generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (max_le ha (hl x List.mem_cons_self))
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem le_foldl_max_init {l : List ℕ} {a : ℕ} : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact (le_max_left a x).trans ih

theorem mem_le_foldl_max {l : List ℕ} {a x : ℕ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact (le_max_right a x).trans le_foldl_max_init
    · exact ih hrest

/-- Extract the list of all depth-1 subtrees of a `LayeredCircuit` of depth `d + 1`. -/
def LayeredCircuit.depth1List {ι : Type*} :
    ∀ {d : ℕ}, LayeredCircuit ι (d + 1) → List (LayeredCircuit ι 1)
  | 0, c => [c]
  | _ + 1, (_, cs) => cs.flatMap fun c => LayeredCircuit.depth1List c

theorem LayeredCircuit.length_depth1List_le_gateCount {ι : Type*} :
    ∀ {d : ℕ} (c : LayeredCircuit ι (d + 1)),
      (LayeredCircuit.depth1List c).length ≤ LayeredCircuit.gateCount c
  | 0, (b, cs) => by
    change [(b, cs)].length ≤ 1 + (cs.map fun _ => 0).sum
    simp only [List.length_singleton]
    omega
  | d + 1, (_, cs) => by
    simp only [depth1List, gateCount, List.length_flatMap]
    have hsum : ∀ l : List (LayeredCircuit ι (d + 1)),
        (l.map fun c => (LayeredCircuit.depth1List c).length).sum ≤
          (l.map fun c => LayeredCircuit.gateCount c).sum := by
      intro l
      induction l with
      | nil => exact le_rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (length_depth1List_le_gateCount x) ih
    exact (hsum cs).trans (Nat.le_add_left _ _)

theorem LayeredCircuit.baseDepth_le_of_mem_depth1List {ι : Type*} :
    ∀ {d : ℕ} {c : LayeredCircuit ι (d + 1)} {sub : LayeredCircuit ι 1},
      sub ∈ LayeredCircuit.depth1List c →
        LayeredCircuit.baseDepth sub ≤ LayeredCircuit.baseDepth c
  | 0, c, sub, h => by
    simp only [depth1List, List.mem_singleton] at h
    subst h; exact le_rfl
  | _ + 1, (_, cs), sub, h => by
    simp only [depth1List, List.mem_flatMap] at h
    obtain ⟨child, hchild, hsub⟩ := h
    exact (baseDepth_le_of_mem_depth1List hsub).trans
      (mem_le_foldl_max (List.mem_map_of_mem hchild))

/-- Collapse a depth-`(d + 1)` circuit to depth `d` by replacing each depth-1 subtree `sub` with
`replace sub : DecisionTree ι' Bool`. -/
def LayeredCircuit.collapse {ι ι' : Type*} (replace : LayeredCircuit ι 1 → DecisionTree ι' Bool) :
    ∀ {d : ℕ}, LayeredCircuit ι (d + 1) → LayeredCircuit ι' d
  | 0, c => replace c
  | _ + 1, (isOr, cs) => (isOr, cs.map fun c => LayeredCircuit.collapse replace c)

theorem LayeredCircuit.gateCount_collapse_le {ι ι' : Type*}
    (replace : LayeredCircuit ι 1 → DecisionTree ι' Bool) :
    ∀ {d : ℕ} (c : LayeredCircuit ι (d + 1)),
      LayeredCircuit.gateCount (LayeredCircuit.collapse replace c) ≤ LayeredCircuit.gateCount c
  | 0, (_, _) => Nat.zero_le _
  | d + 1, (_, cs) => by
    simp only [collapse, gateCount, List.map_map]
    have hsum : ∀ l : List (LayeredCircuit ι (d + 1)),
        (l.map fun c => LayeredCircuit.gateCount (LayeredCircuit.collapse replace c)).sum ≤
          (l.map fun c => LayeredCircuit.gateCount c).sum := by
      intro l
      induction l with
      | nil => exact le_rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (gateCount_collapse_le replace x) ih
    exact Nat.add_le_add_left (hsum cs) 1

theorem LayeredCircuit.baseDepth_collapse_le {ι ι' : Type*}
    (replace : LayeredCircuit ι 1 → DecisionTree ι' Bool) {t : ℕ} :
    ∀ {d : ℕ} (c : LayeredCircuit ι (d + 1)),
      (∀ sub ∈ LayeredCircuit.depth1List c, (replace sub).depth ≤ t) →
      LayeredCircuit.baseDepth (LayeredCircuit.collapse replace c) ≤ t
  | 0, c, h => h c (by simp [depth1List])
  | _ + 1, (_, cs), h => by
    simp only [collapse, baseDepth, List.map_map]
    refine foldl_max_le (Nat.zero_le t) ?_
    intro x hx
    obtain ⟨child, hchild, rfl⟩ := List.mem_map.mp hx
    exact baseDepth_collapse_le replace child fun sub hsub =>
      h sub (by simp only [depth1List, List.mem_flatMap]; exact ⟨child, hchild, hsub⟩)

theorem LayeredCircuit.eval_collapse {ι ι' : Type*}
    (replace : LayeredCircuit ι 1 → DecisionTree ι' Bool)
    (Φ : (ι' → Bool) → (ι → Bool)) :
    ∀ {d : ℕ} (c : LayeredCircuit ι (d + 1)),
      (∀ sub ∈ LayeredCircuit.depth1List c, ∀ z,
        (replace sub).eval z = LayeredCircuit.eval sub (Φ z)) →
      ∀ z, LayeredCircuit.eval (LayeredCircuit.collapse replace c) z =
        LayeredCircuit.eval c (Φ z)
  | 0, c, h, z => h c (by simp [depth1List]) z
  | _ + 1, (isOr, cs), h, z => by
    cases isOr
    · rw [Bool.eq_iff_iff]
      simp only [collapse, eval, List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      exact ⟨fun h1 child hchild => by
        rw [← eval_collapse replace Φ child (fun sub hsub =>
          h sub (by simp only [depth1List, List.mem_flatMap]; exact ⟨child, hchild, hsub⟩)) z]
        exact h1 child hchild,
        fun h1 child hchild => by
        rw [eval_collapse replace Φ child (fun sub hsub =>
          h sub (by simp only [depth1List, List.mem_flatMap]; exact ⟨child, hchild, hsub⟩)) z]
        exact h1 child hchild⟩
    · rw [Bool.eq_iff_iff]
      simp only [collapse, eval, List.any_eq_true, List.mem_map]
      constructor
      · rintro ⟨_, ⟨child, hchild, rfl⟩, htrue⟩
        refine ⟨child, hchild, ?_⟩
        rw [← eval_collapse replace Φ child (fun sub hsub =>
          h sub (by simp only [depth1List, List.mem_flatMap]; exact ⟨child, hchild, hsub⟩)) z]
        exact htrue
      · rintro ⟨child, hchild, htrue⟩
        refine ⟨LayeredCircuit.collapse replace child, ⟨child, hchild, rfl⟩, ?_⟩
        rw [eval_collapse replace Φ child (fun sub hsub =>
          h sub (by simp only [depth1List, List.mem_flatMap]; exact ⟨child, hchild, hsub⟩)) z]
        exact htrue

/-! ### Converting Depth-1 Subtrees to Clean Block-DNFs and Decision Tree Substitution -/

/-- Monotonicity of `BlockDNF.IsClean` in the width bound. -/
theorem BlockDNF.isClean_mono {m b t₁ t₂ : ℕ} {F : BlockDNF m b} (hF : F.IsClean t₁)
    (hle : t₁ ≤ t₂) : F.IsClean t₂ :=
  fun C hC => ⟨(hF C hC).1.trans hle, (hF C hC).2⟩

/-- Every depth-1 circuit `sub` of base depth `≤ t` is represented by `(negOut, F)` where `F` is a
clean `t`-DNF and `LayeredCircuit.eval sub x = if negOut then !F.eval x else F.eval x`. -/
def depth1ToBlockDNF {m b : ℕ} :
    LayeredCircuit (Fin m × Fin b) 1 → Bool × BlockDNF m b
  | (true, cs) => (false, cs.flatMap fun c => dtToDNF c)
  | (false, cs) => (true, cs.flatMap fun c => dtToDNF (dtNeg c))

theorem depth1ToBlockDNF_isClean {m b t : ℕ} (sub : LayeredCircuit (Fin m × Fin b) 1)
    (hdepth : LayeredCircuit.baseDepth sub ≤ t) :
    (depth1ToBlockDNF sub).2.IsClean t := by
  rcases sub with ⟨isOr, cs⟩
  let ts : List (DecisionTree (Fin m × Fin b) Bool) := cs
  cases isOr
  · intro C hC
    have hC' : C ∈ ts.flatMap (fun c => dtToDNF (dtNeg c)) := hC
    rw [List.mem_flatMap] at hC'
    obtain ⟨c, hc, hCmem⟩ := hC'
    have hcle : c.depth ≤ t := (mem_le_foldl_max (List.mem_map_of_mem hc)).trans hdepth
    have hcl := dtToDNF_isClean (dtNeg c) C hCmem
    rw [dtNeg_depth] at hcl
    exact ⟨hcl.1.trans hcle, hcl.2⟩
  · intro C hC
    have hC' : C ∈ ts.flatMap (fun c => dtToDNF c) := hC
    rw [List.mem_flatMap] at hC'
    obtain ⟨c, hc, hCmem⟩ := hC'
    have hcle : c.depth ≤ t := (mem_le_foldl_max (List.mem_map_of_mem hc)).trans hdepth
    have hcl := dtToDNF_isClean c C hCmem
    exact ⟨hcl.1.trans hcle, hcl.2⟩

theorem depth1ToBlockDNF_eval {m b : ℕ} (sub : LayeredCircuit (Fin m × Fin b) 1)
    (x : Fin m × Fin b → Bool) :
    LayeredCircuit.eval sub x =
      if (depth1ToBlockDNF sub).1 then !(depth1ToBlockDNF sub).2.eval x
      else (depth1ToBlockDNF sub).2.eval x := by
  rcases sub with ⟨isOr, cs⟩
  let ts : List (DecisionTree (Fin m × Fin b) Bool) := cs
  cases isOr
  · change ts.all (fun c => DecisionTree.eval c x) =
      !(ts.flatMap fun c => dtToDNF (dtNeg c)).any (fun C => C.eval x)
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', List.all_eq_true, List.any_eq_false]
    constructor
    · intro hall C hC
      rw [List.mem_flatMap] at hC
      obtain ⟨c, hc, hCmem⟩ := hC
      have h1 : (dtToDNF (dtNeg c)).eval x = false := by
        rw [dtToDNF_eval, dtNeg_eval, hall c hc]; rfl
      simp only [BlockDNF.eval_def, List.any_eq_false] at h1
      exact h1 C hCmem
    · intro hnone c hc
      have h1 : (dtToDNF (dtNeg c)).eval x = false := by
        simp only [BlockDNF.eval_def, List.any_eq_false]
        intro C hCmem
        exact hnone C (List.mem_flatMap.mpr ⟨c, hc, hCmem⟩)
      rw [dtToDNF_eval, dtNeg_eval] at h1
      cases hc_val : DecisionTree.eval c x <;> simp_all
  · change ts.any (fun c => DecisionTree.eval c x) =
      (ts.flatMap fun c => dtToDNF c).any (fun C => C.eval x)
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨c, hc, hcx⟩
      have h1 : (dtToDNF c).eval x = true := by rw [dtToDNF_eval, hcx]
      simp only [BlockDNF.eval_def, List.any_eq_true] at h1
      obtain ⟨C, hCmem, hCx⟩ := h1
      exact ⟨C, List.mem_flatMap.mpr ⟨c, hc, hCmem⟩, hCx⟩
    · rintro ⟨C, hC, hCx⟩
      rw [List.mem_flatMap] at hC
      obtain ⟨c, hc, hCmem⟩ := hC
      refine ⟨c, hc, ?_⟩
      have h1 : (dtToDNF c).eval x = true := by
        simp only [BlockDNF.eval_def, List.any_eq_true]
        exact ⟨C, hCmem, hCx⟩
      rwa [dtToDNF_eval] at h1

/-- Substitute variables of a decision tree along a partial map `f : ι → Option ι'`, fixing
unmapped variables to `defaultVal`. -/
def dtSubstOpt {ι ι' : Type*} (f : ι → Option ι') (defaultVal : Bool) :
    DecisionTree ι Bool → DecisionTree ι' Bool
  | .leaf val => .leaf val
  | .node i t₀ t₁ =>
    match f i with
    | none => if defaultVal then dtSubstOpt f defaultVal t₁ else dtSubstOpt f defaultVal t₀
    | some p => .node p (dtSubstOpt f defaultVal t₀) (dtSubstOpt f defaultVal t₁)

theorem dtSubstOpt_depth_le {ι ι' : Type*} (f : ι → Option ι') (defaultVal : Bool)
    (T : DecisionTree ι Bool) :
    (dtSubstOpt f defaultVal T).depth ≤ T.depth := by
  induction T with
  | leaf _ => exact le_rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [dtSubstOpt, DecisionTree.depth]
    cases f i with
    | none =>
      cases defaultVal
      · exact ih₀.trans ((le_max_left _ _).trans (Nat.le_succ _))
      · exact ih₁.trans ((le_max_right _ _).trans (Nat.le_succ _))
    | some p =>
      simp only [DecisionTree.depth]
      exact Nat.add_le_add_right (max_le_max ih₀ ih₁) 1

theorem dtSubstOpt_eval {ι ι' : Type*} (f : ι → Option ι') (defaultVal : Bool)
    (T : DecisionTree ι Bool) (z : ι' → Bool) :
    (dtSubstOpt f defaultVal T).eval z =
      T.eval (fun i => (f i).elim defaultVal z) := by
  induction T with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [dtSubstOpt, DecisionTree.eval]
    cases hfi : f i with
    | none =>
      cases defaultVal <;> simp [ih₀, ih₁]
    | some p =>
      cases z p <;> simp [DecisionTree.eval, ih₀, ih₁]

/-! ### Sipser Tree Reduction Under Good Block Restrictions -/

/-- Two Sipser trees with the same bottom-layer gate values evaluate identically. -/
theorem sipserEval_congr_bot (topOr : Bool) :
    ∀ (d W b₁ b₂ : ℕ) (f : Fin (W ^ d) × Fin b₁ → Bool) (g : Fin (W ^ d) × Fin b₂ → Bool),
      (∀ p : Fin (W ^ d),
        botGate (botOr topOr d) (fun j => f (p, j)) =
        botGate (botOr topOr d) (fun j => g (p, j))) →
      sipserEval topOr d W b₁ f = sipserEval topOr d W b₂ g
  | 0, W, b₁, b₂, f, g, h => by
    simpa [sipserEval, botOr] using h ⟨0, by simp⟩
  | d + 1, W, b₁, b₂, f, g, h => by
    simp only [sipserEval]
    congr 1; funext p
    exact h (finProdFinEquiv p)

/-- Under a good block restriction `(s, v)` (every block has a `false` slot in `v`, and every
parent group has at least `b'` alive blocks in `s`), there exists a partial coordinate map
`coordMap : Fin (W ^ (d + 1)) → Option (Fin (W ^ d) × Fin b')` such that lifting any input
`z : Fin (W ^ d) × Fin b' → Bool` via `coordMap` (with neutral default `botOr topOr (d + 1)`)
reduces `sipserEval topOr (d + 1) W b` under `proj s v` to `sipserEval topOr d W b' z`. -/
theorem exists_sipser_reduction (topOr : Bool) {d W b b' : ℕ}
    (s : Fin (W ^ (d + 1)) → Bool) (v : Fin (W ^ (d + 1)) → Fin b → Bool)
    (hvGood : ∀ i : Fin (W ^ (d + 1)), ∃ j : Fin b, v i j = false)
    (hsGood : ∀ g : Fin (W ^ d),
      b' ≤ (Finset.univ.filter fun c : Fin W => s (finProdFinEquiv (g, c)) = true).card) :
    ∃ coordMap : Fin (W ^ (d + 1)) → Option (Fin (W ^ d) × Fin b'),
      ∀ z : Fin (W ^ d) × Fin b' → Bool,
        let isBotOr := botOr topOr (d + 1)
        let proj := if isBotOr then blockProjNeg else blockProj
        let liftY : Fin (W ^ (d + 1)) → Bool := fun i =>
          match coordMap i with
          | none => isBotOr
          | some p => z p
        sipserEval topOr (d + 1) W b (proj s v liftY) = sipserEval topOr d W b' z := by
  classical
  -- For each parent `g : Fin (W ^ d)`, choose an embedding `emb g : Fin b' ↪ Fin W` into alive
  -- blocks
  have hemb : ∀ g : Fin (W ^ d),
      ∃ emb : Fin b' ↪ Fin W, ∀ k : Fin b', s (finProdFinEquiv (g, emb k)) = true := by
    intro g
    set A := Finset.univ.filter fun c : Fin W => s (finProdFinEquiv (g, c)) = true
    have hcard : b' ≤ A.card := hsGood g
    let eA : Fin A.card ≃ A := A.equivFin.symm
    let emb : Fin b' ↪ Fin W :=
      ⟨fun k => (eA ⟨k.1, lt_of_lt_of_le k.2 hcard⟩).1, by
        intro k₁ k₂ h
        have hsub : eA ⟨k₁.1, lt_of_lt_of_le k₁.2 hcard⟩ =
            eA ⟨k₂.1, lt_of_lt_of_le k₂.2 hcard⟩ :=
          Subtype.ext h
        have hfin := eA.injective hsub
        exact Fin.ext (by simpa using congrArg Fin.val hfin)⟩
    refine ⟨emb, fun k => ?_⟩
    have hmem := (eA ⟨k.1, lt_of_lt_of_le k.2 hcard⟩).2
    exact (Finset.mem_filter.mp hmem).2
  choose emb hembAlive using hemb
  -- Define `coordMap` by inverting `emb g` on `(g, c) = finProdFinEquiv.symm i`
  let coordMap : Fin (W ^ (d + 1)) → Option (Fin (W ^ d) × Fin b') := fun i =>
    let gc := finProdFinEquiv.symm i
    if h : ∃ k : Fin b', emb gc.1 k = gc.2 then some (gc.1, h.choose) else none
  refine ⟨coordMap, fun z => ?_⟩
  dsimp only
  set isBotOr := botOr topOr (d + 1)
  set proj := if isBotOr then blockProjNeg else blockProj
  set liftY : Fin (W ^ (d + 1)) → Bool := fun i =>
    match coordMap i with
    | none => isBotOr
    | some p => z p
  -- Check `coordMap (finProdFinEquiv (g, emb g k)) = some (g, k)`
  have hcmEmb : ∀ (g : Fin (W ^ d)) (k : Fin b'),
      coordMap (finProdFinEquiv (g, emb g k)) = some (g, k) := by
    intro g k
    simp only [coordMap, Equiv.symm_apply_apply]
    have hex : ∃ k' : Fin b', emb g k' = emb g k := ⟨k, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hEq : hex.choose = k := (emb g).injective hex.choose_spec
    rw [hEq]
  have hcmSome : ∀ (g : Fin (W ^ d)) (c : Fin W) (p : Fin (W ^ d) × Fin b'),
      coordMap (finProdFinEquiv (g, c)) = some p → p.1 = g ∧ emb g p.2 = c := by
    intro g c p hp
    simp only [coordMap, Equiv.symm_apply_apply] at hp
    split_ifs at hp with hex
    · cases hp
      exact ⟨rfl, hex.choose_spec⟩
  -- Unfold one layer of `sipserEval` and use `sipserEval_congr_bot`
  simp only [sipserEval]
  apply sipserEval_congr_bot topOr d W W b'
  intro g
  have hparentOr : botOr topOr d = !isBotOr := by
    have h := botOr_succ topOr d
    cases h1 : botOr topOr d <;> simp_all [isBotOr]
  rw [hparentOr]
  cases hbot : botOr topOr (d + 1)
  · -- Bottom layer is AND (`isBotOr = false`), parent layer is OR (`!isBotOr = true`)
    have hisBot : isBotOr = false := hbot
    simp only [proj, hisBot, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    have hblock : ∀ i : Fin (W ^ (d + 1)),
        botGate false (fun j : Fin b => blockProj s v liftY (i, j)) = (s i && liftY i) := by
      intro i
      obtain ⟨j₀, hj₀⟩ := hvGood i
      rw [Bool.eq_iff_iff]
      simp only [botGate, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, Bool.and_eq_true]
      constructor
      · intro hall
        have h0 := hall j₀
        simp only [blockProj_def, hj₀, Bool.false_or, Bool.and_eq_true] at h0
        exact h0
      · intro ⟨hsi, hyi⟩ j
        simp [blockProj_def, hsi, hyi]
    have hbotEq :
        botGate true (fun c : Fin W =>
          botGate false (fun j : Fin b => blockProj s v liftY (finProdFinEquiv (g, c), j))) =
        botGate true (fun c : Fin W =>
          s (finProdFinEquiv (g, c)) && liftY (finProdFinEquiv (g, c))) :=
      congrArg (botGate true) (funext fun c => hblock (finProdFinEquiv (g, c)))
    rw [hbotEq]
    rw [Bool.eq_iff_iff]
    simp only [botGate, ↓reduceIte, decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · rintro ⟨c, hsc, hlc⟩
      cases hcm : coordMap (finProdFinEquiv (g, c)) with
      | none => simp [liftY, hcm, hisBot] at hlc
      | some p =>
        obtain ⟨rfl, -⟩ := hcmSome g c p hcm
        refine ⟨p.2, ?_⟩
        simpa [liftY, hcm] using hlc
    · rintro ⟨k, hzk⟩
      refine ⟨emb g k, hembAlive g k, ?_⟩
      simp [liftY, hcmEmb g k, hzk]
  · -- Bottom layer is OR (`isBotOr = true`), parent layer is AND (`!isBotOr = false`)
    have hisBot : isBotOr = true := hbot
    simp only [proj, hisBot, ↓reduceIte, Bool.not_true]
    have hblock : ∀ i : Fin (W ^ (d + 1)),
        botGate true (fun j : Fin b => blockProjNeg s v liftY (i, j)) = (!s i || liftY i) := by
      intro i
      obtain ⟨j₀, hj₀⟩ := hvGood i
      rw [Bool.eq_iff_iff]
      simp only [botGate, ↓reduceIte, decide_eq_true_eq]
      constructor
      · rintro ⟨j, hj⟩
        rw [blockProjNeg_def, blockProj_def] at hj
        cases hs : s i <;> cases hy : liftY i <;> cases hv : v i j <;> simp_all
      · intro hsy
        refine ⟨j₀, ?_⟩
        rw [blockProjNeg_def, blockProj_def]
        cases hs : s i <;> cases hy : liftY i <;> simp_all
    have hbotEq :
        botGate false (fun c : Fin W =>
          botGate true (fun j : Fin b => blockProjNeg s v liftY (finProdFinEquiv (g, c), j))) =
        botGate false (fun c : Fin W =>
          !s (finProdFinEquiv (g, c)) || liftY (finProdFinEquiv (g, c))) :=
      congrArg (botGate false) (funext fun c => hblock (finProdFinEquiv (g, c)))
    rw [hbotEq]
    rw [Bool.eq_iff_iff]
    simp only [botGate, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, Bool.or_eq_true,
      Bool.not_eq_true']
    constructor
    · intro hall k
      have hk := hall (emb g k)
      rcases hk with hs0 | hl1
      · exact absurd (hembAlive g k) (by simp [hs0])
      · simpa [liftY, hcmEmb g k] using hl1
    · intro hall c
      cases hcm : coordMap (finProdFinEquiv (g, c)) with
      | none => exact Or.inr (by simp [liftY, hcm, hisBot])
      | some p =>
        obtain ⟨rfl, -⟩ := hcmSome g c p hcm
        exact Or.inr (by simp [liftY, hcm, hall p.2])

/-! ### Main Depth Hierarchy Lower Bound Theorem -/

/-- **Alternating Sipser Depth Lower Bound** (inductive form): no depth-`d` `LayeredCircuit` of
gate count `≤ G` and base decision-tree depth `≤ r` can compute `sipserEval topOr d W b` once the
four quantitative threshold inequalities hold. -/
theorem sipser_depth_lower_bound (topOr : Bool) :
    ∀ (d W b r G : ℕ),
      1 ≤ r → 1 ≤ W → 4 * G ≤ 2 ^ r →
      r < b → r < W / (2 * (24 * r + 1)) →
      4 * ((W ^ d : ℕ) : ℝ) < Real.exp ((b : ℝ) / ((r + 1 : ℕ) : ℝ)) →
      4 * ((W ^ d : ℕ) : ℝ) <
        Real.exp (((W / (2 * (24 * r + 1)) : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) →
      4 * ((W ^ d : ℕ) : ℝ) < Real.exp ((W : ℝ) / ((8 * (24 * r + 1) : ℕ) : ℝ)) →
      ∀ (C : LayeredCircuit (Fin (W ^ d) × Fin b) d),
        LayeredCircuit.gateCount C ≤ G → LayeredCircuit.baseDepth C ≤ r →
        ∃ x : Fin (W ^ d) × Fin b → Bool,
          LayeredCircuit.eval C x ≠ sipserEval topOr d W b x
  | 0, W, b, r, G, _, _, _, hb_gt, _, _, _, _, T, _, hdepth => by
    -- Base case `d = 0`: `T : DecisionTree (Fin 1 × Fin b) Bool` with `T.depth ≤ r < b`
    let T' : DecisionTree (Fin b) Bool :=
      dtSubstOpt (fun p : Fin (W ^ 0) × Fin b => some p.2) false T
    have hT'_depth : T'.depth < b :=
      (dtSubstOpt_depth_le _ _ T).trans_lt (lt_of_le_of_lt hdepth hb_gt)
    obtain ⟨x₀, hx₀⟩ := exists_ne_botGate_of_depth_lt topOr T' hT'_depth
    refine ⟨fun p => x₀ p.2, ?_⟩
    change DecisionTree.eval T (fun p => x₀ p.2) ≠
      botGate topOr (fun j : Fin b => x₀ j)
    have hTeval : DecisionTree.eval T (fun p => x₀ p.2) = T'.eval x₀ := by
      have h := (dtSubstOpt_eval (fun p : Fin (W ^ 0) × Fin b => some p.2) false T x₀).symm
      simpa [Option.elim, T'] using h
    rw [hTeval]
    exact hx₀
  | d + 1, W, b, r, G, hr, hW, hG, hb_gt, hb'_gt, hb_exp, hb'_exp, hW_exp, C, hGC, hdepth => by
    classical
    let P : ℕ := r + 1
    let Q : ℕ := 24 * r + 1
    let m : ℕ := W ^ (d + 1)
    let p : ℕ := W ^ d
    let b' : ℕ := W / (2 * Q)
    let isBotOr : Bool := botOr topOr (d + 1)
    let proj : (Fin m → Bool) → (Fin m → Fin b → Bool) → (Fin m → Bool) → Fin m × Fin b → Bool :=
      if isBotOr then blockProjNeg else blockProj
    let total : ℝ := ((Q ^ m * P ^ (m * b) : ℕ) : ℝ)
    have hQ1 : 1 ≤ Q := by omega
    have hP1 : 1 ≤ P := by omega
    have htotPos : (0 : ℝ) < total := by
      simp only [total, Nat.cast_mul, Nat.cast_pow]
      positivity
    -- Three bad predicates on `(s, v)`
    let P1 : (Fin m → Bool) × (Fin m → Fin b → Bool) → Prop :=
      fun sv => ∃ i : Fin m, ∀ j : Fin b, sv.2 i j = true
    let P2 : (Fin m → Bool) × (Fin m → Fin b → Bool) → Prop :=
      fun sv => ∃ g : Fin p, (Finset.univ.filter fun c : Fin W =>
        sv.1 (finProdFinEquiv (g, c)) = true).card ≤ b'
    let P3 : (Fin m → Bool) × (Fin m → Fin b → Bool) → Prop :=
      fun sv => ∃ sub ∈ LayeredCircuit.depth1List C,
        r ≤ DecisionTree.complexity (fun y => LayeredCircuit.eval sub (proj sv.1 sv.2 y))
    let w : (Fin m → Bool) × (Fin m → Fin b → Bool) → ℝ :=
      fun sv => (blockWeight Q P sv.1 sv.2 : ℝ)
    -- Bound weight of `P1` by `< total / 4`
    have hB1 : ∑ sv, (if P1 sv then w sv else 0) < total / 4 := by
      rw [← Finset.sum_filter]
      have h1 := allTrueBlock_weight_bound (Q := Q) (P := P) (m := m) (b := b) hQ1 hP1
      have hlt : (m : ℝ) * Real.exp (-(b : ℝ) / (P : ℝ)) < 1 / 4 := by
        rw [neg_div, Real.exp_neg]
        have hexpPos : (0 : ℝ) < Real.exp ((b : ℝ) / (P : ℝ)) := Real.exp_pos _
        rw [← div_eq_mul_inv, div_lt_div_iff₀ hexpPos (by norm_num : (0 : ℝ) < 4)]
        linarith
      calc ∑ sv ∈ Finset.univ.filter P1, w sv
          ≤ (m : ℝ) * Real.exp (-(b : ℝ) / (P : ℝ)) * total := by
            convert h1 using 1
        _ < (1 / 4 : ℝ) * total := mul_lt_mul_of_pos_right hlt htotPos
        _ = total / 4 := by ring
    -- Bound weight of `P2` by `< total / 4`
    have hB2 : ∑ sv, (if P2 sv then w sv else 0) < total / 4 := by
      rw [← Finset.sum_filter]
      have h2 := fewAliveBlocks_weight_bound (Q := Q) (P := P) (p := p) (W := W) (b := b) hQ1 hP1
      have hpm : (p : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (show W ^ d ≤ W ^ (d + 1) from Nat.pow_le_pow_right hW (Nat.le_succ d))
      have hlt : (p : ℝ) * Real.exp (-(W : ℝ) / (8 * (Q : ℝ))) < 1 / 4 := by
        rw [neg_div, Real.exp_neg]
        have hexpPos : (0 : ℝ) < Real.exp ((W : ℝ) / (8 * (Q : ℝ))) := Real.exp_pos _
        rw [← div_eq_mul_inv, div_lt_div_iff₀ hexpPos (by norm_num : (0 : ℝ) < 4)]
        have hW_exp' : 4 * (m : ℝ) < Real.exp ((W : ℝ) / (8 * (Q : ℝ))) := by
          simpa [m, Q, Nat.cast_mul] using hW_exp
        linarith
      have h2' : ∑ sv ∈ Finset.univ.filter P2, w sv ≤
          (p : ℝ) * Real.exp (-(W : ℝ) / (8 * (Q : ℝ))) * total := by
        have hmEq : m = p * W := by simp [m, p, pow_succ]
        rw [show total = ((Q ^ (p * W) * P ^ ((p * W) * b) : ℕ) : ℝ) by
          simp only [total, hmEq]]
        have heqSum : ∑ sv ∈ Finset.univ.filter P2, w sv =
            ∑ sv ∈ Finset.univ.filter
              (fun sv : (Fin (p * W) → Bool) × (Fin (p * W) → Fin b → Bool) =>
                ∃ g : Fin p, (Finset.univ.filter fun c : Fin W =>
                sv.1 (finProdFinEquiv (g, c)) = true).card ≤ W / (2 * Q)),
              (blockWeight Q P sv.1 sv.2 : ℝ) := by
          dsimp only [P2, b', w, m, p, pow_succ]
          congr 1
        rw [heqSum]
        exact h2
      calc ∑ sv ∈ Finset.univ.filter P2, w sv
          ≤ (p : ℝ) * Real.exp (-(W : ℝ) / (8 * (Q : ℝ))) * total := h2'
        _ < (1 / 4 : ℝ) * total := mul_lt_mul_of_pos_right hlt htotPos
        _ = total / 4 := by ring
    -- Bound weight of `P3` by `≤ total / 4`
    have hB3 : ∑ sv, (if P3 sv then w sv else 0) ≤ total / 4 := by
      have hsw : ∀ sub ∈ (LayeredCircuit.depth1List C).toFinset,
          ∑ sv, (if r ≤ DecisionTree.complexity
              (fun y => LayeredCircuit.eval sub (proj sv.1 sv.2 y))
            then w sv else 0) ≤ total / (2 : ℝ) ^ r := by
        intro sub hsubMem
        rw [← Finset.sum_filter]
        have hsubIn : sub ∈ LayeredCircuit.depth1List C := List.mem_toFinset.mp hsubMem
        have hsubD : LayeredCircuit.baseDepth sub ≤ r :=
          (LayeredCircuit.baseDepth_le_of_mem_depth1List hsubIn).trans hdepth
        have hcl := depth1ToBlockDNF_isClean sub hsubD
        have hbound := blockSwitching_bound_general (m := m) (b := b) (t := r) (r := r)
          hr hr isBotOr (depth1ToBlockDNF sub).1 (depth1ToBlockDNF sub).2 hcl
        have hfunEq : ∀ (s : Fin m → Bool) (v : Fin m → Fin b → Bool),
            (fun y => LayeredCircuit.eval sub (proj s v y)) =
            (fun y =>
              let val := (depth1ToBlockDNF sub).2.eval (proj s v y)
              if (depth1ToBlockDNF sub).1 then !val else val) := fun s v => by
          funext y; exact depth1ToBlockDNF_eval sub (proj s v y)
        convert hbound using 1
        simp only [P, Q, proj, hfunEq, w]
      have hcardLe : ((LayeredCircuit.depth1List C).toFinset.card : ℝ) ≤ (G : ℝ) := by
        exact_mod_cast ((List.toFinset_card_le _).trans
          ((LayeredCircuit.length_depth1List_le_gateCount C).trans hGC))
      have hG4 : (G : ℝ) / (2 : ℝ) ^ r ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
        have hGr : 4 * (G : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hG
        linarith
      calc ∑ sv, (if P3 sv then w sv else 0)
          ≤ ∑ sv, ∑ sub ∈ (LayeredCircuit.depth1List C).toFinset,
              (if r ≤ DecisionTree.complexity
                  (fun y => LayeredCircuit.eval sub (proj sv.1 sv.2 y))
                then w sv else 0) := by
            refine Finset.sum_le_sum fun sv _ => ?_
            split_ifs with h
            · obtain ⟨sub, hsubIn, hsubR⟩ := h
              have hle := Finset.single_le_sum
                (f := fun sub' =>
                  if r ≤ DecisionTree.complexity
                      (fun y => LayeredCircuit.eval sub' (proj sv.1 sv.2 y))
                  then w sv else 0)
                (fun _ _ => by split_ifs <;> positivity) (List.mem_toFinset.mpr hsubIn)
              simpa [hsubR] using hle
            · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        _ = ∑ sub ∈ (LayeredCircuit.depth1List C).toFinset,
              ∑ sv, (if r ≤ DecisionTree.complexity
                  (fun y => LayeredCircuit.eval sub (proj sv.1 sv.2 y))
                then w sv else 0) := Finset.sum_comm
        _ ≤ ∑ _sub ∈ (LayeredCircuit.depth1List C).toFinset, total / (2 : ℝ) ^ r :=
            Finset.sum_le_sum hsw
        _ = ((LayeredCircuit.depth1List C).toFinset.card : ℝ) * (total / (2 : ℝ) ^ r) := by simp
        _ ≤ (G : ℝ) * (total / (2 : ℝ) ^ r) := by gcongr
        _ = ((G : ℝ) / (2 : ℝ) ^ r) * total := by ring
        _ ≤ (1 / 4 : ℝ) * total := by gcongr
        _ = total / 4 := by ring
    -- Total bad weight is `< total`, so a good `(s, v)` exists!
    have hexGood : ∃ sv : (Fin m → Bool) × (Fin m → Fin b → Bool),
        ¬ P1 sv ∧ ¬ P2 sv ∧ ¬ P3 sv := by
      by_contra hall
      push Not at hall
      have htotEq : ∑ sv : (Fin m → Bool) × (Fin m → Fin b → Bool), w sv = total := by
        dsimp only [w, total]
        exact_mod_cast sum_blockWeight (Q := Q) (P := P) (m := m) (b := b) hQ1 hP1
      have hle : total ≤
          (∑ sv, if P1 sv then w sv else 0) +
          (∑ sv, if P2 sv then w sv else 0) +
          (∑ sv, if P3 sv then w sv else 0) := by
        rw [← htotEq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun sv _ => ?_
        have hwnn : 0 ≤ w sv := Nat.cast_nonneg _
        by_cases h1 : P1 sv
        · simp only [h1, ↓reduceIte]
          have h2nn : 0 ≤ (if P2 sv then w sv else 0) := by split_ifs <;> linarith
          have h3nn : 0 ≤ (if P3 sv then w sv else 0) := by split_ifs <;> linarith
          linarith
        · by_cases h2 : P2 sv
          · simp only [h1, h2, ↓reduceIte]
            have h3nn : 0 ≤ (if P3 sv then w sv else 0) := by split_ifs <;> linarith
            linarith
          · have h3 : P3 sv := hall sv h1 h2
            simp only [h1, h2, h3, ↓reduceIte]; linarith
      linarith
    obtain ⟨⟨s, v⟩, hnotB1, hnotB2, hnotB3⟩ := hexGood
    have hvGood : ∀ i : Fin m, ∃ j : Fin b, v i j = false := by
      intro i
      by_contra hno
      push Not at hno
      exact hnotB1 ⟨i, fun j => by cases h : v i j <;> simp_all⟩
    have hsGood : ∀ g : Fin p,
        b' ≤ (Finset.univ.filter fun c : Fin W => s (finProdFinEquiv (g, c)) = true).card := by
      intro g
      by_contra hlt
      exact hnotB2 ⟨g, by dsimp only; omega⟩
    have hswGood : ∀ sub ∈ LayeredCircuit.depth1List C,
        ∃ T : DecisionTree (Fin m) Bool, T.depth ≤ r ∧
          ∀ y, T.eval y = LayeredCircuit.eval sub (proj s v y) := by
      intro sub hsub
      have hlt : DecisionTree.complexity (fun y => LayeredCircuit.eval sub (proj s v y)) < r := by
        by_contra hge
        push Not at hge
        exact hnotB3 ⟨sub, hsub, hge⟩
      obtain ⟨T, hTcomp, hTdepth⟩ :=
        DecisionTree.exists_computes_depth_eq_complexity
          (fun y => LayeredCircuit.eval sub (proj s v y))
      exact ⟨T, hTdepth.le.trans hlt.le, hTcomp⟩
    -- Reduce the Sipser tree via `exists_sipser_reduction`
    obtain ⟨coordMap, hsipser⟩ := exists_sipser_reduction topOr s v hvGood hsGood
    let liftY : (Fin p × Fin b' → Bool) → (Fin m → Bool) := fun z i =>
      match coordMap i with
      | none => isBotOr
      | some q => z q
    -- Collapse `C` to a depth-`d` circuit `C'` on `Fin p × Fin b'`
    let replace : LayeredCircuit (Fin m × Fin b) 1 → DecisionTree (Fin p × Fin b') Bool :=
      fun sub =>
        if hsub : sub ∈ LayeredCircuit.depth1List C then
          dtSubstOpt coordMap isBotOr (hswGood sub hsub).choose
        else .leaf false
    let C' : LayeredCircuit (Fin p × Fin b') d := LayeredCircuit.collapse replace C
    have hC'_gc : LayeredCircuit.gateCount C' ≤ G :=
      (LayeredCircuit.gateCount_collapse_le replace C).trans hGC
    have hC'_depth : LayeredCircuit.baseDepth C' ≤ r := by
      apply LayeredCircuit.baseDepth_collapse_le replace C
      intro sub hsub
      simp only [replace, hsub, ↓reduceDIte]
      exact (dtSubstOpt_depth_le coordMap isBotOr _).trans (hswGood sub hsub).choose_spec.1
    have hC'_eval : ∀ z : Fin p × Fin b' → Bool,
        LayeredCircuit.eval C' z = LayeredCircuit.eval C (proj s v (liftY z)) := by
      apply LayeredCircuit.eval_collapse replace (fun z => proj s v (liftY z)) C
      intro sub hsub z
      simp only [replace, hsub, ↓reduceDIte]
      change DecisionTree.eval (dtSubstOpt coordMap isBotOr (hswGood sub hsub).choose) z =
        LayeredCircuit.eval sub (proj s v (liftY z))
      rw [dtSubstOpt_eval]
      have harg : (fun i => (coordMap i).elim isBotOr z) = liftY z := by
        funext i; dsimp only [liftY]; cases coordMap i <;> rfl
      rw [harg]
      exact (hswGood sub hsub).choose_spec.2 (liftY z)
    -- Apply induction hypothesis to `C'` on `sipserEval topOr d W b'`
    have hpowLe : ((W ^ d : ℕ) : ℝ) ≤ ((W ^ (d + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right hW (Nat.le_succ d)
    obtain ⟨z₀, hz₀⟩ := sipser_depth_lower_bound topOr d W b' r G hr hW hG
      hb'_gt hb'_gt
      (lt_of_le_of_lt (by linarith) hb'_exp)
      (lt_of_le_of_lt (by linarith) hb'_exp)
      (lt_of_le_of_lt (by linarith) hW_exp)
      C' hC'_gc hC'_depth
    refine ⟨proj s v (liftY z₀), ?_⟩
    rw [← hC'_eval z₀, hsipser z₀]
    exact hz₀

/-- Clean diagonal corollary (`b = W`): no depth-`d` `LayeredCircuit` of gate count `≤ G` and base
decision-tree depth `≤ r` can compute `sipserEval topOr d W W` once `W` is large enough. -/
theorem sipser_depth_lower_bound_diag (topOr : Bool) {d W r G : ℕ}
    (hr : 1 ≤ r) (hW : 1 ≤ W) (hG : 4 * G ≤ 2 ^ r)
    (hb'_gt : r < W / (2 * (24 * r + 1)))
    (hb'_exp : 4 * ((W ^ d : ℕ) : ℝ) <
      Real.exp (((W / (2 * (24 * r + 1)) : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)))
    (hW_exp : 4 * ((W ^ d : ℕ) : ℝ) < Real.exp ((W : ℝ) / ((8 * (24 * r + 1) : ℕ) : ℝ)))
    (C : LayeredCircuit (Fin (W ^ d) × Fin W) d)
    (hGC : LayeredCircuit.gateCount C ≤ G) (hdepth : LayeredCircuit.baseDepth C ≤ r) :
    ∃ x : Fin (W ^ d) × Fin W → Bool,
      LayeredCircuit.eval C x ≠ sipserEval topOr d W W x := by
  have hb'_le : W / (2 * (24 * r + 1)) ≤ W := Nat.div_le_self _ _
  have hb_exp : 4 * ((W ^ d : ℕ) : ℝ) < Real.exp ((W : ℝ) / ((r + 1 : ℕ) : ℝ)) := by
    refine hb'_exp.trans_le (Real.exp_le_exp.mpr ?_)
    have hle : ((W / (2 * (24 * r + 1)) : ℕ) : ℝ) ≤ (W : ℝ) := by exact_mod_cast hb'_le
    exact div_le_div_of_nonneg_right hle (by positivity)
  exact sipser_depth_lower_bound topOr d W W r G hr hW hG
    (lt_of_lt_of_le hb'_gt hb'_le) hb'_gt hb_exp hb'_exp hW_exp C hGC hdepth

end CslibFrontier.Circuits.Boolean.Hastad
