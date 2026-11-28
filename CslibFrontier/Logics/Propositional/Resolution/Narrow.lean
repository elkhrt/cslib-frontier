/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import CslibFrontier.Logics.Propositional.Resolution.TreeLike

/-!
# Narrow resolution

*Narrow resolution* extends propositional resolution with a multi-premise rule that resolves an
input clause `ax ∈ φ` simultaneously on a nonempty duplicate-free list `ls` of its literals
against previously derived premises `prems l` containing `l.negate`, without charging the width of
the input clause `ax` toward the derivation's *narrow width*.

This module formalizes both tree-like narrow resolution derivations (`NarrowDerivation`) and
depth/width-bounded DAG narrow resolution derivability (`NarrowDerives`), together with their
basic complexity measures (`size`, `depth`, `narrowWidth`, `width`), embedding of plain tree-like
resolution (`Cslib.Logic.PL.CNF.Derivation`), soundness, and width-bounded simulation in plain
resolution (`Cslib.Logic.PL.CNF.RefutableInWidth`).

## Main definitions

* `CslibFrontier.Logics.Propositional.Resolution.Narrow.narrowResolvent`: the conclusion of a
  simultaneous multi-premise narrow resolution step against an input clause.
* `CslibFrontier.Logics.Propositional.Resolution.Narrow.NarrowDerivation`: tree-like narrow
  resolution derivations, with `size`, `depth`, `narrowWidth`, `width`, and `ofPlain`.
* `CslibFrontier.Logics.Propositional.Resolution.Narrow.NarrowDerives`: depth- and narrow-width-
  bounded DAG narrow resolution derivability parameterized by a predicate `isWide` selecting the
  input clauses eligible for the narrow rule.

## Main results

* `CslibFrontier.Logics.Propositional.Resolution.Narrow.NarrowDerivation.size_ofPlain` and
  `CslibFrontier.Logics.Propositional.Resolution.Narrow.NarrowDerivation.narrowWidth_ofPlain_le`:
  plain tree-like derivations embed into narrow derivations preserving size and without increasing
  width.
* `CslibFrontier.Logics.Propositional.Resolution.Narrow.NarrowDerivation.toNarrowDerives`: every
  tree-like narrow derivation yields a DAG narrow derivation of the same depth and narrow width.
* `CslibFrontier.Logics.Propositional.Resolution.Narrow.narrowDerives_to_plain_subclause` and
  `CslibFrontier.Logics.Propositional.Resolution.Narrow.narrowDerives_to_refutableInWidth`: on a
  CNF formula of clause width at most `b`, any `k`-narrow derivation simulates in plain resolution
  of width at most `k + b`.
* `CslibFrontier.Logics.Propositional.Resolution.Narrow.NarrowDerives.not_satisfiable`: soundness
  of narrow resolution refutations.
-/

public section

namespace CslibFrontier.Logics.Propositional.Resolution.Narrow

open Cslib.Logic.PL

variable {V : Type*} [DecidableEq V]

/-- The conclusion of a narrow resolution step: retain the unresolved literals of the input clause
`ax` together with all literals of each premise `prems l hl` other than `l.negate`. -/
def narrowResolvent (ax : Clause V) (ls : List (Literal V))
    (prems : ∀ l ∈ ls, Clause V) : Clause V :=
  ax.filter (fun x ↦ decide (x ∉ ls)) ++
    (ls.attach.flatMap fun ⟨l, hl⟩ ↦ (prems l hl).filter (· ≠ l.negate))

/-- Membership characterization for `narrowResolvent`. -/
theorem mem_narrowResolvent {ax : Clause V} {ls : List (Literal V)}
    {prems : ∀ l ∈ ls, Clause V} {x : Literal V} :
    x ∈ narrowResolvent ax ls prems ↔
      (x ∈ ax ∧ x ∉ ls) ∨ (∃ l, ∃ hl : l ∈ ls, x ∈ prems l hl ∧ x ≠ l.negate) := by
  simp only [narrowResolvent, List.mem_append, List.mem_filter, decide_eq_true_eq,
    List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]

/-- Tree-like narrow resolution derivation of a clause `c` from a CNF formula `φ`. -/
inductive NarrowDerivation (φ : CNF V) : Clause V → Type _
  /-- Input rule: any clause in `φ`. -/
  | mem {c : Clause V} (hc : c ∈ φ) : NarrowDerivation φ c
  /-- Binary resolution rule on variable `v`. -/
  | res {c₁ c₂ : Clause V} (v : V)
      (d₁ : NarrowDerivation φ c₁) (d₂ : NarrowDerivation φ c₂)
      (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
      NarrowDerivation φ (c₁.resolvent c₂ v)
  /-- Narrow resolution rule resolving an input clause `ax ∈ φ` on a nonempty list of distinct
  literals `ls ⊆ ax` against premises `prems l hl` containing `l.negate`. -/
  | narrow {ax : Clause V} (hax : ax ∈ φ) (ls : List (Literal V))
      (hne : ls ≠ []) (hnodup : ls.Nodup) (hsub : ∀ l ∈ ls, l ∈ ax)
      (prems : ∀ l ∈ ls, Clause V)
      (dprems : ∀ l (hl : l ∈ ls), NarrowDerivation φ (prems l hl))
      (hneg : ∀ l (hl : l ∈ ls), l.negate ∈ prems l hl) :
      NarrowDerivation φ (narrowResolvent ax ls prems)

namespace NarrowDerivation

/-- Number of nodes in a tree-like narrow resolution derivation. In a `narrow` step, the input
clause leaf contributes `1` node in addition to the derived conclusion node and premise subtrees. -/
def size {φ : CNF V} : {c : Clause V} → NarrowDerivation φ c → ℕ
  | _, mem _ => 1
  | _, res _ d₁ d₂ _ _ => 1 + d₁.size + d₂.size
  | _, narrow _ ls _ _ _ _ dprems _ =>
      2 + (ls.attach.map fun ⟨l, hl⟩ ↦ (dprems l hl).size).sum

/-- Size of a binary resolution step. -/
theorem size_res {φ : CNF V} {c₁ c₂ : Clause V} (v : V)
    (d₁ : NarrowDerivation φ c₁) (d₂ : NarrowDerivation φ c₂)
    (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
    (NarrowDerivation.res v d₁ d₂ hv₁ hv₂).size = 1 + d₁.size + d₂.size := by
  rw [size]

/-- Size of a narrow resolution step. -/
theorem size_narrow {φ : CNF V} {ax : Clause V} (hax : ax ∈ φ) (ls : List (Literal V))
    (hne : ls ≠ []) (hnodup : ls.Nodup) (hsub : ∀ l ∈ ls, l ∈ ax)
    (prems : ∀ l ∈ ls, Clause V) (dprems : ∀ l (hl : l ∈ ls), NarrowDerivation φ (prems l hl))
    (hneg : ∀ l (hl : l ∈ ls), l.negate ∈ prems l hl) :
    (NarrowDerivation.narrow hax ls hne hnodup hsub prems dprems hneg).size =
      2 + (ls.attach.map fun ⟨l, hl⟩ ↦ (dprems l hl).size).sum := by
  rw [size]

/-- Every tree-like narrow derivation has positive size. -/
theorem size_pos {φ : CNF V} : {c : Clause V} → (d : NarrowDerivation φ c) → 0 < d.size
  | _, mem _ => Nat.one_pos
  | _, res .. => by simp [size]
  | _, narrow .. => by simp [size]

/-- Length of the longest directed path from root to leaf in a tree-like narrow derivation. -/
def depth {φ : CNF V} : {c : Clause V} → NarrowDerivation φ c → ℕ
  | _, mem _ => 0
  | _, res _ d₁ d₂ _ _ => 1 + max d₁.depth d₂.depth
  | _, narrow _ ls _ _ _ _ dprems _ =>
      1 + (ls.attach.map fun ⟨l, hl⟩ ↦ (dprems l hl).depth).foldr max 0

/-- Narrow width: maximum clause width over all derived (non-input) nodes in a derivation. -/
def narrowWidth {φ : CNF V} : {c : Clause V} → NarrowDerivation φ c → ℕ
  | _, mem _ => 0
  | _, res (c₁ := c₁) (c₂ := c₂) v d₁ d₂ _ _ =>
      max (c₁.resolvent c₂ v).width (max d₁.narrowWidth d₂.narrowWidth)
  | _, narrow (ax := ax) _ ls _ _ _ prems dprems _ =>
      max (narrowResolvent ax ls prems).width
        ((ls.attach.map fun ⟨l, hl⟩ ↦ (dprems l hl).narrowWidth).foldr max 0)

/-- Narrow width of a binary resolution step. -/
theorem narrowWidth_res {φ : CNF V} {c₁ c₂ : Clause V} (v : V)
    (d₁ : NarrowDerivation φ c₁) (d₂ : NarrowDerivation φ c₂)
    (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
    (NarrowDerivation.res v d₁ d₂ hv₁ hv₂).narrowWidth =
      max (c₁.resolvent c₂ v).width (max d₁.narrowWidth d₂.narrowWidth) := by
  rw [narrowWidth]

/-- Narrow width of a narrow resolution step. -/
theorem narrowWidth_narrow {φ : CNF V} {ax : Clause V} (hax : ax ∈ φ) (ls : List (Literal V))
    (hne : ls ≠ []) (hnodup : ls.Nodup) (hsub : ∀ l ∈ ls, l ∈ ax)
    (prems : ∀ l ∈ ls, Clause V) (dprems : ∀ l (hl : l ∈ ls), NarrowDerivation φ (prems l hl))
    (hneg : ∀ l (hl : l ∈ ls), l.negate ∈ prems l hl) :
    (NarrowDerivation.narrow hax ls hne hnodup hsub prems dprems hneg).narrowWidth =
      max (narrowResolvent ax ls prems).width
        ((ls.attach.map fun ⟨l, hl⟩ ↦ (dprems l hl).narrowWidth).foldr max 0) := by
  rw [narrowWidth]

/-- Total width: maximum clause width over all clauses (including input leaves) in a derivation. -/
def width {φ : CNF V} : {c : Clause V} → NarrowDerivation φ c → ℕ
  | c, mem _ => c.width
  | _, res (c₁ := c₁) (c₂ := c₂) v d₁ d₂ _ _ =>
      max (c₁.resolvent c₂ v).width (max d₁.width d₂.width)
  | _, narrow (ax := ax) _ ls _ _ _ prems dprems _ =>
      max (max (narrowResolvent ax ls prems).width ax.width)
        ((ls.attach.map fun ⟨l, hl⟩ ↦ (dprems l hl).width).foldr max 0)

/-- Every plain tree-like resolution derivation (`Cslib.Logic.PL.CNF.Derivation`) embeds into a
tree-like narrow resolution derivation with identical size and narrow width at most its width. -/
def ofPlain {φ : CNF V} : {c : Clause V} → φ.Derivation c → NarrowDerivation φ c
  | _, .mem hc => .mem hc
  | _, .resolvent v d₁ d₂ hv₁ hv₂ => .res v (ofPlain d₁) (ofPlain d₂) hv₁ hv₂

/-- The embedding `ofPlain` preserves tree size exactly. -/
theorem size_ofPlain {φ : CNF V} :
    {c : Clause V} → (d : φ.Derivation c) → (ofPlain d).size = d.size
  | _, .mem _ => rfl
  | _, .resolvent _ d₁ d₂ _ _ => by
      simp only [ofPlain, size, CNF.Derivation.size_resolvent, size_ofPlain d₁, size_ofPlain d₂]
      omega

/-- Width of a plain tree-like resolution derivation (`Cslib.Logic.PL.CNF.Derivation`). -/
def plainWidth {φ : CNF V} : {c : Clause V} → φ.Derivation c → ℕ
  | c, .mem _ => c.width
  | _, .resolvent (c₁ := c₁) (c₂ := c₂) v d₁ d₂ _ _ =>
      max (c₁.resolvent c₂ v).width (max (plainWidth d₁) (plainWidth d₂))

/-- The narrow width of `ofPlain d` is at most the width of `d`. -/
theorem narrowWidth_ofPlain_le {φ : CNF V} :
    {c : Clause V} → (d : φ.Derivation c) → (ofPlain d).narrowWidth ≤ plainWidth d
  | _, .mem _ => Nat.zero_le _
  | _, .resolvent _ d₁ d₂ _ _ => by
      simp only [ofPlain, narrowWidth, plainWidth]
      exact max_le_max le_rfl (max_le_max (narrowWidth_ofPlain_le d₁) (narrowWidth_ofPlain_le d₂))

end NarrowDerivation

/-- Existence of a `k`-narrow resolution derivation of `c` from `φ` of depth at most `d`,
where applications of the narrow rule are restricted to input clauses satisfying `isWide`. -/
inductive NarrowDerives (φ : CNF V) (isWide : Clause V → Prop) (k : ℕ) :
    ℕ → Clause V → Prop
  /-- Input rule (depth `0`, exempt from the narrow width bound). -/
  | mem {d : ℕ} {c : Clause V} (hc : c ∈ φ) : NarrowDerives φ isWide k d c
  /-- Binary resolution rule with conclusion of width at most `k`. -/
  | res {d : ℕ} {c₁ c₂ : Clause V} (v : V)
      (h₁ : NarrowDerives φ isWide k d c₁) (h₂ : NarrowDerives φ isWide k d c₂)
      (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂)
      (hw : (c₁.resolvent c₂ v).width ≤ k) :
      NarrowDerives φ isWide k (d + 1) (c₁.resolvent c₂ v)
  /-- Narrow resolution rule on a wide input clause `ax ∈ φ` with conclusion of width at most
  `k`. -/
  | narrow {d : ℕ} {ax : Clause V} (hax : ax ∈ φ) (hwide : isWide ax)
      (ls : List (Literal V)) (hne : ls ≠ []) (hnodup : ls.Nodup) (hsub : ∀ l ∈ ls, l ∈ ax)
      (prems : ∀ l ∈ ls, Clause V)
      (hprems : ∀ l (hl : l ∈ ls), NarrowDerives φ isWide k d (prems l hl))
      (hneg : ∀ l (hl : l ∈ ls), l.negate ∈ prems l hl)
      (hw : (narrowResolvent ax ls prems).width ≤ k) :
      NarrowDerives φ isWide k (d + 1) (narrowResolvent ax ls prems)

/-- Monotonicity of `NarrowDerives` in depth. -/
theorem NarrowDerives.mono_depth {φ : CNF V} {isWide : Clause V → Prop} {k d₁ d₂ : ℕ}
    {c : Clause V} (h : NarrowDerives φ isWide k d₁ c) (hd : d₁ ≤ d₂) :
    NarrowDerives φ isWide k d₂ c := by
  induction h generalizing d₂ with
  | mem hc => exact .mem hc
  | res v _ _ hv₁ hv₂ hw ih₁ ih₂ =>
    obtain ⟨d₂', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d₂ by omega)
    exact .res v (ih₁ (by omega)) (ih₂ (by omega)) hv₁ hv₂ hw
  | narrow hax hwide ls hne hnodup hsub prems _ hneg hw ih =>
    obtain ⟨d₂', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d₂ by omega)
    exact .narrow hax hwide ls hne hnodup hsub prems (fun l hl ↦ ih l hl (by omega)) hneg hw

/-- Monotonicity of `NarrowDerives` in narrow width. -/
theorem NarrowDerives.mono_width {φ : CNF V} {isWide : Clause V → Prop} {k₁ k₂ d : ℕ}
    {c : Clause V} (h : NarrowDerives φ isWide k₁ d c) (hk : k₁ ≤ k₂) :
    NarrowDerives φ isWide k₂ d c := by
  induction h with
  | mem hc => exact .mem hc
  | res v _ _ hv₁ hv₂ hw ih₁ ih₂ => exact .res v ih₁ ih₂ hv₁ hv₂ (hw.trans hk)
  | narrow hax hwide ls hne hnodup hsub prems _ hneg hw ih =>
    exact .narrow hax hwide ls hne hnodup hsub prems ih hneg (hw.trans hk)

/-- Monotonicity of `NarrowDerives` in the wide-clause predicate. -/
theorem NarrowDerives.mono_wide {φ : CNF V} {P Q : Clause V → Prop} {k d : ℕ} {c : Clause V}
    (h : NarrowDerives φ P k d c) (hPQ : ∀ ax, P ax → Q ax) :
    NarrowDerives φ Q k d c := by
  induction h with
  | mem hc => exact .mem hc
  | res v _ _ hv₁ hv₂ hw ih₁ ih₂ => exact .res v ih₁ ih₂ hv₁ hv₂ hw
  | narrow hax hwide ls hne hnodup hsub prems _ hneg hw ih =>
    exact .narrow hax (hPQ _ hwide) ls hne hnodup hsub prems ih hneg hw

private theorem le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rcases List.mem_cons.1 hx with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

/-- Every tree-like narrow resolution derivation yields a DAG narrow derivation of the same
narrow width and depth. -/
theorem NarrowDerivation.toNarrowDerives {φ : CNF V} :
    {c : Clause V} → (d : NarrowDerivation φ c) →
      NarrowDerives φ (fun _ ↦ True) d.narrowWidth d.depth c
  | _, .mem hc => .mem hc
  | _, .res v d₁ d₂ hv₁ hv₂ => by
    simp only [NarrowDerivation.narrowWidth, NarrowDerivation.depth, Nat.add_comm 1]
    exact .res v
      ((d₁.toNarrowDerives.mono_width ((le_max_left _ _).trans (le_max_right _ _))).mono_depth
        (le_max_left _ _))
      ((d₂.toNarrowDerives.mono_width ((le_max_right _ _).trans (le_max_right _ _))).mono_depth
        (le_max_right _ _))
      hv₁ hv₂ (le_max_left _ _)
  | _, .narrow hax ls hne hnodup hsub prems dprems hneg => by
    simp only [NarrowDerivation.narrowWidth, NarrowDerivation.depth, Nat.add_comm 1]
    refine .narrow hax trivial ls hne hnodup hsub prems (fun l hl ↦ ?_) hneg (le_max_left _ _)
    have hw_le : (dprems l hl).narrowWidth ≤
        (ls.attach.map fun ⟨l', hl'⟩ ↦ (dprems l' hl').narrowWidth).foldr max 0 :=
      le_foldr_max (List.mem_map.2 ⟨⟨l, hl⟩, List.mem_attach _ _, rfl⟩)
    have hd_le : (dprems l hl).depth ≤
        (ls.attach.map fun ⟨l', hl'⟩ ↦ (dprems l' hl').depth).foldr max 0 :=
      le_foldr_max (List.mem_map.2 ⟨⟨l, hl⟩, List.mem_attach _ _, rfl⟩)
    exact ((dprems l hl).toNarrowDerives.mono_width (hw_le.trans (le_max_right _ _))).mono_depth
      hd_le

/-- Helper: resolve a clause `cur` against a list of premises `ls`, maintaining a subclause of
`target ∪ ls` of width at most `k + b`. -/
private theorem fold_narrow_to_plain {φ : CNF V} {k b : ℕ} {target : Clause V}
    (htarget : target.width ≤ k) :
    ∀ (ls : List (Literal V)) (prems : ∀ l ∈ ls, Clause V),
      ls.toFinset.card ≤ b →
      (∀ l (hl : l ∈ ls), ∃ ps, φ.IsProof ps ∧
        ∃ p ∈ ps, (∀ x ∈ p, x ∈ prems l hl) ∧ ∀ c ∈ ps, c.width ≤ k + b) →
      (∀ l (hl : l ∈ ls), ∀ x ∈ prems l hl, x ≠ l.negate → x ∈ target) →
      ∀ (cur : Clause V) (ps₀ : List (Clause V)),
        φ.IsProof ps₀ → cur ∈ ps₀ →
        (∀ c ∈ ps₀, c.width ≤ k + b) →
        (∀ x ∈ cur, x ∈ target ∨ x ∈ ls) →
        ∃ ps, φ.IsProof ps ∧ ∃ c' ∈ ps, (∀ x ∈ c', x ∈ target) ∧ ∀ c ∈ ps, c.width ≤ k + b
  | [], _, _, _, _, cur, ps₀, hps₀, hcur, hw₀, hsub =>
    ⟨ps₀, hps₀, cur, hcur, fun x hx ↦ (hsub x hx).resolve_right (List.not_mem_nil), hw₀⟩
  | l :: rest, prems, hcard, hprems, hres, cur, ps₀, hps₀, hcur, hw₀, hsub => by
    have hrest_card : rest.toFinset.card ≤ b :=
      (Finset.card_le_card fun x hx ↦ by
        simp only [List.mem_toFinset, List.mem_cons] at hx ⊢; exact Or.inr hx).trans hcard
    by_cases hlcur : l ∈ cur
    · obtain ⟨ps₁, hps₁, p, hp_mem, hp_sub, hwp₁⟩ := hprems l List.mem_cons_self
      by_cases hnegp : l.negate ∈ p
      · rcases l with ⟨v, pol⟩
        let newC : Clause V :=
          match pol with
          | true => cur.resolvent p v
          | false => p.resolvent cur v
        have hnew_sub : ∀ x ∈ newC, x ∈ target ∨ x ∈ rest := by
          intro x hx
          cases pol with
          | true =>
            simp only [newC, Clause.mem_resolvent] at hx
            rcases hx with ⟨hxcur, hne⟩ | ⟨hxp, hne⟩
            · rcases hsub x hxcur with ht | hr
              · exact Or.inl ht
              · rcases List.mem_cons.1 hr with rfl | hrest
                · exact absurd rfl hne
                · exact Or.inr hrest
            · exact Or.inl (hres (v, true) List.mem_cons_self x (hp_sub x hxp)
                (by simpa [Std.Sat.Literal.negate] using hne))
          | false =>
            simp only [newC, Clause.mem_resolvent] at hx
            rcases hx with ⟨hxp, hne⟩ | ⟨hxcur, hne⟩
            · exact Or.inl (hres (v, false) List.mem_cons_self x (hp_sub x hxp)
                (by simpa [Std.Sat.Literal.negate] using hne))
            · rcases hsub x hxcur with ht | hr
              · exact Or.inl ht
              · rcases List.mem_cons.1 hr with rfl | hrest
                · exact absurd rfl hne
                · exact Or.inr hrest
        have hnew_w : newC.width ≤ k + b := by
          have hsubF : newC.toFinset ⊆ target.toFinset ∪ rest.toFinset := by
            intro x hx
            rw [List.mem_toFinset] at hx
            simp only [Finset.mem_union, List.mem_toFinset]
            exact hnew_sub x hx
          calc newC.width
              ≤ (target.toFinset ∪ rest.toFinset).card := Finset.card_le_card hsubF
            _ ≤ target.toFinset.card + rest.toFinset.card := Finset.card_union_le _ _
            _ ≤ k + b := Nat.add_le_add htarget hrest_card
        have hps_new : φ.IsProof (newC :: (ps₀ ++ ps₁)) := by
          cases pol with
          | true =>
            exact (hps₀.append hps₁).resolvent v (List.mem_append_left _ hcur)
              (List.mem_append_right _ hp_mem) hlcur
              (by simpa [Std.Sat.Literal.negate] using hnegp)
          | false =>
            exact (hps₀.append hps₁).resolvent v (List.mem_append_right _ hp_mem)
              (List.mem_append_left _ hcur)
              (by simpa [Std.Sat.Literal.negate] using hnegp) hlcur
        have hw_new : ∀ c ∈ newC :: (ps₀ ++ ps₁), c.width ≤ k + b := by
          intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · exact hnew_w
          · rcases List.mem_append.1 hc with hc | hc
            · exact hw₀ c hc
            · exact hwp₁ c hc
        exact fold_narrow_to_plain htarget rest
          (fun l' hl' ↦ prems l' (List.mem_cons_of_mem _ hl'))
          hrest_card
          (fun l' hl' ↦ hprems l' (List.mem_cons_of_mem _ hl'))
          (fun l' hl' ↦ hres l' (List.mem_cons_of_mem _ hl'))
          newC (newC :: (ps₀ ++ ps₁)) hps_new List.mem_cons_self hw_new hnew_sub
      · exact ⟨ps₁, hps₁, p, hp_mem,
          fun x hxp ↦ hres l List.mem_cons_self x (hp_sub x hxp) (fun heq ↦ hnegp (heq ▸ hxp)),
          hwp₁⟩
    · have hsub' : ∀ x ∈ cur, x ∈ target ∨ x ∈ rest := fun x hx ↦ by
        rcases hsub x hx with ht | hr
        · exact Or.inl ht
        · rcases List.mem_cons.1 hr with rfl | hrest
          · exact absurd hx hlcur
          · exact Or.inr hrest
      exact fold_narrow_to_plain htarget rest
        (fun l' hl' ↦ prems l' (List.mem_cons_of_mem _ hl'))
        hrest_card
        (fun l' hl' ↦ hprems l' (List.mem_cons_of_mem _ hl'))
        (fun l' hl' ↦ hres l' (List.mem_cons_of_mem _ hl'))
        cur ps₀ hps₀ hcur hw₀ hsub'

/-- **Simulating narrow resolution by plain resolution.** If every clause of `φ` has width at most
`b`, then every `k`-narrow resolution derivation of `c` yields a plain resolution proof of a
subclause of `c` of width at most `k + b`. -/
theorem narrowDerives_to_plain_subclause {φ : CNF V} {isWide : Clause V → Prop} {k b d : ℕ}
    (hb : ∀ ax ∈ φ, ax.width ≤ b) {c : Clause V} (h : NarrowDerives φ isWide k d c) :
    ∃ ps, φ.IsProof ps ∧ ∃ c' ∈ ps, (∀ x ∈ c', x ∈ c) ∧ ∀ cl ∈ ps, cl.width ≤ k + b := by
  induction h with
  | mem hc =>
    exact ⟨[_], CNF.IsProof.nil.mem hc, _, List.mem_singleton_self _, fun _ hx ↦ hx,
      fun cl hcl ↦ (List.mem_singleton.1 hcl ▸ hb _ hc).trans (Nat.le_add_left b k)⟩
  | @res _ c₁ c₂ v _ _ _ _ hw ih₁ ih₂ =>
    obtain ⟨ps₁, hps₁, c₁', hc₁', hsub₁, hw₁⟩ := ih₁
    obtain ⟨ps₂, hps₂, c₂', hc₂', hsub₂, hw₂⟩ := ih₂
    by_cases hv₁' : (v, true) ∈ c₁'
    · by_cases hv₂' : (v, false) ∈ c₂'
      · refine ⟨c₁'.resolvent c₂' v :: (ps₁ ++ ps₂),
          (hps₁.append hps₂).resolvent v (List.mem_append_left _ hc₁')
            (List.mem_append_right _ hc₂') hv₁' hv₂',
          c₁'.resolvent c₂' v, List.mem_cons_self,
          Clause.resolvent_subset_resolvent hsub₁ hsub₂, ?_⟩
        intro cl hcl
        rcases List.mem_cons.1 hcl with rfl | hcl
        · exact ((Clause.width_le_width
            (Clause.resolvent_subset_resolvent hsub₁ hsub₂)).trans hw).trans (Nat.le_add_right k b)
        · exact (List.mem_append.1 hcl).elim (hw₁ cl) (hw₂ cl)
      · exact ⟨ps₂, hps₂, c₂', hc₂', Clause.subset_resolvent_right hsub₂ hv₂', hw₂⟩
    · exact ⟨ps₁, hps₁, c₁', hc₁', Clause.subset_resolvent_left hsub₁ hv₁', hw₁⟩
  | @narrow _ ax hax _ ls _ _ hsub prems _ _ hw ih =>
    have hls_card : ls.toFinset.card ≤ b := by
      refine (Finset.card_le_card fun x hx ↦ ?_).trans (hb ax hax)
      exact List.mem_toFinset.2 (hsub x (List.mem_toFinset.1 hx))
    refine fold_narrow_to_plain hw ls prems hls_card ih ?_ ax [ax]
      (CNF.IsProof.nil.mem hax) List.mem_cons_self
      (fun cl hcl ↦ (List.mem_singleton.1 hcl ▸ hb ax hax).trans (Nat.le_add_left b k)) ?_
    · intro l hl x hx hne
      exact mem_narrowResolvent.2 (Or.inr ⟨l, hl, hx, hne⟩)
    · intro x hx
      by_cases hxl : x ∈ ls
      · exact Or.inr hxl
      · exact Or.inl (mem_narrowResolvent.2 (Or.inl ⟨hx, hxl⟩))

/-- If every clause of `φ` has width at most `b` and `φ` has a `k`-narrow resolution refutation,
then `φ` has a plain resolution refutation of width at most `k + b`. -/
theorem narrowDerives_to_refutableInWidth {φ : CNF V} {isWide : Clause V → Prop} {k b d : ℕ}
    (hb : ∀ ax ∈ φ, ax.width ≤ b) (h : NarrowDerives φ isWide k d []) :
    φ.RefutableInWidth (k + b) := by
  obtain ⟨ps, hps, c', hc', hsub, hw⟩ := narrowDerives_to_plain_subclause hb h
  have hc'_nil : c' = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx ↦
    List.not_mem_nil (hsub x hx)
  exact ⟨ps, hps, hc'_nil ▸ hc', hw⟩

/-- A tree-like narrow resolution refutation of a `b`-CNF yields a plain resolution refutation of
width at most `d.narrowWidth + b`. -/
theorem NarrowDerivation.refutableInWidth {φ : CNF V} {b : ℕ}
    (hb : ∀ ax ∈ φ, ax.width ≤ b) (d : NarrowDerivation φ []) :
    φ.RefutableInWidth (d.narrowWidth + b) :=
  narrowDerives_to_refutableInWidth hb d.toNarrowDerives

/-- **Soundness of narrow resolution.** Every narrow-derivable clause is satisfied by every
assignment satisfying `φ`. -/
theorem NarrowDerives.eval_eq_true {φ : CNF V} {isWide : Clause V → Prop} {k d : ℕ} {c : Clause V}
    (h : NarrowDerives φ isWide k d c) {σ : V → Bool} (hσ : φ.eval σ = true) :
    c.eval σ = true := by
  induction h with
  | mem hc => exact (CNF.eval_eq_true_iff σ φ).1 hσ _ hc
  | res v _ _ _ _ _ ih₁ ih₂ => exact Clause.eval_resolvent v ih₁ ih₂
  | @narrow _ ax hax _ ls _ _ _ prems _ _ _ ih =>
    have hax_t := (CNF.eval_eq_true_iff σ φ).1 hσ ax hax
    obtain ⟨l, hl_ax, hl_t⟩ := (Clause.eval_eq_true_iff σ ax).1 hax_t
    rw [Clause.eval_eq_true_iff]
    by_cases hmem : l ∈ ls
    · obtain ⟨x, hx_p, hx_t⟩ := (Clause.eval_eq_true_iff σ (prems l hmem)).1 (ih l hmem)
      have hne : x ≠ l.negate := by
        intro heq
        subst heq
        rcases l with ⟨v, b⟩
        cases b <;> simp [Std.Sat.Literal.negate, hl_t] at hx_t
      exact ⟨x, mem_narrowResolvent.2 (Or.inr ⟨l, hmem, hx_p, hne⟩), hx_t⟩
    · exact ⟨l, mem_narrowResolvent.2 (Or.inl ⟨hl_ax, hmem⟩), hl_t⟩

/-- Any CNF formula admitting a narrow resolution refutation is unsatisfiable. -/
theorem NarrowDerives.not_satisfiable {φ : CNF V} {isWide : Clause V → Prop} {k d : ℕ}
    (h : NarrowDerives φ isWide k d []) : ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  have := h.eval_eq_true hσ
  simp at this

end CslibFrontier.Logics.Propositional.Resolution.Narrow
