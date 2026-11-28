module

public import CslibFrontier.Logics.Propositional.ResXor.Gadgets

import Mathlib.Tactic.Linarith

/-!
# Good Assignments and Winning Strategies for Resolution Width and Depth

Game-theoretic characterization of resolution width and depth:

- Depth- and width-tracked resolution derivations (`ResDerivesWD`, `ResRefutation`,
  `RefutableInWidthDepth`) interoperable with sequential resolution proofs.
- `w`-good sets of partial assignments (`IsGoodSet`) and `(w, h)`-winning strategies
  (`IsWinningStrategy`) for the resolution width-depth game, with bidirectional equivalence to
  width-depth refutability.
- Extraction of `min(w, h)`-good sets from `(w, h)`-winning strategies and the single-variable
  restriction lemma for resolution width (`exists_restrict_not_refutableInWidth`).
-/

public section

namespace CslibFrontier.Logics.Propositional.ResXor

open Cslib.Logic.PL

/-! ### Resolution derivations with width and depth bounds -/

section ResolutionDepth

variable {V : Type*} [DecidableEq V]

/-- A clause `c` is derivable from `φ` by resolution in width at most `w` and depth at most `d`. -/
inductive ResDerivesWD (φ : CNF V) (w : ℕ) : ℕ → Clause V → Prop
  /-- An initial clause of `φ` of width at most `w` has derivation depth `0 ≤ d`. -/
  | mem {d : ℕ} {c : Clause V} (hc : c ∈ φ) (hw : c.width ≤ w) : ResDerivesWD φ w d c
  /-- Resolving two clauses of depth at most `d` gives a clause of depth at most `d + 1`. -/
  | resolvent {d : ℕ} {c₁ c₂ : Clause V} (v : V)
      (h₁ : ResDerivesWD φ w d c₁) (h₂ : ResDerivesWD φ w d c₂)
      (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂)
      (hw : (c₁.resolvent c₂ v).width ≤ w) :
      ResDerivesWD φ w (d + 1) (c₁.resolvent c₂ v)

/-- `ResDerivesWD` is monotone in the depth bound `d`. -/
theorem ResDerivesWD.mono_depth {φ : CNF V} {w d d' : ℕ} {c : Clause V}
    (h : ResDerivesWD φ w d c) (hdd' : d ≤ d') : ResDerivesWD φ w d' c := by
  induction h generalizing d' with
  | mem hc hw => exact .mem hc hw
  | @resolvent d₀ c₁ c₂ v h₁ h₂ hv₁ hv₂ hw ih₁ ih₂ =>
    cases d' with
    | zero => omega
    | succ d' => exact .resolvent v (ih₁ (by omega)) (ih₂ (by omega)) hv₁ hv₂ hw

/-- `ResDerivesWD` is monotone in the width bound `w`. -/
theorem ResDerivesWD.mono_width {φ : CNF V} {w w' d : ℕ} {c : Clause V}
    (h : ResDerivesWD φ w d c) (hww' : w ≤ w') : ResDerivesWD φ w' d c := by
  induction h with
  | mem hc hw => exact .mem hc (hw.trans hww')
  | resolvent v _ _ hv₁ hv₂ hw ih₁ ih₂ => exact .resolvent v ih₁ ih₂ hv₁ hv₂ (hw.trans hww')

/-- `φ` has a resolution refutation of width at most `w` and depth at most `h`. -/
@[expose] def RefutableInWidthDepth (φ : CNF V) (w h : ℕ) : Prop :=
  ResDerivesWD φ w h []

/-- Every clause derived by `ResDerivesWD φ w d` has a sequential `IsProof` of width at most `w`. -/
theorem ResDerivesWD.exists_isProof {φ : CNF V} {w d : ℕ} {c : Clause V}
    (h : ResDerivesWD φ w d c) :
    ∃ ls, φ.IsProof ls ∧ c ∈ ls ∧ ∀ c' ∈ ls, c'.width ≤ w := by
  induction h with
  | mem hc hw =>
    exact ⟨[_], CNF.IsProof.nil.mem hc, List.mem_singleton_self _, by simpa using hw⟩
  | resolvent v _ _ hv₁ hv₂ hw ih₁ ih₂ =>
    obtain ⟨ls₁, hp₁, hc₁, hw₁⟩ := ih₁
    obtain ⟨ls₂, hp₂, hc₂, hw₂⟩ := ih₂
    refine ⟨_, (hp₁.append hp₂).resolvent v (List.mem_append_left _ hc₁)
      (List.mem_append_right _ hc₂) hv₁ hv₂, List.mem_cons_self, fun c' hc' => ?_⟩
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact hw
    · exact (List.mem_append.1 hc').elim (hw₁ c') (hw₂ c')

/-- Every sequential `IsProof` of width at most `w` derives each of its clauses within depth
bounded by its length. -/
theorem isProof_resDerivesWD {φ : CNF V} {ls : List (Clause V)} {w : ℕ}
    (hp : φ.IsProof ls) (hw : ∀ c ∈ ls, c.width ≤ w) :
    ∀ c ∈ ls, ResDerivesWD φ w ls.length c := by
  induction hp with
  | nil => simp
  | mem h hc ih =>
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact .mem hc (hw c' List.mem_cons_self)
    · exact (ih (fun d hd => hw d (List.mem_cons_of_mem _ hd)) c' hc').mono_depth
        (Nat.le_succ _)
  | @resolvent ls₀ c₁ c₂ v h h₁ h₂ hv₁ hv₂ ih =>
    intro c' hc'
    have ih' := ih fun d hd => hw d (List.mem_cons_of_mem _ hd)
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact .resolvent v (ih' c₁ h₁) (ih' c₂ h₂) hv₁ hv₂ (hw _ List.mem_cons_self)
    · exact (ih' c' hc').mono_depth (Nat.le_succ _)

/-- `RefutableInWidth` is equivalent to `∃ h, RefutableInWidthDepth φ w h`. -/
theorem refutableInWidth_iff_exists_refutableInWidthDepth (φ : CNF V) (w : ℕ) :
    φ.RefutableInWidth w ↔ ∃ h : ℕ, RefutableInWidthDepth φ w h := by
  constructor
  · rintro ⟨ls, hp, hnil, hw⟩
    exact ⟨ls.length, isProof_resDerivesWD hp hw [] hnil⟩
  · rintro ⟨h, hd⟩
    exact hd.exists_isProof

/-- A single derivation step in a sequential resolution refutation. -/
inductive ResStep (φ : CNF V) {s : ℕ} (lines : Fin s → Clause V) (i : Fin s) : Type _
  /-- Initial clause of `φ`. -/
  | axiomClause (hc : lines i ∈ φ)
  /-- Resolution of two earlier lines on a variable `v`. -/
  | resolve (j k : Fin s) (hj : j < i) (hk : k < i) (v : V)
      (hv₁ : (v, true) ∈ lines j) (hv₂ : (v, false) ∈ lines k)
      (heq : lines i = (lines j).resolvent (lines k) v)

/-- A sequential resolution refutation of `φ` with explicit size, width, and depth. -/
structure ResRefutation (φ : CNF V) where
  /-- Number of clauses (size). -/
  size : ℕ
  /-- At least one clause. -/
  size_pos : 0 < size
  /-- Sequence of clauses `C₁, …, Cₛ`. -/
  lines : Fin size → Clause V
  /-- Justification of each line. -/
  steps : ∀ i : Fin size, ResStep φ lines i
  /-- Final line is the empty clause. -/
  last_empty : lines ⟨size - 1, Nat.sub_lt size_pos Nat.one_pos⟩ = []

namespace ResRefutation

/-- Depth of line `i` in a resolution refutation: longest path from an initial clause. -/
def stepDepth {φ : CNF V} (R : ResRefutation φ) (i : Fin R.size) : ℕ :=
  match R.steps i with
  | .axiomClause _ => 0
  | .resolve j k _ _ _ _ _ _ => max (R.stepDepth j) (R.stepDepth k) + 1
termination_by i.val

/-- Depth of a resolution refutation. -/
def depth {φ : CNF V} (R : ResRefutation φ) : ℕ :=
  R.stepDepth ⟨R.size - 1, Nat.sub_lt R.size_pos Nat.one_pos⟩

/-- Width of a resolution refutation. -/
def width {φ : CNF V} (R : ResRefutation φ) : ℕ :=
  Finset.univ.sup fun i => (R.lines i).width

/-- Upper bound on `R.width` from a uniform bound on all line widths. -/
theorem width_le_of_forall {φ : CNF V} (R : ResRefutation φ) {w : ℕ}
    (h : ∀ i : Fin R.size, (R.lines i).width ≤ w) : R.width ≤ w :=
  Finset.sup_le fun i _ => h i

/-- Every line of a resolution refutation has width at most `R.width`. -/
theorem line_width_le {φ : CNF V} (R : ResRefutation φ) (i : Fin R.size) :
    (R.lines i).width ≤ R.width :=
  Finset.le_sup (f := fun j => (R.lines j).width) (Finset.mem_univ i)

private theorem derives_line {φ : CNF V} (R : ResRefutation φ) (i : Fin R.size) :
    ResDerivesWD φ R.width (R.stepDepth i) (R.lines i) := by
  have hw : (R.lines i).width ≤ R.width :=
    Finset.le_sup (f := fun j => (R.lines j).width) (Finset.mem_univ i)
  rw [stepDepth]
  cases hst : R.steps i with
  | axiomClause hc => exact .mem hc hw
  | resolve j k hj hk v hv₁ hv₂ heq =>
    dsimp only
    have h1 := (R.derives_line j).mono_depth (le_max_left (R.stepDepth j) (R.stepDepth k))
    have h2 := (R.derives_line k).mono_depth (le_max_right (R.stepDepth j) (R.stepDepth k))
    rw [heq] at hw ⊢
    exact .resolvent v h1 h2 hv₁ hv₂ hw
termination_by i.val
decreasing_by
  all_goals first | exact hj | exact hk

/-- Every `ResRefutation φ` gives `ResDerivesWD φ R.width R.depth []`. -/
theorem refutableInWidthDepth {φ : CNF V} (R : ResRefutation φ) :
    RefutableInWidthDepth φ R.width R.depth := by
  have hlast := R.derives_line ⟨R.size - 1, Nat.sub_lt R.size_pos Nat.one_pos⟩
  rwa [R.last_empty] at hlast

/-- Every `ResRefutation φ` yields a `ResXorRefutation φ` of the same size, width, and depth. -/
def toResXor [Fintype V] {φ : CNF V} (R : ResRefutation φ) : ResXorRefutation φ where
  size := R.size
  size_pos := R.size_pos
  lines i := Clause.toLinClause (R.lines i)
  steps i :=
    match R.steps i with
    | .axiomClause hc => ResXorStep.axiomClause (R.lines i) hc rfl
    | .resolve j k hj hk v hv₁ hv₂ heq =>
      let C := Clause.toLinClause ((R.lines j).filter (· ≠ (v, true)))
      let D := Clause.toLinClause ((R.lines k).filter (· ≠ (v, false)))
      ResXorStep.resolve j k hj hk (Pi.single v 1) 1 C D
        (fun e => by
          simp only [C, Clause.mem_toLinClause_iff, List.mem_filter, ne_eq, decide_eq_true_eq]
          constructor
          · rintro ⟨l, hl, rfl⟩
            by_cases hlv : l = (v, true)
            · subst hlv; exact Or.inr rfl
            · exact Or.inl ⟨l, ⟨hl, hlv⟩, rfl⟩
          · rintro (⟨l, ⟨hl, _⟩, rfl⟩ | rfl)
            · exact ⟨l, hl, rfl⟩
            · exact ⟨(v, true), hv₁, rfl⟩)
        (fun e => by
          simp only [D, Clause.mem_toLinClause_iff, List.mem_filter, ne_eq, decide_eq_true_eq]
          constructor
          · rintro ⟨l, hl, rfl⟩
            by_cases hlv : l = (v, false)
            · subst hlv; exact Or.inr (Prod.ext rfl (by change (0 : ZMod 2) = 1 + 1; decide))
            · exact Or.inl ⟨l, ⟨hl, hlv⟩, rfl⟩
          · rintro (⟨l, ⟨hl, _⟩, rfl⟩ | rfl)
            · exact ⟨l, hl, rfl⟩
            · exact ⟨(v, false), hv₂, Prod.ext rfl (by change (0 : ZMod 2) = 1 + 1; decide)⟩)
        (fun e => by
          rw [heq]
          simp only [C, D, Clause.mem_toLinClause_iff, Clause.mem_resolvent,
            List.mem_filter, ne_eq, decide_eq_true_eq]
          constructor
          · rintro ⟨l, (⟨hl, hne⟩ | ⟨hl, hne⟩), rfl⟩
            · exact Or.inl ⟨l, ⟨hl, hne⟩, rfl⟩
            · exact Or.inr ⟨l, ⟨hl, hne⟩, rfl⟩
          · rintro (⟨l, ⟨hl, hne⟩, rfl⟩ | ⟨l, ⟨hl, hne⟩, rfl⟩)
            · exact ⟨l, Or.inl ⟨hl, hne⟩, rfl⟩
            · exact ⟨l, Or.inr ⟨hl, hne⟩, rfl⟩)
  last_empty := by simp [R.last_empty]

end ResRefutation

/-- Every `ResDerivesWD φ w h []` is realized by an explicit `ResRefutation φ` of width `≤ w`
and depth `≤ h`. -/
theorem ResDerivesWD.exists_resRefutation {φ : CNF V} {w h : ℕ} (hd : ResDerivesWD φ w h []) :
    ∃ R : ResRefutation φ, R.width ≤ w ∧ R.depth ≤ h := by
  have hbuild : ∀ {d : ℕ} {c : Clause V}, ResDerivesWD φ w d c →
      ∃ (s : ℕ) (hs : 0 < s) (lines : Fin s → Clause V)
        (steps : ∀ i : Fin s, ResStep φ lines i),
        lines ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = c ∧
        (∀ i : Fin s, (lines i).width ≤ w) ∧
        (∀ (dep : Fin s → ℕ),
          (∀ i, match steps i with
            | .axiomClause _ => dep i = 0
            | .resolve j k _ _ _ _ _ _ => dep i = max (dep j) (dep k) + 1) →
          dep ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ≤ d) := by
    intro d c hder
    induction hder with
    | @mem d₀ c₀ hc hw =>
      refine ⟨1, Nat.one_pos, fun _ => c₀, fun _ => ResStep.axiomClause hc, rfl,
        fun _ => hw, fun dep hdep => ?_⟩
      have h0 : dep ⟨0, Nat.one_pos⟩ = 0 := hdep ⟨0, Nat.one_pos⟩
      have hfin : (⟨1 - 1, Nat.sub_lt Nat.one_pos Nat.one_pos⟩ : Fin 1) = ⟨0, Nat.one_pos⟩ := rfl
      rw [hfin, h0]
      exact Nat.zero_le d₀
    | @resolvent d₀ c₁ c₂ v h₁ h₂ hv₁ hv₂ hw ih₁ ih₂ =>
      obtain ⟨s₁, hs₁, l₁, st₁, hlast₁, hw₁, hd₁⟩ := ih₁
      obtain ⟨s₂, hs₂, l₂, st₂, hlast₂, hw₂, hd₂⟩ := ih₂
      let s := s₁ + s₂ + 1
      let lines : Fin s → Clause V := fun i =>
        if h1 : i.val < s₁ then l₁ ⟨i.val, h1⟩
        else if h2 : i.val < s₁ + s₂ then l₂ ⟨i.val - s₁, by omega⟩
        else c₁.resolvent c₂ v
      let steps : ∀ i : Fin s, ResStep φ lines i := fun i =>
        if h1 : i.val < s₁ then
          match st₁ ⟨i.val, h1⟩ with
          | .axiomClause hc => ResStep.axiomClause (by simpa [lines, h1] using hc)
          | .resolve j k hj hk u hu₁ hu₂ heq =>
            ResStep.resolve ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ hj hk u
              (by simpa [lines, j.isLt] using hu₁)
              (by simpa [lines, k.isLt] using hu₂)
              (by simpa [lines, h1, j.isLt, k.isLt] using heq)
        else if h2 : i.val < s₁ + s₂ then
          match st₂ ⟨i.val - s₁, by omega⟩ with
          | .axiomClause hc => ResStep.axiomClause (by simpa [lines, h1, h2] using hc)
          | .resolve j k hj hk u hu₁ hu₂ heq =>
            have hj1 : ¬ (s₁ + j.val < s₁) := by omega
            have hj2 : s₁ + j.val < s₁ + s₂ := by omega
            have hk1 : ¬ (s₁ + k.val < s₁) := by omega
            have hk2 : s₁ + k.val < s₁ + s₂ := by omega
            have hjlt : j.val < i.val - s₁ := hj
            have hklt : k.val < i.val - s₁ := hk
            ResStep.resolve ⟨s₁ + j.val, by omega⟩ ⟨s₁ + k.val, by omega⟩
              (by change s₁ + j.val < i.val; omega)
              (by change s₁ + k.val < i.val; omega) u
              (by simpa [lines, hj1, hj2] using hu₁)
              (by simpa [lines, hk1, hk2] using hu₂)
              (by simpa [lines, h1, h2, hj1, hj2, hk1, hk2] using heq)
        else
          have hj1 : s₁ - 1 < s₁ := Nat.sub_lt hs₁ Nat.one_pos
          have hk1 : ¬ (s₁ + (s₂ - 1) < s₁) := by omega
          have hk2 : s₁ + (s₂ - 1) < s₁ + s₂ := by omega
          have hksub : s₁ + (s₂ - 1) - s₁ = s₂ - 1 := by omega
          ResStep.resolve ⟨s₁ - 1, by omega⟩ ⟨s₁ + (s₂ - 1), by omega⟩
            (by change s₁ - 1 < i.val; omega)
            (by change s₁ + (s₂ - 1) < i.val; omega) v
            (by simpa [lines, hj1, hlast₁] using hv₁)
            (by
              have hval : lines ⟨s₁ + (s₂ - 1), by omega⟩ = c₂ := by
                simp only [lines, hk1, ↓reduceDIte, hk2]
                simpa [hksub] using hlast₂
              rwa [hval])
            (by
              have hval1 : lines ⟨s₁ - 1, by omega⟩ = c₁ := by
                simp only [lines, hj1, ↓reduceDIte]
                exact hlast₁
              have hval2 : lines ⟨s₁ + (s₂ - 1), by omega⟩ = c₂ := by
                simp only [lines, hk1, ↓reduceDIte, hk2]
                simpa [hksub] using hlast₂
              simp only [lines, h1, ↓reduceDIte, h2, hval1, hval2])
      refine ⟨s, by omega, lines, steps, ?_, ?_, ?_⟩
      · have hne1 : ¬ (s - 1 < s₁) := by omega
        have hne2 : ¬ (s - 1 < s₁ + s₂) := by omega
        simp [lines, hne1, hne2]
      · intro i
        dsimp only [lines]
        split_ifs with h1 h2
        · exact hw₁ ⟨i.val, h1⟩
        · exact hw₂ ⟨i.val - s₁, by omega⟩
        · exact hw
      · intro dep hdep
        have hdep1 : dep ⟨s₁ - 1, by omega⟩ ≤ d₀ := by
          refine hd₁ (fun j => dep ⟨j.val, by omega⟩) fun j => ?_
          have hj := hdep ⟨j.val, by omega⟩
          simp only [steps, j.isLt, ↓reduceDIte] at hj
          cases hst : st₁ j <;> simpa [hst] using hj
        have hdep2 : dep ⟨s₁ + (s₂ - 1), by omega⟩ ≤ d₀ := by
          refine hd₂ (fun j => dep ⟨s₁ + j.val, by omega⟩) fun j => ?_
          have hj1 : ¬ (s₁ + j.val < s₁) := by omega
          have hj2 : s₁ + j.val < s₁ + s₂ := by omega
          have hj := hdep ⟨s₁ + j.val, by omega⟩
          have hsub : (⟨s₁ + j.val - s₁, by omega⟩ : Fin s₂) = j :=
            Fin.ext (Nat.add_sub_cancel_left s₁ j.val)
          simp only [steps, hj1, ↓reduceDIte, hj2] at hj
          have hmatch : ∀ (a : Fin s₂), a = j →
              (match st₂ a with
               | .axiomClause _ => dep ⟨s₁ + j.val, by omega⟩ = 0
               | .resolve j₁ k₁ _ _ _ _ _ _ =>
                 dep ⟨s₁ + j.val, by omega⟩ =
                   max (dep ⟨s₁ + j₁.val, by omega⟩) (dep ⟨s₁ + k₁.val, by omega⟩) + 1) →
              match st₂ j with
              | .axiomClause _ => dep ⟨s₁ + j.val, by omega⟩ = 0
              | .resolve j₁ k₁ _ _ _ _ _ _ =>
                dep ⟨s₁ + j.val, by omega⟩ =
                  max (dep ⟨s₁ + j₁.val, by omega⟩) (dep ⟨s₁ + k₁.val, by omega⟩) + 1 := by
            rintro a rfl h; exact h
          refine hmatch ⟨s₁ + j.val - s₁, by omega⟩ hsub ?_
          cases hst : st₂ ⟨s₁ + j.val - s₁, by omega⟩ <;> simpa [hst] using hj
        have hlast := hdep ⟨s - 1, by omega⟩
        have hne1 : ¬ (s - 1 < s₁) := by omega
        have hne2 : ¬ (s - 1 < s₁ + s₂) := by omega
        simp only [steps, hne1, ↓reduceDIte, hne2] at hlast
        omega
  obtain ⟨s, hs, lines, steps, hlast, hw, hdep⟩ := hbuild hd
  let R : ResRefutation φ := ⟨s, hs, lines, steps, hlast⟩
  refine ⟨R, Finset.sup_le fun i _ => hw i, hdep R.stepDepth fun i => ?_⟩
  cases hst : steps i with
  | axiomClause hc =>
    rw [ResRefutation.stepDepth]
    dsimp only [R]
    rw [hst]
  | resolve j k hj hk v hv₁ hv₂ heq =>
    rw [ResRefutation.stepDepth]
    dsimp only [R]
    rw [hst]

/-- `RefutableInWidthDepth φ w h` is equivalent to the existence of a `ResRefutation φ` of
width at most `w` and depth at most `h`. -/
theorem refutableInWidthDepth_iff_exists_resRefutation (φ : CNF V) (w h : ℕ) :
    RefutableInWidthDepth φ w h ↔ ∃ R : ResRefutation φ, R.width ≤ w ∧ R.depth ≤ h :=
  ⟨ResDerivesWD.exists_resRefutation, fun ⟨R, hw, hd⟩ =>
    (R.refutableInWidthDepth.mono_width hw).mono_depth hd⟩

end ResolutionDepth

/-! ### Sets of `w`-good assignments and `(w, h)`-winning strategies -/

section WinningStrategy

variable {m : ℕ}

/-- a set `H` of partial assignments on `Fin m` is a set of `w`-good
assignments for `φ` if `ε ∈ H`, every `ρ ∈ H` has domain size `≤ w` and falsifies no clause of
`φ`, and every `ρ ∈ H` of size `< w` extends to any unassigned variable `yᵢ`. -/
@[expose] def IsGoodSet (φ : CNF (Fin m)) (w : ℕ) (H : Set (Fin m → Option Bool)) : Prop :=
  emptyPartial ∈ H ∧
  (∀ ρ ∈ H, (partialDom ρ).card ≤ w) ∧
  (∀ ρ ∈ H, ∀ c ∈ φ, ¬ PartialFalsifies ρ c) ∧
  (∀ ρ ∈ H, (partialDom ρ).card < w → ∀ i : Fin m, ρ i = none →
    ∃ a : Bool, Function.update ρ i (some a) ∈ H)

/-- **the result**: a set `B` of pairs `(ρ, i)` is a `(w, h)`-winning strategy for Bob on `φ`. -/
@[expose] def IsWinningStrategy (φ : CNF (Fin m)) (w h : ℕ)
    (B : Set ((Fin m → Option Bool) × ℕ)) : Prop :=
  (emptyPartial, 0) ∈ B ∧
  (∀ ρ i, (ρ, i) ∈ B → (partialDom ρ).card ≤ w ∧ i ≤ h ∧
    ∀ c ∈ φ, ¬ PartialFalsifies ρ c) ∧
  (∀ ρ ρ' i, (ρ, i) ∈ B → PartialSub ρ' ρ → (ρ', i) ∈ B) ∧
  (∀ ρ i, (ρ, i) ∈ B → (partialDom ρ).card < w → i < h → ∀ x : Fin m, ρ x = none →
    ∃ a : Bool, (Function.update ρ x (some a), i + 1) ∈ B)

/-- Domain of `Function.update ρ x (some a)` equals `insert x (partialDom ρ)`. -/
theorem partialDom_update_some {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : V → Option Bool) (x : V) (a : Bool) :
    partialDom (Function.update ρ x (some a)) = insert x (partialDom ρ) := by
  ext v
  by_cases hv : v = x
  · subst hv; simp [mem_partialDom_iff]
  · simp [mem_partialDom_iff, hv]

/-- `PartialSub` holds for extending `ρ` at an unassigned variable `x`. -/
theorem partialSub_update_of_none {V : Type*} [DecidableEq V]
    {ρ : V → Option Bool} {x : V} (hx : ρ x = none) (a : Bool) :
    PartialSub ρ (Function.update ρ x (some a)) := by
  intro v b hv
  by_cases hvx : v = x
  · subst hvx; simp [hx] at hv
  · simpa [Function.update_of_ne hvx] using hv

/-- A clause falsified by a partial assignment `ρ` has width at most `#(partialDom ρ)`. -/
theorem clause_width_le_of_partialFalsifies {V : Type*} [Fintype V] [DecidableEq V]
    {ρ : V → Option Bool} {c : Clause V} (hf : PartialFalsifies ρ c) :
    c.width ≤ (partialDom ρ).card := by
  refine Finset.card_le_card_of_injOn Prod.fst (fun l hl => ?_) ?_
  · have h := hf l (List.mem_toFinset.1 hl)
    simp [mem_partialDom_iff, h]
  · rintro ⟨v, b₁⟩ hl₁ ⟨_, b₂⟩ hl₂ (rfl : v = _)
    have h₁ := hf (v, b₁) (List.mem_toFinset.1 hl₁)
    have h₂ := hf (v, b₂) (List.mem_toFinset.1 hl₂)
    have heq := Option.some.inj (h₁.symm.trans h₂)
    cases b₁ <;> cases b₂ <;> simp_all

/-- Helper: if `Function.update ρ x (some a)` falsifies `c`, every literal of `c` other than
`(x, !a)` is falsified by `ρ`. -/
private theorem partialFalsifies_update_literal {V : Type*} [DecidableEq V]
    {ρ : V → Option Bool} {x : V} {a : Bool} {c : Clause V}
    (hf : PartialFalsifies (Function.update ρ x (some a)) c) {l : Literal V}
    (hl : l ∈ c) (hne : l ≠ (x, !a)) : ρ l.1 = some (!l.2) := by
  rcases l with ⟨v, b⟩
  have h1 := hf (v, b) hl
  by_cases hv : v = x
  · subst hv
    simp only [Function.update_self, Option.some.injEq] at h1
    cases a <;> cases b <;> first | exact absurd h1 (by decide) | exact absurd rfl hne
  · simpa [Function.update_of_ne hv] using h1

/-- if `φ` has no resolution refutation of width at most `w` and depth at
most `h`, then there exists a `(w, h)`-winning strategy for `φ`. -/
theorem exists_winningStrategy_of_not_refutableInWidthDepth {φ : CNF (Fin m)} {w h : ℕ}
    (hno : ¬ RefutableInWidthDepth φ w h) :
    ∃ B, IsWinningStrategy φ w h B := by
  let B : Set ((Fin m → Option Bool) × ℕ) :=
    {p | (partialDom p.1).card ≤ w ∧ p.2 ≤ h ∧
      ∀ c : Clause (Fin m), ResDerivesWD φ w (h - p.2) c → ¬ PartialFalsifies p.1 c}
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp, Nat.zero_le h, fun c hc hf => ?_⟩
    have hnil : c = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
      have := hf l hl
      dsimp only at this
      rw [emptyPartial_apply] at this
      cases this
    subst hnil
    have h0 : h - 0 = h := Nat.sub_zero h
    exact hno (h0 ▸ hc)
  · intro ρ i ⟨hcard, hi, hnf⟩
    refine ⟨hcard, hi, fun c hc hf => ?_⟩
    have hcw : c.width ≤ w := (clause_width_le_of_partialFalsifies hf).trans hcard
    exact hnf c (.mem hc hcw) hf
  · intro ρ ρ' i ⟨hcard, hi, hnf⟩ hsub
    exact ⟨(Finset.card_le_card hsub.dom_subset).trans hcard, hi,
      fun c hc hf => hnf c hc (hf.mono hsub)⟩
  · intro ρ i ⟨hcard, hi, hnf⟩ hlt hih x hx
    by_contra hnone
    push Not at hnone
    have hdom_card (a : Bool) : (partialDom (Function.update ρ x (some a))).card ≤ w := by
      rw [partialDom_update_some,
        Finset.card_insert_of_notMem (by simp [mem_partialDom_iff, hx])]
      omega
    have hex_bad (a : Bool) : ∃ c, ResDerivesWD φ w (h - (i + 1)) c ∧
        PartialFalsifies (Function.update ρ x (some a)) c ∧ (x, !a) ∈ c := by
      have hnot := hnone a
      simp only [B, Set.mem_ofPred_eq, hdom_card a, show i + 1 ≤ h by omega, true_and,
        not_forall, not_not] at hnot
      obtain ⟨c, hc, hf⟩ := hnot
      refine ⟨c, hc, hf, ?_⟩
      by_contra hxn
      have hfρ : PartialFalsifies ρ c := fun l hl =>
        partialFalsifies_update_literal hf hl fun he => hxn (he ▸ hl)
      exact hnf c (hc.mono_depth (by omega)) hfρ
    obtain ⟨c₀, hc₀, hf₀, hx₀⟩ := hex_bad false
    obtain ⟨c₁, hc₁, hf₁, hx₁⟩ := hex_bad true
    have hfR : PartialFalsifies ρ (c₀.resolvent c₁ x) := fun l hl =>
      (Clause.mem_resolvent.1 hl).elim
        (fun ⟨hl, hne⟩ => partialFalsifies_update_literal hf₀ hl hne)
        (fun ⟨hl, hne⟩ => partialFalsifies_update_literal hf₁ hl hne)
    have hRw : (c₀.resolvent c₁ x).width ≤ w :=
      (clause_width_le_of_partialFalsifies hfR).trans hcard
    have hder : ResDerivesWD φ w (h - i) (c₀.resolvent c₁ x) := by
      have heq : h - (i + 1) + 1 = h - i := by omega
      rw [← heq]
      exact .resolvent x hc₀ hc₁ hx₀ hx₁ hRw
    exact hnf _ hder hfR

/-- **Converse of the result**: if `φ` admits a `(w + 1, h)`-winning strategy, then `φ` has no
resolution refutation of width at most `w` and depth at most `h`. -/
theorem not_refutableInWidthDepth_of_winningStrategy {φ : CNF (Fin m)} {w h : ℕ}
    {B : Set ((Fin m → Option Bool) × ℕ)} (hB : IsWinningStrategy φ (w + 1) h B) :
    ¬ RefutableInWidthDepth φ w h := by
  have hmain : ∀ {d : ℕ} {c : Clause (Fin m)}, ResDerivesWD φ w d c →
      ∀ ρ i, (ρ, i) ∈ B → i + d ≤ h → ¬ PartialFalsifies ρ c := by
    intro d c hder
    induction hder with
    | mem hc _ =>
      intro ρ i hmem _ hf
      exact (hB.2.1 ρ i hmem).2.2 _ hc hf
    | @resolvent d₀ c₁ c₂ v h₁ h₂ hv₁ hv₂ hw ih₁ ih₂ =>
      intro ρ i hmem hid hf
      set R := c₁.resolvent c₂ v
 -- Restrict `ρ` to the variables of `R`, which has size at most `w < w + 1`.
      let S : Finset (Fin m) := R.toFinset.image Prod.fst
      let ρ' : Fin m → Option Bool := fun u => if u ∈ S then ρ u else none
      have hsub : PartialSub ρ' ρ := by
        intro u b hu
        by_cases huS : u ∈ S
        · simpa [ρ', huS] using hu
        · simp [ρ', huS] at hu
      have hρ'B : (ρ', i) ∈ B := hB.2.2.1 ρ ρ' i hmem hsub
      have hdom_sub : partialDom ρ' ⊆ S := by
        intro u hu
        rw [mem_partialDom_iff] at hu
        by_contra hnot
        simp [ρ', hnot] at hu
      have hcard' : (partialDom ρ').card < w + 1 :=
        Nat.lt_succ_of_le ((Finset.card_le_card hdom_sub).trans (Finset.card_image_le.trans hw))
      have hfR' : PartialFalsifies ρ' R := fun l hl => by
        have hlS : l.1 ∈ S := Finset.mem_image_of_mem _ (List.mem_toFinset.2 hl)
        simpa [ρ', hlS] using hf l hl
 -- Determine value of `v`: either already fixed in `ρ'` or obtained by extending `(ρ', i)`.
      have hstep : ∃ (τ : Fin m → Option Bool) (a : Bool),
          PartialSub ρ' τ ∧ τ v = some a ∧ (τ, i + 1) ∈ B := by
        by_cases hv : ρ' v = none
        · obtain ⟨a, ha⟩ := hB.2.2.2 ρ' i hρ'B hcard' (by omega) v hv
          exact ⟨Function.update ρ' v (some a), a, partialSub_update_of_none hv a, by simp, ha⟩
        · cases hrv : ρ' v with
          | none => exact absurd hrv hv
          | some a =>
 -- Already assigned: we can apply `ih` directly with `i` instead of `i + 1`.
            exfalso
            cases a
            · exact ih₁ ρ' i hρ'B (by omega) fun l hl => by
                by_cases hlv : l = (v, true)
                · subst hlv; simpa using hrv
                · exact hfR' l (Clause.mem_resolvent.2 (Or.inl ⟨hl, hlv⟩))
            · exact ih₂ ρ' i hρ'B (by omega) fun l hl => by
                by_cases hlv : l = (v, false)
                · subst hlv; simpa using hrv
                · exact hfR' l (Clause.mem_resolvent.2 (Or.inr ⟨hl, hlv⟩))
      obtain ⟨τ, a, hsubτ, hτv, hτB⟩ := hstep
      have hfRτ : PartialFalsifies τ R := hfR'.mono hsubτ
      cases a
      · refine ih₁ τ (i + 1) hτB (by omega) fun l hl => ?_
        by_cases hlv : l = (v, true)
        · subst hlv; simpa using hτv
        · exact hfRτ l (Clause.mem_resolvent.2 (Or.inl ⟨hl, hlv⟩))
      · refine ih₂ τ (i + 1) hτB (by omega) fun l hl => ?_
        by_cases hlv : l = (v, false)
        · subst hlv; simpa using hτv
        · exact hfRτ l (Clause.mem_resolvent.2 (Or.inr ⟨hl, hlv⟩))
  intro hd
  exact hmain hd emptyPartial 0 hB.1 (by omega) (partialFalsifies_nil emptyPartial)

/-- if `B` is a `(w, h)`-winning strategy for `φ`, then
`H := {τ | (τ, |τ|) ∈ B}` is a `min(w, h)`-good set of partial assignments for `φ`. -/
theorem isGoodSet_of_winningStrategy {φ : CNF (Fin m)} {w h : ℕ}
    {B : Set ((Fin m → Option Bool) × ℕ)} (hB : IsWinningStrategy φ w h B) :
    IsGoodSet φ (min w h) {τ | (τ, (partialDom τ).card) ∈ B} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hB.1
  · intro ρ hρ
    have h1 := hB.2.1 ρ (partialDom ρ).card hρ
    exact le_min h1.1 h1.2.1
  · intro ρ hρ c hc
    exact (hB.2.1 ρ (partialDom ρ).card hρ).2.2 c hc
  · intro ρ hρ hlt i hi
    have hltw : (partialDom ρ).card < w := lt_of_lt_of_le hlt (min_le_left w h)
    have hlth : (partialDom ρ).card < h := lt_of_lt_of_le hlt (min_le_right w h)
    obtain ⟨a, ha⟩ := hB.2.2.2 ρ (partialDom ρ).card hρ hltw hlth i hi
    refine ⟨a, ?_⟩
    change (Function.update ρ i (some a), (partialDom (Function.update ρ i (some a))).card) ∈ B
    rw [partialDom_update_some,
      Finset.card_insert_of_notMem (by simp [mem_partialDom_iff, hi])]
    exact ha

end WinningStrategy

/-! ### Single-variable restriction lemma for resolution width -/

/-- if every resolution refutation of `φ` has width
at least `w + 2` (i.e. `¬ φ.RefutableInWidth (w + 1)`), then for any variable `x` there exists
`a : Bool` such that every resolution refutation of `φ.restrict x a` has width at least `w + 1`
(i.e. `¬ (φ.restrict x a).RefutableInWidth w`). -/
theorem exists_restrict_not_refutableInWidth {V : Type*} [DecidableEq V]
    {φ : CNF V} {w : ℕ} (hno : ¬ φ.RefutableInWidth (w + 1)) (x : V) :
    ∃ a : Bool, ¬ (φ.restrict x a).RefutableInWidth w := by
  by_contra hall
  push Not at hall
  have hlift : ∀ b : Bool, ∃ (ls : List (Clause V)) (c : Clause V),
      φ.IsProof ls ∧ c ∈ ls ∧ (∀ d ∈ ls, d.width ≤ w + 1) ∧
      ∀ l ∈ c, l = (x, !b) := fun b => by
    obtain ⟨ls', hp', hnil', hw'⟩ := hall b
    obtain ⟨ls, hp, hup, hdown⟩ := hp'.lift
    obtain ⟨c, hc, _, hsub⟩ := hup [] hnil'
    refine ⟨ls, c, hp, hc, fun d hd => ?_, fun l hl => (hsub l hl).resolve_left List.not_mem_nil⟩
    obtain ⟨c', hc', hd'⟩ := hdown d hd
    exact (Clause.width_le_width_add_one hd').trans (Nat.succ_le_succ (hw' c' hc'))
  obtain ⟨ls₀, c₀, hp₀, hc₀, hw₀, hl₀⟩ := hlift false
  obtain ⟨ls₁, c₁, hp₁, hc₁, hw₁, hl₁⟩ := hlift true
  by_cases h0 : (x, true) ∈ c₀
  · by_cases h1 : (x, false) ∈ c₁
    · have hres_nil : c₀.resolvent c₁ x = [] :=
        List.eq_nil_iff_forall_not_mem.2 fun l hl => by
          rcases Clause.mem_resolvent.1 hl with ⟨h, hne⟩ | ⟨h, hne⟩
          · exact hne (hl₀ l h)
          · exact hne (hl₁ l h)
      refine hno ⟨_, (hp₀.append hp₁).resolvent x (List.mem_append_left _ hc₀)
        (List.mem_append_right _ hc₁) h0 h1, hres_nil ▸ List.mem_cons_self, fun d hd => ?_⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · simp [hres_nil]
      · exact (List.mem_append.1 hd).elim (hw₀ d) (hw₁ d)
    · have hnil : c₁ = [] :=
        List.eq_nil_iff_forall_not_mem.2 fun l hl => h1 (hl₁ l hl ▸ hl)
      exact hno ⟨ls₁, hp₁, hnil ▸ hc₁, hw₁⟩
  · have hnil : c₀ = [] :=
      List.eq_nil_iff_forall_not_mem.2 fun l hl => h0 (hl₀ l hl ▸ hl)
    exact hno ⟨ls₀, hp₀, hnil ▸ hc₀, hw₀⟩

end CslibFrontier.Logics.Propositional.ResXor

end
