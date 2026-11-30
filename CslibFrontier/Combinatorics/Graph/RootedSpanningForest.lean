module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Directed Rooted Spanning Forests, Kruskal Orientation, Re-Rooting, and Component Merging

Combinatorial foundation for maintaining undirected connectivity via directed rooted spanning
forests:

1. **Rooted forests (`IsRootedForest`, `IsSpanningForest`)**: total order on ancestors, unique
   component roots, weak connectivity equivalence, and exact `FO`-definable transitive closure
   after deleting a set of tree edges (`reflTransGen_del_forest`).
2. **Lexicographic Kruskal spanning forest (`kruskalUndir`, `kruskalDir`)**: canonical acyclic
   spanning forest on any finite symmetric graph `(V_H, E_H)` on `Fin n`, oriented away from the
   minimum vertex of each connected component.
3. **Forest re-rooting (`rerootEdges`, `rerootTC`)**: reversing spines toward at most one new root
   per component preserves rooted-forest structure and admits an exact `FO`-definable transitive
   closure.
4. **Component merging (`mergeEdges`, `mergeTC`)**: combining re-rooted trees with bridge edges
   along a rooted forest `S_H` on roots yields a rooted spanning forest with exact `FO`-definable
   transitive closure.
-/

namespace CslibFrontier.Combinatorics.Graph

section RootedForest

variable {n : ℕ}

/-- A directed relation `S` on `Fin n` is a rooted forest (edges directed away from roots) if
every vertex has in-degree at most `1` and `S` is acyclic. -/
@[expose] public def IsRootedForest (S : Fin n → Fin n → Prop) : Prop :=
  (∀ u₁ u₂ v, S u₁ v → S u₂ v → u₁ = u₂) ∧
  (∀ u, ¬ Relation.TransGen S u u)

/-- A vertex `r` is a root of `S` if it has no incoming `S`-edge. -/
@[expose] public def IsForestRoot (S : Fin n → Fin n → Prop) (r : Fin n) : Prop :=
  ∀ w, ¬ S w r

/-- `S` is a directed rooted spanning forest of an undirected (symmetric) graph `E` on `Fin n`. -/
@[expose] public def IsSpanningForest (E S : Fin n → Fin n → Prop) : Prop :=
  IsRootedForest S ∧
  (∀ u v, S u v → E u v) ∧
  (∀ u v, Relation.ReflTransGen E u v ↔
    ∃ r, Relation.ReflTransGen S r u ∧ Relation.ReflTransGen S r v)

/-- Symmetric closure of a binary relation. -/
@[expose] public def SymRel {V : Type*} (R : V → V → Prop) (u v : V) : Prop :=
  R u v ∨ R v u

/-- In a rooted forest, `ReflTransGen S` is antisymmetric. -/
public theorem rootedForest_antisymm {S : Fin n → Fin n → Prop} (hS : IsRootedForest S)
    {u v : Fin n} (h1 : Relation.ReflTransGen S u v) (h2 : Relation.ReflTransGen S v u) :
    u = v := by
  cases h1 using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep hrest =>
    exact False.elim (hS.2 _ (Relation.TransGen.head' hstep (hrest.trans h2)))

/-- If `S` has in-degree at most `1`, the ancestors of any vertex `u` are linearly ordered by
`ReflTransGen S`. -/
public theorem ancestors_total {S : Fin n → Fin n → Prop}
    (hin : ∀ u₁ u₂ v, S u₁ v → S u₂ v → u₁ = u₂)
    {a b u : Fin n} (ha : Relation.ReflTransGen S a u) (hb : Relation.ReflTransGen S b u) :
    Relation.ReflTransGen S a b ∨ Relation.ReflTransGen S b a := by
  induction ha with
  | refl => exact Or.inr hb
  | @tail m v h_am h_mv ih =>
    cases hb with
    | refl => exact Or.inl (h_am.tail h_mv)
    | @tail m' _ h_bm' h_m'v =>
      have hm : m = m' := hin m m' v h_mv h_m'v
      subst hm
      exact ih h_bm'

/-- If `a` is a proper ancestor of `v` and `S m v`, then `a` is an ancestor of `m`. -/
public theorem reflTransGen_of_tail_ne {S : Fin n → Fin n → Prop}
    (hin : ∀ u₁ u₂ v, S u₁ v → S u₂ v → u₁ = u₂)
    {a m v : Fin n} (hav : Relation.ReflTransGen S a v) (hne : a ≠ v) (hmv : S m v) :
    Relation.ReflTransGen S a m := by
  cases hav with
  | refl => exact absurd rfl hne
  | @tail m' _ ham' hm'v =>
    have hm : m' = m := hin m' m v hm'v hmv
    rwa [← hm]

open Classical in
/-- Every vertex in a rooted forest on `Fin n` has a unique root ancestor. -/
public theorem exists_unique_root {S : Fin n → Fin n → Prop} (hS : IsRootedForest S)
    (u : Fin n) : ∃! r, IsForestRoot S r ∧ Relation.ReflTransGen S r u := by
  have hex : ∀ k (x : Fin n),
      (Finset.univ.filter fun w : Fin n => Relation.TransGen S w x).card ≤ k →
      ∃ r, IsForestRoot S r ∧ Relation.ReflTransGen S r x := by
    intro k
    induction k with
    | zero =>
      intro x hcard
      refine ⟨x, fun w hwx => ?_, .refl⟩
      have hmem : w ∈ Finset.univ.filter (fun z : Fin n => Relation.TransGen S z x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, .single hwx⟩
      have hpos : 0 < (Finset.univ.filter fun z : Fin n => Relation.TransGen S z x).card :=
        Finset.card_pos.mpr ⟨w, hmem⟩
      omega
    | succ k ih =>
      intro x hcard
      by_cases hroot : IsForestRoot S x
      · exact ⟨x, hroot, .refl⟩
      · dsimp [IsForestRoot] at hroot
        push Not at hroot
        obtain ⟨p, hpx⟩ := hroot
        have hss : (Finset.univ.filter fun w : Fin n => Relation.TransGen S w p) ⊂
            (Finset.univ.filter fun w : Fin n => Relation.TransGen S w x) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            exact hw.tail hpx
          · have hp_in : p ∈ Finset.univ.filter (fun w : Fin n => Relation.TransGen S w x) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, .single hpx⟩
            rw [← heq] at hp_in
            exact hS.2 p (Finset.mem_filter.mp hp_in).2
        have hlt := Finset.card_lt_card hss
        obtain ⟨r, hr, hrp⟩ := ih p (by omega)
        exact ⟨r, hr, hrp.tail hpx⟩
  obtain ⟨r, hr, hru⟩ := hex n u ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
  refine ⟨r, ⟨hr, hru⟩, fun r' ⟨hr', hr'u⟩ => ?_⟩
  rcases ancestors_total hS.1 hr'u hru with h1 | h2
  · cases h1 with
    | refl => rfl
    | tail _ hstep => exact False.elim (hr _ hstep)
  · cases h2 with
    | refl => rfl
    | tail _ hstep => exact False.elim (hr' _ hstep)

/-- Two vertices in a rooted forest have a common ancestor iff they have the same root. -/
public theorem exists_common_anc_iff_same_root {S : Fin n → Fin n → Prop} (hS : IsRootedForest S)
    (u v : Fin n) :
    (∃ a, Relation.ReflTransGen S a u ∧ Relation.ReflTransGen S a v) ↔
    (∃ r, IsForestRoot S r ∧ Relation.ReflTransGen S r u ∧ Relation.ReflTransGen S r v) := by
  constructor
  · rintro ⟨a, hau, hav⟩
    obtain ⟨r, ⟨hr, hra⟩, _⟩ := exists_unique_root hS a
    exact ⟨r, hr, hra.trans hau, hra.trans hav⟩
  · rintro ⟨r, _, hru, hrv⟩
    exact ⟨r, hru, hrv⟩

/-- Weak connectivity in a rooted forest equals sharing an ancestor (or sharing a root). -/
public theorem weakConn_iff_exists_anc {S : Fin n → Fin n → Prop} (hS : IsRootedForest S)
    (u v : Fin n) :
    Relation.ReflTransGen (SymRel S) u v ↔
      ∃ r, Relation.ReflTransGen S r u ∧ Relation.ReflTransGen S r v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨u, .refl, .refl⟩
    | @tail m b _ hmb ih =>
      obtain ⟨r, hru, hrm⟩ := ih
      rcases hmb with hdir | hrev
      · exact ⟨r, hru, hrm.tail hdir⟩
      · obtain ⟨r₀, ⟨hr₀, hr₀b⟩, _⟩ := exists_unique_root hS b
        have hr₀m : Relation.ReflTransGen S r₀ m := hr₀b.tail hrev
        rcases ancestors_total hS.1 hr₀m hrm with h1 | h2
        · exact ⟨r₀, h1.trans hru, hr₀b⟩
        · cases h2 with
          | refl => exact ⟨r, hru, hr₀b⟩
          | tail _ hstep => exact False.elim (hr₀ _ hstep)
  · rintro ⟨r, hru, hrv⟩
    have hback : ∀ {a b}, Relation.ReflTransGen S a b → Relation.ReflTransGen (SymRel S) b a := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | tail _ hstep ih => exact Relation.ReflTransGen.head (Or.inr hstep) ih
    have hfwd : ∀ {a b}, Relation.ReflTransGen S a b → Relation.ReflTransGen (SymRel S) a b :=
      fun hab => Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ hab
    exact (hback hru).trans (hfwd hrv)

/-- Deleting a subset `D` of edges from a rooted forest `S` yields a rooted forest `S'` whose
transitive closure is `FO`-definable from `S`, `S^*`, and `D`. -/
public theorem reflTransGen_del_forest {S D : Fin n → Fin n → Prop} (hS : IsRootedForest S) :
    let S' : Fin n → Fin n → Prop := fun a b => S a b ∧ ¬ D a b
    IsRootedForest S' ∧
    ∀ u v, Relation.ReflTransGen S' u v ↔
      Relation.ReflTransGen S u v ∧
        ¬ ∃ a b, Relation.ReflTransGen S u a ∧ S a b ∧ D a b ∧ Relation.ReflTransGen S b v := by
  intro S'
  have hS'_rf : IsRootedForest S' :=
    ⟨fun u₁ u₂ v h1 h2 => hS.1 u₁ u₂ v h1.1 h2.1,
     fun u hu => hS.2 u (Relation.TransGen.mono (fun _ _ h => h.1) _ _ hu)⟩
  refine ⟨hS'_rf, fun u v => ?_⟩
  constructor
  · intro h
    refine ⟨Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ h, ?_⟩
    rintro ⟨a, b, hua, hab, hDab, hbv⟩
    -- Induction on `h`: `(a, b)` must be traversed as a step in `S'`.
    induction h with
    | refl =>
      have h1 : Relation.TransGen S u u :=
        Relation.TransGen.trans_left (Relation.TransGen.tail' hua hab) hbv
      exact hS.2 u h1
    | @tail m w h_um h_mw ih =>
      by_cases hbw : b = w
      · subst hbw
        have hm_eq : m = a := hS.1 m a b h_mw.1 hab
        subst hm_eq
        exact h_mw.2 hDab
      · exact ih (reflTransGen_of_tail_ne hS.1 hbv hbw h_mw.1)
  · rintro ⟨huv, hno⟩
    induction huv with
    | refl => exact .refl
    | @tail m w h_um h_mw ih =>
      have hnd : ¬ D m w := fun hD => hno ⟨m, w, h_um, h_mw, hD, .refl⟩
      have hno_m : ¬ ∃ a b, Relation.ReflTransGen S u a ∧ S a b ∧ D a b ∧
          Relation.ReflTransGen S b m := by
        rintro ⟨a, b, hua, hab, hDab, hbm⟩
        exact hno ⟨a, b, hua, hab, hDab, hbm.tail h_mw⟩
      exact (ih hno_m).tail ⟨h_mw, hnd⟩

end RootedForest

/-! ### 2. Lexicographic Kruskal spanning forest and minimum-root orientation -/

section Kruskal

variable {n : ℕ}

/-- Strict lexicographic order on unordered pairs `{a, b}` and `{u, v}` in `Fin n`. -/
@[expose] public def edgeLexLt (a b u v : Fin n) : Prop :=
  min a b < min u v ∨ (min a b = min u v ∧ max a b < max u v)

/-- Numeric rank of an unordered pair `{a, b}` in `Fin n` matching `edgeLexLt`. -/
private def edgeLexKey (a b : Fin n) : ℕ :=
  (min a b).val * n + (max a b).val

private theorem edgeLexLt_iff_key (a b u v : Fin n) :
    edgeLexLt a b u v ↔ edgeLexKey a b < edgeLexKey u v := by
  have h1 : (max a b).val < n := (max a b).isLt
  have h2 : (max u v).val < n := (max u v).isLt
  simp only [edgeLexLt, edgeLexKey, Fin.lt_def, Fin.ext_iff]
  constructor
  · rintro (h | ⟨h1', h2'⟩)
    · have hmul : ((min a b).val + 1) * n ≤ (min u v).val * n := Nat.mul_le_mul_right n h
      have hdist : (min a b).val * n + n ≤ (min u v).val * n := by
        simpa [Nat.add_mul] using hmul
      omega
    · rw [h1']; omega
  · intro h
    by_cases heq : (min a b).val = (min u v).val
    · rw [heq] at h; right; exact ⟨heq, by omega⟩
    · left
      by_contra hge
      have hlt2 : (min u v).val + 1 ≤ (min a b).val := by omega
      have hmul : ((min u v).val + 1) * n ≤ (min a b).val * n := Nat.mul_le_mul_right n hlt2
      have hdist : (min u v).val * n + n ≤ (min a b).val * n := by
        simpa [Nat.add_mul] using hmul
      omega

private theorem edgeLexLt_symm_left (a b u v : Fin n) :
    edgeLexLt b a u v ↔ edgeLexLt a b u v := by
  simp only [edgeLexLt, min_comm, max_comm]

private theorem edgeLexLt_symm_right (a b u v : Fin n) :
    edgeLexLt a b v u ↔ edgeLexLt a b u v := by
  simp only [edgeLexLt, min_comm, max_comm]

/-- Undirected Kruskal spanning forest `M_H` of a symmetric graph `E_H` restricted to `V_H`. -/
@[expose] public def kruskalUndir (V_H : Fin n → Prop) (E_H : Fin n → Fin n → Prop)
    (u v : Fin n) : Prop :=
  V_H u ∧ V_H v ∧ u ≠ v ∧ E_H u v ∧
  ¬ Relation.ReflTransGen (fun a b => V_H a ∧ V_H b ∧ E_H a b ∧ edgeLexLt a b u v) u v

/-- Minimum vertex of `u`'s connected component in `M_H`. -/
@[expose] public def isMinComp (V_H : Fin n → Prop) (M_H : Fin n → Fin n → Prop)
    (u r₀ : Fin n) : Prop :=
  V_H r₀ ∧ Relation.ReflTransGen M_H u r₀ ∧ ∀ w, Relation.ReflTransGen M_H u w → r₀ ≤ w

/-- Directed Kruskal spanning forest `S_H` obtained by orienting each edge of `M_H` away from the
minimum vertex of its connected component. -/
@[expose] public def kruskalDir (V_H : Fin n → Prop) (E_H : Fin n → Fin n → Prop)
    (u v : Fin n) : Prop :=
  let M_H := kruskalUndir V_H E_H
  M_H u v ∧ ∃ r₀, isMinComp V_H M_H u r₀ ∧
    Relation.ReflTransGen (fun a b => M_H a b ∧ ¬ (a = u ∧ b = v) ∧ ¬ (a = v ∧ b = u)) r₀ u

private theorem kruskalUndir_symm {V_H : Fin n → Prop} {E_H : Fin n → Fin n → Prop}
    (hsym : ∀ u v, E_H u v → E_H v u) {u v : Fin n} (h : kruskalUndir V_H E_H u v) :
    kruskalUndir V_H E_H v u := by
  refine ⟨h.2.1, h.1, h.2.2.1.symm, hsym u v h.2.2.2.1, fun hrt => h.2.2.2.2 ?_⟩
  have hrev : ∀ {x y},
      Relation.ReflTransGen (fun a b => V_H a ∧ V_H b ∧ E_H a b ∧ edgeLexLt a b v u) x y →
      Relation.ReflTransGen (fun a b => V_H a ∧ V_H b ∧ E_H a b ∧ edgeLexLt a b u v) y x := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ hstep ih =>
      refine Relation.ReflTransGen.head
        ⟨hstep.2.1, hstep.1, hsym _ _ hstep.2.2.1, ?_⟩ ih
      exact (edgeLexLt_symm_left _ _ _ _).mp ((edgeLexLt_symm_right _ _ _ _).mp hstep.2.2.2)
  exact hrev hrt

private theorem reflTransGen_symm {R : Fin n → Fin n → Prop}
    (hsym : ∀ a b, R a b → R b a) {u v : Fin n}
    (h : Relation.ReflTransGen R u v) : Relation.ReflTransGen R v u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (hsym _ _ hstep) ih

/-- Every edge of `E_H` on `V_H` has its endpoints connected in `kruskalUndir V_H E_H`. -/
private theorem kruskalUndir_connects_edge {V_H : Fin n → Prop} {E_H : Fin n → Fin n → Prop} :
    ∀ k (u v : Fin n), edgeLexKey u v ≤ k →
      V_H u → V_H v → E_H u v → Relation.ReflTransGen (kruskalUndir V_H E_H) u v := by
  intro k
  induction k with
  | zero =>
    intro u v hkey hu hv huv
    by_cases hne : u = v
    · subst hne; exact .refl
    · refine .single ⟨hu, hv, hne, huv, fun hrt => ?_⟩
      cases hrt with
      | refl => exact hne rfl
      | tail _ hstep =>
        have hlt := (edgeLexLt_iff_key _ _ _ _).mp hstep.2.2.2
        omega
  | succ k ih =>
    intro u v hkey hu hv huv
    by_cases hne : u = v
    · subst hne; exact .refl
    · by_cases hlt : Relation.ReflTransGen
          (fun a b => V_H a ∧ V_H b ∧ E_H a b ∧ edgeLexLt a b u v) u v
      · have hgen : ∀ w,
            Relation.ReflTransGen (fun a b => V_H a ∧ V_H b ∧ E_H a b ∧ edgeLexLt a b u v) u w →
            Relation.ReflTransGen (kruskalUndir V_H E_H) u w := by
          intro w hw
          induction hw with
          | refl => exact .refl
          | @tail m c _ hstep ihp =>
            have hk : edgeLexKey m c ≤ k := by
              have := (edgeLexLt_iff_key m c u v).mp hstep.2.2.2
              omega
            exact ihp.trans (ih m c hk hstep.1 hstep.2.1 hstep.2.2.1)
        exact hgen v hlt
      · exact .single ⟨hu, hv, hne, huv, hlt⟩

/-- Clean bridge theorem for `kruskalUndir` (direct induction on max edge key `K`). -/
private theorem kruskalUndir_no_cycle {V_H : Fin n → Prop} {E_H : Fin n → Fin n → Prop}
    (hsym : ∀ u v, E_H u v → E_H v u) {u v : Fin n} (huv : kruskalUndir V_H E_H u v) :
    ¬ Relation.ReflTransGen
        (fun a b => kruskalUndir V_H E_H a b ∧ ¬ (a = u ∧ b = v) ∧ ¬ (a = v ∧ b = u)) u v := by
  let M_H := kruskalUndir V_H E_H
  have hkey_symm : ∀ a b : Fin n, edgeLexKey b a = edgeLexKey a b := fun a b => by
    simp [edgeLexKey, min_comm, max_comm]
  have hkey_inj : ∀ {a b c d : Fin n},
      edgeLexKey a b = edgeLexKey c d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a b c d heq
    have hmin_eq : min a b = min c d := by
      have h1 : (max a b).val < n := (max a b).isLt
      have h2 : (max c d).val < n := (max c d).isLt
      change (min a b).val * n + (max a b).val = (min c d).val * n + (max c d).val at heq
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : ((min a b).val + 1) * n ≤ (min c d).val * n := Nat.mul_le_mul_right n hlt
        have hdist : (min a b).val * n + n ≤ (min c d).val * n := by
          simpa [Nat.add_mul] using hmul
        omega
      · have hmul : ((min c d).val + 1) * n ≤ (min a b).val * n := Nat.mul_le_mul_right n hgt
        have hdist : (min c d).val * n + n ≤ (min a b).val * n := by
          simpa [Nat.add_mul] using hmul
        omega
    have hmax_eq : max a b = max c d := by
      dsimp [edgeLexKey] at heq
      have hmin_v : (min a b).val = (min c d).val := congrArg Fin.val hmin_eq
      apply Fin.ext; nlinarith
    rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
    · rw [min_eq_left hab, min_eq_left hcd] at hmin_eq
      rw [max_eq_right hab, max_eq_right hcd] at hmax_eq
      exact Or.inl ⟨hmin_eq, hmax_eq⟩
    · rw [min_eq_left hab, min_eq_right hdc] at hmin_eq
      rw [max_eq_right hab, max_eq_left hdc] at hmax_eq
      exact Or.inr ⟨hmin_eq, hmax_eq⟩
    · rw [min_eq_right hba, min_eq_left hcd] at hmin_eq
      rw [max_eq_left hba, max_eq_right hcd] at hmax_eq
      exact Or.inr ⟨hmax_eq, hmin_eq⟩
    · rw [min_eq_right hba, min_eq_right hdc] at hmin_eq
      rw [max_eq_left hba, max_eq_left hdc] at hmax_eq
      exact Or.inl ⟨hmax_eq, hmin_eq⟩
  suffices hgen : ∀ (K : ℕ) (x y : Fin n),
      M_H x y →
      Relation.ReflTransGen (fun a b =>
        M_H a b ∧ ¬ (a = x ∧ b = y) ∧ ¬ (a = y ∧ b = x) ∧ edgeLexKey a b ≤ K) x y → False by
    intro hpath
    exact hgen (n * n) u v huv (Relation.ReflTransGen.mono (fun a b hab =>
      ⟨hab.1, hab.2.1, hab.2.2, by
        dsimp [edgeLexKey]
        have h1 : (min a b).val < n := (min a b).isLt
        have h2 : (max a b).val < n := (max a b).isLt
        nlinarith⟩) _ _ hpath)
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    intro x y hxy hp
    -- First show `edgeLexKey x y < K`.
    have hxy_lt_K : edgeLexKey x y < K := by
      by_contra hge
      apply hxy.2.2.2.2
      refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ hp
      have hne : edgeLexKey a b ≠ edgeLexKey x y := by
        intro heq
        rcases hkey_inj heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab.2.1 ⟨rfl, rfl⟩
        · exact hab.2.2.1 ⟨rfl, rfl⟩
      exact ⟨hab.1.1, hab.1.2.1, hab.1.2.2.2.1, (edgeLexLt_iff_key _ _ _ _).mpr (by omega)⟩
    let R_lt : Fin n → Fin n → Prop := fun a b =>
      M_H a b ∧ ¬ (a = x ∧ b = y) ∧ ¬ (a = y ∧ b = x) ∧ edgeLexKey a b < K
    have hRlt_symm : ∀ a b, R_lt a b → R_lt b a := fun a b h =>
      ⟨kruskalUndir_symm hsym h.1, fun ⟨h1, h2⟩ => h.2.2.1 ⟨h2, h1⟩,
       fun ⟨h1, h2⟩ => h.2.1 ⟨h2, h1⟩, by rw [hkey_symm]; exact h.2.2.2⟩
    -- Extract either a path in `R_lt` (all keys `< K`), or a first edge `(a, b)` of key `K`
    -- and a last edge `(a', b')` of key `K` in `hp`!
    have hsplit : ∀ {s t : Fin n},
        Relation.ReflTransGen (fun a b =>
          M_H a b ∧ ¬ (a = x ∧ b = y) ∧ ¬ (a = y ∧ b = x) ∧ edgeLexKey a b ≤ K) s t →
        Relation.ReflTransGen R_lt s t ∨
          ∃ a b, M_H a b ∧ edgeLexKey a b = K ∧
            Relation.ReflTransGen R_lt s a ∧
            (Relation.ReflTransGen R_lt b t ∨ Relation.ReflTransGen R_lt a t) := by
      intro s t hst
      induction hst with
      | refl => exact Or.inl .refl
      | @tail m c _ hstep ihp =>
        by_cases hK : edgeLexKey m c = K
        · rcases ihp with hlt | ⟨a, b, hab, hkey, hsa, htail⟩
          · exact Or.inr ⟨m, c, hstep.1, hK, hlt, Or.inl .refl⟩
          · -- `{m, c}` and `{a, b}` BOTH have key `K`, so `{m, c} = {a, b}`!
            rcases hkey_inj (hK.trans hkey.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨m, c, hab, hkey, hsa, Or.inl .refl⟩
            · exact Or.inr ⟨c, m, hab, hkey, hsa, Or.inr .refl⟩
        · have hstep_lt : R_lt m c := ⟨hstep.1, hstep.2.1, hstep.2.2.1, by omega⟩
          rcases ihp with hlt | ⟨a, b, hab, hkey, hsa, hbt | hat⟩
          · exact Or.inl (hlt.tail hstep_lt)
          · exact Or.inr ⟨a, b, hab, hkey, hsa, Or.inl (hbt.tail hstep_lt)⟩
          · exact Or.inr ⟨a, b, hab, hkey, hsa, Or.inr (hat.tail hstep_lt)⟩
    rcases hsplit hp with hlt | ⟨a, b, hab, hkey, hxa, hby | hay⟩
    · exact ih (K - 1) (by omega) x y hxy
        (Relation.ReflTransGen.mono (fun a b h => ⟨h.1, h.2.1, h.2.2.1, by omega⟩) _ _ hlt)
    · -- `a ↝ x`, `x → y`, `y ↝ b` (all `< K`) gives `a ↝ b` with all keys `< key(a,b)`!
      have hax : Relation.ReflTransGen (fun p q => V_H p ∧ V_H q ∧ E_H p q ∧ edgeLexLt p q a b)
          a x :=
        Relation.ReflTransGen.mono (fun p q h =>
          ⟨h.1.1, h.1.2.1, h.1.2.2.2.1, (edgeLexLt_iff_key _ _ _ _).mpr (by omega)⟩) _ _
          (reflTransGen_symm hRlt_symm hxa)
      have hxy_lt : V_H x ∧ V_H y ∧ E_H x y ∧ edgeLexLt x y a b :=
        ⟨hxy.1, hxy.2.1, hxy.2.2.2.1, (edgeLexLt_iff_key _ _ _ _).mpr (by omega)⟩
      have hyb : Relation.ReflTransGen (fun p q => V_H p ∧ V_H q ∧ E_H p q ∧ edgeLexLt p q a b)
          y b :=
        Relation.ReflTransGen.mono (fun p q h =>
          ⟨h.1.1, h.1.2.1, h.1.2.2.2.1, (edgeLexLt_iff_key _ _ _ _).mpr (by omega)⟩) _ _
          (reflTransGen_symm hRlt_symm hby)
      exact hab.2.2.2.2 ((hax.tail hxy_lt).trans hyb)
    · -- `x ↝ a ↝ y` all in `R_lt`!
      exact ih (K - 1) (by omega) x y hxy
        (Relation.ReflTransGen.mono (fun p q h => ⟨h.1, h.2.1, h.2.2.1, by omega⟩) _ _
          (hxa.trans hay))

open Classical in
/-- `kruskalDir V_H E_H` is a directed rooted spanning forest of `(V_H, E_H)` (when `E_H` is
symmetric): it is a rooted forest, contained in `E_H`, and connects exactly the same pairs in
`V_H` as `E_H` restricted to `V_H`. -/
public theorem kruskalDir_isSpanningForest {V_H : Fin n → Prop} {E_H : Fin n → Fin n → Prop}
    (hsym : ∀ u v, E_H u v → E_H v u) :
    let E_res : Fin n → Fin n → Prop := fun u v => V_H u ∧ V_H v ∧ E_H u v
    let S_H := kruskalDir V_H E_H
    IsRootedForest S_H ∧
    (∀ u v, S_H u v → E_res u v) ∧
    (∀ u v, V_H u → V_H v →
      (Relation.ReflTransGen E_res u v ↔
        ∃ r, Relation.ReflTransGen S_H r u ∧ Relation.ReflTransGen S_H r v)) := by
  intro E_res S_H
  let M_H := kruskalUndir V_H E_H
  have hM_symm : ∀ a b, M_H a b → M_H b a := fun a b h => kruskalUndir_symm hsym h
  -- Helper: every `u` with `V_H u` has a unique minimum vertex `r₀` in its `M_H`-component.
  have hex_min : ∀ u, V_H u → ∃ r₀, isMinComp V_H M_H u r₀ := by
    intro u hu
    let comp := Finset.univ.filter fun w : Fin n => Relation.ReflTransGen M_H u w
    have hne : comp.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩⟩
    let r₀ := comp.min' hne
    have hr₀_mem : r₀ ∈ comp := Finset.min'_mem comp hne
    have hur₀ : Relation.ReflTransGen M_H u r₀ := (Finset.mem_filter.mp hr₀_mem).2
    have hr₀_VH : V_H r₀ := by
      have hVH : ∀ w, Relation.ReflTransGen M_H u w → V_H w := fun w hw => by
        cases hw with
        | refl => exact hu
        | tail _ hstep => exact hstep.2.1
      exact hVH r₀ hur₀
    exact ⟨r₀, hr₀_VH, hur₀, fun w hw =>
      Finset.min'_le comp w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)⟩
  have hmin_eq : ∀ {u v r₁ r₂}, Relation.ReflTransGen M_H u v →
      isMinComp V_H M_H u r₁ → isMinComp V_H M_H v r₂ → r₁ = r₂ := by
    intro u v r₁ r₂ huv h1 h2
    have h12 : r₁ ≤ r₂ := h1.2.2 r₂ (huv.trans h2.2.1)
    have h21 : r₂ ≤ r₁ := h2.2.2 r₁ ((reflTransGen_symm hM_symm huv).trans h1.2.1)
    exact le_antisymm h12 h21
  -- Deleting `{u, v}` from `M_H`: if `M_H u v` and `r₀` is connected to `u` in `M_H`, then
  -- `r₀` reaches EITHER `u` OR `v` (and NOT both!) in `M_H \ {{u, v}}`.
  have hsplit_del : ∀ {u v r₀ : Fin n}, M_H u v → Relation.ReflTransGen M_H r₀ u →
      Relation.ReflTransGen
        (fun a b => M_H a b ∧ ¬ (a = u ∧ b = v) ∧ ¬ (a = v ∧ b = u)) r₀ u ∨
      Relation.ReflTransGen
        (fun a b => M_H a b ∧ ¬ (a = u ∧ b = v) ∧ ¬ (a = v ∧ b = u)) r₀ v := by
    intro u v r₀ huv hru
    let R := fun a b => M_H a b ∧ ¬ (a = u ∧ b = v) ∧ ¬ (a = v ∧ b = u)
    have hgen : ∀ {x : Fin n}, Relation.ReflTransGen M_H r₀ x →
        (Relation.ReflTransGen R r₀ x ∨ Relation.ReflTransGen R r₀ u ∨
          Relation.ReflTransGen R r₀ v) := by
      intro x hrx
      induction hrx with
      | refl => exact Or.inl .refl
      | @tail m c _ hmc ih =>
        rcases ih with hm | hu_r | hv_r
        · by_cases h1 : m = u ∧ c = v
          · exact Or.inr (Or.inl (h1.1 ▸ hm))
          · by_cases h2 : m = v ∧ c = u
            · exact Or.inr (Or.inr (h2.1 ▸ hm))
            · exact Or.inl (hm.tail ⟨hmc, h1, h2⟩)
        · exact Or.inr (Or.inl hu_r)
        · exact Or.inr (Or.inr hv_r)
    rcases hgen hru with h | h | h
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  -- Every `M_H`-edge is oriented in at least one direction in `S_H` and NEVER in both!
  have horient : ∀ {u v}, M_H u v → S_H u v ∨ S_H v u := by
    intro u v huv
    obtain ⟨r₀, hr₀⟩ := hex_min u huv.1
    have hr₀_v : isMinComp V_H M_H v r₀ :=
      ⟨hr₀.1, (Relation.ReflTransGen.single (hM_symm u v huv)).trans hr₀.2.1,
       fun w hw => hr₀.2.2 w ((Relation.ReflTransGen.single huv).trans hw)⟩
    rcases hsplit_del huv (reflTransGen_symm hM_symm hr₀.2.1) with h1 | h2
    · exact Or.inl ⟨huv, r₀, hr₀, h1⟩
    · refine Or.inr ⟨hM_symm u v huv, r₀, hr₀_v, ?_⟩
      exact Relation.ReflTransGen.mono (fun a b h => ⟨h.1, h.2.2, h.2.1⟩) _ _ h2
  have hanti_dir : ∀ {u v}, S_H u v → ¬ S_H v u := by
    intro u v h1 h2
    obtain ⟨huv, r₁, hr₁, hp1⟩ := h1
    obtain ⟨_, r₂, hr₂, hp2⟩ := h2
    have hr : r₁ = r₂ := hmin_eq (.single huv) hr₁ hr₂
    subst hr
    let R := fun a b => M_H a b ∧ ¬ (a = u ∧ b = v) ∧ ¬ (a = v ∧ b = u)
    have hR_symm : ∀ a b, R a b → R b a := fun a b h =>
      ⟨hM_symm a b h.1, fun ⟨ha, hb⟩ => h.2.2 ⟨hb, ha⟩, fun ⟨ha, hb⟩ => h.2.1 ⟨hb, ha⟩⟩
    have hp2' : Relation.ReflTransGen R r₁ v :=
      Relation.ReflTransGen.mono (fun a b h => ⟨h.1, h.2.2, h.2.1⟩) _ _ hp2
    exact kruskalUndir_no_cycle hsym huv ((reflTransGen_symm hR_symm hp1).trans hp2')
  -- 1. `IsRootedForest S_H`:
  have hRF : IsRootedForest S_H := by
    constructor
    · -- In-degree ≤ 1:
      intro u₁ u₂ v h1 h2
      by_contra hne
      obtain ⟨hu1v, r₁, hr₁, hp1⟩ := h1
      obtain ⟨hu2v, r₂, hr₂, hp2⟩ := h2
      have hr : r₁ = r₂ :=
        hmin_eq ((Relation.ReflTransGen.single hu1v).trans
          (.single (hM_symm u₂ v hu2v))) hr₁ hr₂
      subst hr
      -- Notice `hp1` (from `r₁` to `u₁` avoiding `{u₁, v}`) CANNOT visit `v` (otherwise `r₁`
      -- reaches `v` avoiding `{u₁, v}`, contradicting `kruskalUndir_no_cycle hu1v`)!
      -- Hence `hp1` avoids `{u₂, v}` too!
      let R1 := fun a b => M_H a b ∧ ¬ (a = u₁ ∧ b = v) ∧ ¬ (a = v ∧ b = u₁)
      let R2 := fun a b => M_H a b ∧ ¬ (a = u₂ ∧ b = v) ∧ ¬ (a = v ∧ b = u₂)
      have hR1_symm : ∀ a b, R1 a b → R1 b a := fun a b h =>
        ⟨hM_symm a b h.1, fun ⟨ha, hb⟩ => h.2.2 ⟨hb, ha⟩, fun ⟨ha, hb⟩ => h.2.1 ⟨hb, ha⟩⟩
      have hR2_symm : ∀ a b, R2 a b → R2 b a := fun a b h =>
        ⟨hM_symm a b h.1, fun ⟨ha, hb⟩ => h.2.2 ⟨hb, ha⟩, fun ⟨ha, hb⟩ => h.2.1 ⟨hb, ha⟩⟩
      have hno_v : ∀ {x : Fin n}, Relation.ReflTransGen R1 r₁ x →
          Relation.ReflTransGen R1 x u₁ → x ≠ v := by
        intro x hrx hxu hxv
        subst hxv
        exact kruskalUndir_no_cycle hsym hu1v (reflTransGen_symm hR1_symm hxu)
      have hp1_in_R2 : ∀ {x : Fin n}, Relation.ReflTransGen R1 r₁ x →
          Relation.ReflTransGen R1 x u₁ → Relation.ReflTransGen R2 r₁ x := by
        intro x hrx hxu
        induction hrx with
        | refl => exact .refl
        | @tail m c hrm hmc ih =>
          have hm_ne : m ≠ v := hno_v hrm (Relation.ReflTransGen.head hmc hxu)
          have hc_ne : c ≠ v := hno_v (hrm.tail hmc) hxu
          exact (ih (Relation.ReflTransGen.head hmc hxu)).tail
            ⟨hmc.1, fun ⟨_, hb⟩ => hc_ne hb, fun ⟨ha, _⟩ => hm_ne ha⟩
      have hr1_u1_R2 : Relation.ReflTransGen R2 r₁ u₁ := hp1_in_R2 hp1 .refl
      have hu1v_R2 : R2 u₁ v :=
        ⟨hu1v, fun ⟨ha, _⟩ => hne ha, fun ⟨ha, _⟩ => hu1v.2.2.1 ha⟩
      have hu2_v_R2 : Relation.ReflTransGen R2 u₂ v :=
        (reflTransGen_symm hR2_symm hp2).trans (hr1_u1_R2.tail hu1v_R2)
      exact kruskalUndir_no_cycle hsym hu2v hu2_v_R2
    · -- Acyclic: if `TransGen S_H u u`, extract a simple cycle? Even easier: let `(a, b)` be the
      -- first edge of `TransGen S_H u u` (`S_H u b` and `ReflTransGen S_H b u`).
      -- Wait: `S_H b u` is impossible by `hanti_dir`, and if `b ↝ u` in `S_H` avoids `{u, b}` then
      -- we contradict `kruskalUndir_no_cycle`! What if `b ↝ u` uses `(u, b)` again? Take the
      -- SHORTEST non-empty directed cycle in `S_H`, or simply note that if `S_H x y` and
      -- `ReflTransGen S_H y x`, then taking the LAST occurrence of `x` in `y ↝ x` gives a path
      -- `y ↝ x` avoiding `(x, y)` and `(y, x)`!
      intro u hcyc
      -- Prove that for any `x y`, `S_H x y` and `ReflTransGen S_H y x` is impossible!
      -- Induct on the length of the `S_H`-walk from `y` to `x`!
      have hno_back : ∀ (k : ℕ) (x y : Fin n),
          S_H x y →
          (∃ L : List (Fin n), L.length ≤ k ∧
            (∀ i : Fin L.length,
              S_H (if h : i.val = 0 then y else L.get ⟨i.val - 1, by omega⟩) (L.get i)) ∧
            (if h : L.length = 0 then y = x else L.get ⟨L.length - 1, by omega⟩ = x)) →
          False := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro x y hxy ⟨L, hlen, hsteps, hend⟩
          cases hL : L with
          | nil =>
            simp only [hL, List.length_nil, ↓reduceDIte] at hend
            exact hxy.1.2.2.1 hend.symm
          | cons z zs =>
            -- Every step in `L` is an `S_H`-edge; if any step uses `(x, y)`, we get a strictly
            -- shorter cycle! And NO step can use `(y, x)` by `hanti_dir hxy`!
            let R := fun a b => M_H a b ∧ ¬ (a = x ∧ b = y) ∧ ¬ (a = y ∧ b = x)
            have hwalk_R : ∀ (m : ℕ) (hm : m ≤ L.length),
                Relation.ReflTransGen R y (if h : m = 0 then y else L.get ⟨m - 1, by omega⟩) ∨
                ∃ i : Fin L.length, i.val < m ∧
                  (if h : i.val = 0 then y else L.get ⟨i.val - 1, by omega⟩) = x ∧
                  L.get i = y := by
              intro m
              induction m with
              | zero => intro _; exact Or.inl .refl
              | succ m ihm =>
                intro hm
                rcases ihm (by omega) with hprev | hex
                · let idx : Fin L.length := ⟨m, by omega⟩
                  have hst := hsteps idx
                  have hne_yx : ¬ ((if h : m = 0 then y else L.get ⟨m - 1, by omega⟩) = y ∧
                      L.get idx = x) := fun ⟨h1, h2⟩ => hanti_dir hxy (h1 ▸ h2 ▸ hst)
                  by_cases heq_xy : (if h : m = 0 then y else L.get ⟨m - 1, by omega⟩) = x ∧
                      L.get idx = y
                  · exact Or.inr ⟨idx, Nat.lt_succ_self m, heq_xy.1, heq_xy.2⟩
                  · left
                    have hRstep : R (if h : m = 0 then y else L.get ⟨m - 1, by omega⟩)
                        (L.get idx) := ⟨hst.1, heq_xy, hne_yx⟩
                    simpa [idx] using hprev.tail hRstep
                · obtain ⟨i, hi, h1, h2⟩ := hex
                  exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩
            rcases hwalk_R L.length le_rfl with hR | ⟨i, _, hi1, _⟩
            · have hlast :
                  (if h : L.length = 0 then y else L.get ⟨L.length - 1, by omega⟩) = x := by
                split_ifs at hend ⊢ <;> exact hend
              rw [hlast] at hR
              have hR_symm : ∀ a b, R a b → R b a := fun a b h =>
                ⟨hM_symm a b h.1, fun ⟨ha, hb⟩ => h.2.2 ⟨hb, ha⟩, fun ⟨ha, hb⟩ => h.2.1 ⟨hb, ha⟩⟩
              exact kruskalUndir_no_cycle hsym hxy.1 (reflTransGen_symm hR_symm hR)
            · -- Found a strictly shorter prefix `L.take i.val` ending at `x`!
              have hi0 : i.val ≠ 0 := by
                intro h0
                simp only [h0, ↓reduceDIte] at hi1
                exact hxy.1.2.2.1 hi1.symm
              refine ih i.val (by omega) x y hxy ⟨L.take i.val, by simp, fun j => ?_, ?_⟩
              · have hj_lt : j.val < i.val := by
                  have := j.isLt; simp only [List.length_take] at this; omega
                have hj_L : j.val < L.length := lt_trans hj_lt i.isLt
                have hst := hsteps ⟨j.val, hj_L⟩
                by_cases hj0 : j.val = 0
                · simp only [hj0, ↓reduceDIte] at hst ⊢
                  simp only [List.get_eq_getElem, List.getElem_take]
                  simpa only [List.get_eq_getElem, hj0] using hst
                · simp only [hj0, ↓reduceDIte] at hst ⊢
                  simp only [List.get_eq_getElem, List.getElem_take]
                  simpa only [List.get_eq_getElem] using hst
              · have hlen_take : (L.take i.val).length = i.val := by
                  rw [List.length_take]; exact min_eq_left (le_of_lt i.isLt)
                simp only [hlen_take, hi0, ↓reduceDIte] at hi1 ⊢
                simpa [List.get_eq_getElem] using hi1
      -- Convert `hcyc : TransGen S_H u u` into `(u, b)` + `L`.
      have hdecomp : ∃ b, S_H u b ∧ Relation.ReflTransGen S_H b u := by
        cases hcyc using Relation.TransGen.head_induction_on with
        | single h => exact ⟨u, h, .refl⟩
        | head h h' _ => exact ⟨_, h, h'.to_reflTransGen⟩
      obtain ⟨b, hab, hbu⟩ := hdecomp
      have hlist : ∀ {s t : Fin n}, Relation.ReflTransGen S_H s t →
          ∃ L : List (Fin n),
            (∀ i : Fin L.length,
              S_H (if h : i.val = 0 then s else L.get ⟨i.val - 1, by omega⟩) (L.get i)) ∧
            (if h : L.length = 0 then s = t else L.get ⟨L.length - 1, by omega⟩ = t) := by
        intro s t hrt
        induction hrt with
        | refl => exact ⟨[], fun i => Fin.elim0 i, rfl⟩
        | @tail m c _ hmc ih =>
          obtain ⟨L, hsteps, hend⟩ := ih
          refine ⟨L ++ [c], fun i => ?_, ?_⟩
          · have hi : i.val < L.length + 1 := by simpa using i.isLt
            by_cases hlast : i.val = L.length
            · by_cases hL0 : L.length = 0
              · have hi0 : i.val = 0 := by omega
                simp only [hi0, ↓reduceDIte]
                simp only [hL0, ↓reduceDIte] at hend
                have hget : (L ++ [c]).get i = c := by
                  simp [List.get_eq_getElem, hlast]
                rw [hend, hget]; exact hmc
              · have hi0 : i.val ≠ 0 := by omega
                simp only [hi0, ↓reduceDIte]
                simp only [hL0, ↓reduceDIte] at hend
                have hget1 : (L ++ [c]).get ⟨i.val - 1, by omega⟩ =
                    L.get ⟨L.length - 1, by omega⟩ := by
                  simp only [List.get_eq_getElem, hlast]
                  exact List.getElem_append_left (by omega : L.length - 1 < L.length)
                have hget2 : (L ++ [c]).get i = c := by
                  simp [List.get_eq_getElem, hlast]
                rw [hget1, hend, hget2]; exact hmc
            · have hi_lt : i.val < L.length := by omega
              have hst := hsteps ⟨i.val, hi_lt⟩
              by_cases hi0 : i.val = 0
              · simp only [hi0, ↓reduceDIte] at hst ⊢
                have hget : (L ++ [c]).get i = L.get ⟨0, by omega⟩ := by
                  simp only [List.get_eq_getElem, hi0]
                  exact List.getElem_append_left (by omega : 0 < L.length)
                rw [hget]; exact hst
              · simp only [hi0, ↓reduceDIte] at hst ⊢
                have hget1 : (L ++ [c]).get ⟨i.val - 1, by omega⟩ =
                    L.get ⟨i.val - 1, by omega⟩ := by
                  simp only [List.get_eq_getElem]
                  exact List.getElem_append_left (by omega : i.val - 1 < L.length)
                have hget2 : (L ++ [c]).get i = L.get ⟨i.val, hi_lt⟩ := by
                  simp only [List.get_eq_getElem]
                  exact List.getElem_append_left hi_lt
                rw [hget1, hget2]; exact hst
          · simp only [List.length_append, List.length_singleton, Nat.add_eq_zero_iff,
              one_ne_zero, and_false, ↓reduceDIte]
            simp [List.get_eq_getElem]
      obtain ⟨L, hsteps, hend⟩ := hlist hbu
      exact hno_back L.length u b hab ⟨L, le_rfl, hsteps, hend⟩
  -- 2. `S_H ⊆ E_res`:
  have hsub : ∀ u v, S_H u v → E_res u v := fun u v h => ⟨h.1.1, h.1.2.1, h.1.2.2.2.1⟩
  -- 3. Connectivity equivalence:
  refine ⟨hRF, hsub, fun u v hu hv => ?_⟩
  rw [← weakConn_iff_exists_anc hRF]
  constructor
  · intro hrt
    have hM : Relation.ReflTransGen M_H u v := by
      clear hu hv
      induction hrt with
      | refl => exact .refl
      | tail _ hstep ih =>
        exact ih.trans (kruskalUndir_connects_edge _ _ _ le_rfl hstep.1 hstep.2.1 hstep.2.2)
    exact Relation.ReflTransGen.mono (fun a b hab => horient hab) _ _ hM
  · intro hrt
    exact Relation.ReflTransGen.mono (fun a b h => by
      rcases h with h1 | h2
      · exact hsub a b h1
      · have := hsub b a h2; exact ⟨this.2.1, this.1, hsym b a this.2.2⟩) _ _ hrt

end Kruskal

/-! ### 3. Re-rooting disjoint components of a rooted forest -/

section Reroot

variable {n : ℕ}

/-- Vertices lying on the spine from some old root to a chosen `NewRoot`. -/
@[expose] public def OnSpine (S₀ : Fin n → Fin n → Prop) (NewRoot : Fin n → Prop) (v : Fin n) :
    Prop :=
  ∃ w, NewRoot w ∧ Relation.ReflTransGen S₀ v w

/-- Re-rooted forest edges obtained by reversing every edge on a spine toward `NewRoot`. -/
@[expose] public def rerootEdges (S₀ : Fin n → Fin n → Prop) (NewRoot : Fin n → Prop)
    (u v : Fin n) : Prop :=
  (S₀ u v ∧ ¬ OnSpine S₀ NewRoot v) ∨ (S₀ v u ∧ OnSpine S₀ NewRoot u)

/-- `FO`-definable transitive closure of `rerootEdges S₀ NewRoot`. -/
@[expose] public def rerootTC (S₀ : Fin n → Fin n → Prop) (NewRoot : Fin n → Prop)
    (x y : Fin n) : Prop :=
  (¬ OnSpine S₀ NewRoot x ∧ Relation.ReflTransGen S₀ x y) ∨
  (OnSpine S₀ NewRoot x ∧
    ∃ p, OnSpine S₀ NewRoot p ∧ Relation.ReflTransGen S₀ p x ∧ Relation.ReflTransGen S₀ p y ∧
      ∀ q, OnSpine S₀ NewRoot q → Relation.ReflTransGen S₀ q y → Relation.ReflTransGen S₀ q p)

/-- Re-rooting specification: when `NewRoot` picks at most one vertex in each `S₀`-component,
`rerootEdges S₀ NewRoot` is a rooted forest with the same weak components, every `NewRoot` vertex
is a root of `rerootEdges`, and `rerootTC` is its exact reflexive-transitive closure. -/
public theorem rerootForest_spec {S₀ : Fin n → Fin n → Prop} {NewRoot : Fin n → Prop}
    (hS : IsRootedForest S₀)
    (huniq : ∀ w₁ w₂, NewRoot w₁ → NewRoot w₂ →
      (∃ r, Relation.ReflTransGen S₀ r w₁ ∧ Relation.ReflTransGen S₀ r w₂) → w₁ = w₂) :
    let S_rr := rerootEdges S₀ NewRoot
    IsRootedForest S_rr ∧
    (∀ w, NewRoot w → IsForestRoot S_rr w) ∧
    (∀ u v, SymRel S_rr u v ↔ SymRel S₀ u v) ∧
    (∀ x y, Relation.ReflTransGen S_rr x y ↔ rerootTC S₀ NewRoot x y) := by
  intro S_rr
  let P := OnSpine S₀ NewRoot
  -- Spine is upward-closed: `S₀ a b → P b → P a`.
  have hP_up : ∀ {a b}, S₀ a b → P b → P a := fun hab ⟨w, hw, hbw⟩ =>
    ⟨w, hw, Relation.ReflTransGen.head hab hbw⟩
  -- Uniqueness of the `NewRoot` reachable from any `x ∈ P`.
  have hP_uniq : ∀ {x w₁ w₂}, NewRoot w₁ → NewRoot w₂ →
      Relation.ReflTransGen S₀ x w₁ → Relation.ReflTransGen S₀ x w₂ → w₁ = w₂ := by
    intro x w₁ w₂ hw1 hw2 hx1 hx2
    exact huniq w₁ w₂ hw1 hw2 ⟨x, hx1, hx2⟩
  -- Leaving `P` is permanent: `¬ P u → S_rr u v → S₀ u v ∧ ¬ P v`.
  have hout : ∀ {u v}, ¬ P u → S_rr u v → S₀ u v ∧ ¬ P v := by
    intro u v hnu hrr
    rcases hrr with ⟨huv, hnv⟩ | ⟨hvu, hPu⟩
    · exact ⟨huv, hnv⟩
    · exact absurd hPu hnu
  -- 1. `IsRootedForest S_rr`:
  have hRF : IsRootedForest S_rr := by
    constructor
    · intro u₁ u₂ v h1 h2
      by_cases hPv : P v
      · rcases h1 with ⟨_, hnv⟩ | ⟨hvu1, hPu1⟩
        · exact absurd hPv hnv
        · rcases h2 with ⟨_, hnv⟩ | ⟨hvu2, hPu2⟩
          · exact absurd hPv hnv
          · obtain ⟨w₁, hw₁, hu1w⟩ := hPu1
            obtain ⟨w₂, hw₂, hu2w⟩ := hPu2
            have hw : w₁ = w₂ :=
              hP_uniq hw₁ hw₂ (Relation.ReflTransGen.head hvu1 hu1w)
                (Relation.ReflTransGen.head hvu2 hu2w)
            subst hw
            rcases ancestors_total hS.1 hu1w hu2w with h12 | h21
            · cases h12 with
              | refl => rfl
              | tail hmid hstep =>
                have hm_eq := hS.1 _ v u₂ hstep hvu2
                rw [hm_eq] at hmid
                exact False.elim (hS.2 v (Relation.TransGen.head' hvu1 hmid))
            · cases h21 with
              | refl => rfl
              | tail hmid hstep =>
                have hm_eq := hS.1 _ v u₁ hstep hvu1
                rw [hm_eq] at hmid
                exact False.elim (hS.2 v (Relation.TransGen.head' hvu2 hmid))
      · rcases h1 with ⟨hu1v, _⟩ | ⟨hvu1, hPu1⟩
        · rcases h2 with ⟨hu2v, _⟩ | ⟨hvu2, hPu2⟩
          · exact hS.1 u₁ u₂ v hu1v hu2v
          · exact absurd (hP_up hvu2 hPu2) hPv
        · exact absurd (hP_up hvu1 hPu1) hPv
    · intro u hcyc
      -- If `¬ P u`, every edge on the cycle stays outside `P`, giving a cycle in `S₀`.
      -- If `P u`, every edge on the cycle stays inside `P` (since once you leave `P`, you can
      -- never return to `P`), so every edge is reversed `S₀`, giving a cycle in `S₀`.
      have hstay_out : ∀ {a b}, ¬ P a → Relation.TransGen S_rr a b →
          ¬ P b ∧ Relation.TransGen S₀ a b := by
        intro a b hna h
        induction h with
        | single hstep =>
          have ⟨h1, h2⟩ := hout hna hstep
          exact ⟨h2, .single h1⟩
        | tail _ hstep ih =>
          have ⟨h1, h2⟩ := hout ih.1 hstep
          exact ⟨h2, ih.2.tail h1⟩
      by_cases hPu : P u
      · have hstay_in : ∀ {a b}, Relation.TransGen S_rr a b → P b → Relation.TransGen S₀ b a := by
          intro a b h hPb
          induction h with
          | @single c hstep =>
            rcases hstep with ⟨_, hnc⟩ | ⟨hca, _⟩
            · exact absurd hPb hnc
            · exact .single hca
          | @tail m c h_am h_mc ih =>
            rcases h_mc with ⟨_, hnc⟩ | ⟨hcm, hPm⟩
            · exact absurd hPb hnc
            · exact Relation.TransGen.head hcm (ih hPm)
        exact hS.2 u (hstay_in hcyc hPu)
      · exact hS.2 u (hstay_out hPu hcyc).2
  -- 2. Every `NewRoot` vertex is a root of `S_rr`:
  have hNR_root : ∀ w, NewRoot w → IsForestRoot S_rr w := by
    intro w hw u huw
    have hPw : P w := ⟨w, hw, .refl⟩
    rcases huw with ⟨_, hnw⟩ | ⟨hwu, hPu⟩
    · exact hnw hPw
    · obtain ⟨w', hw', huw'⟩ := hPu
      have heq : w' = w := hP_uniq hw' hw (Relation.ReflTransGen.head hwu huw') .refl
      subst heq
      exact hS.2 _ (Relation.TransGen.head' hwu huw')
  -- 3. `SymRel S_rr ↔ SymRel S₀`:
  have hsym_eq : ∀ u v, SymRel S_rr u v ↔ SymRel S₀ u v := by
    intro u v
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩))
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr h
      · exact Or.inl h
    · rintro (huv | hvu)
      · by_cases hPv : P v
        · exact Or.inr (Or.inr ⟨huv, hPv⟩)
        · exact Or.inl (Or.inl ⟨huv, hPv⟩)
      · by_cases hPu : P u
        · exact Or.inl (Or.inr ⟨hvu, hPu⟩)
        · exact Or.inr (Or.inl ⟨hvu, hPu⟩)
  -- 4. Exact transitive closure `rerootTC`:
  refine ⟨hRF, hNR_root, hsym_eq, fun x y => ?_⟩
  constructor
  · intro hxy
    by_cases hPx : P x
    · right
      refine ⟨hPx, ?_⟩
      induction hxy with
      | refl => exact ⟨x, hPx, .refl, .refl, fun q _ hqx => hqx⟩
      | @tail m c _ hmc ih =>
        obtain ⟨p, hPp, hpx, hpm, hmax⟩ := ih
        rcases hmc with ⟨hmc0, hnc⟩ | ⟨hcm0, hPm⟩
        · -- Untouched edge `S₀ m c` with `¬ P c`: `proj(c) = proj(m) = p`!
          refine ⟨p, hPp, hpx, hpm.tail hmc0, fun q hPq hqc => ?_⟩
          have hne : q ≠ c := fun heq => hnc (heq ▸ hPq)
          exact hmax q hPq (reflTransGen_of_tail_ne hS.1 hqc hne hmc0)
        · -- Reversed spine edge `S₀ c m` with `P m`: `p = m`, so `proj(c) = c` and `S₀^* c x`!
          have hmp : Relation.ReflTransGen S₀ m p := hmax m hPm .refl
          have hpm_eq : p = m := rootedForest_antisymm hS hpm hmp
          subst hpm_eq
          exact ⟨c, hP_up hcm0 hPm, Relation.ReflTransGen.head hcm0 hpx, .refl,
            fun q _ hqc => hqc⟩
    · left
      refine ⟨hPx, ?_⟩
      have hstay : ∀ {a b}, ¬ P a → Relation.ReflTransGen S_rr a b →
          ¬ P b ∧ Relation.ReflTransGen S₀ a b := by
        intro a b hna h
        induction h with
        | refl => exact ⟨hna, .refl⟩
        | tail _ hstep ih =>
          have ⟨h1, h2⟩ := hout ih.1 hstep
          exact ⟨h2, ih.2.tail h1⟩
      exact (hstay hPx hxy).2
  · rintro (⟨hPx, hxy⟩ | ⟨hPx, p, hPp, hpx, hpy, hmax⟩)
    · -- `¬ P x` and `S₀^* x y`: every vertex on `x ↝ y` is outside `P`!
      have hgo : ∀ {a b}, ¬ P a → Relation.ReflTransGen S₀ a b →
          ¬ P b ∧ Relation.ReflTransGen S_rr a b := by
        intro a b hna h
        induction h with
        | refl => exact ⟨hna, .refl⟩
        | @tail m c _ hmc ih =>
          have hnc : ¬ P c := fun hPc => ih.1 (hP_up hmc hPc)
          exact ⟨hnc, ih.2.tail (Or.inl ⟨hmc, hnc⟩)⟩
      exact (hgo hPx hxy).2
    · -- `x ↝ p` along reversed spine, then `p ↝ y` along untouched edges!
      have hspine : ∀ {a b}, P b → Relation.ReflTransGen S₀ a b →
          Relation.ReflTransGen S_rr b a := by
        intro a b hPb h
        induction h with
        | refl => exact .refl
        | @tail m c _ hmc ih =>
          have hPm : P m := hP_up hmc hPb
          exact Relation.ReflTransGen.head (Or.inr ⟨hmc, hPb⟩) (ih hPm)
      have hside : ∀ {b}, Relation.ReflTransGen S₀ p b →
          (∀ q, P q → Relation.ReflTransGen S₀ q b → Relation.ReflTransGen S₀ q p) →
          Relation.ReflTransGen S_rr p b := by
        intro b hpb hmb
        induction hpb with
        | refl => exact .refl
        | @tail m c hpm hmc ih =>
          have hnc : ¬ P c := by
            intro hPc
            have hcp : Relation.ReflTransGen S₀ c p := hmb c hPc .refl
            have hcyc : Relation.TransGen S₀ p p :=
              Relation.TransGen.trans_left (Relation.TransGen.tail' hpm hmc) hcp
            exact hS.2 p hcyc
          have hmb_m : ∀ q, P q → Relation.ReflTransGen S₀ q m → Relation.ReflTransGen S₀ q p :=
            fun q hPq hqm => hmb q hPq (hqm.tail hmc)
          exact (ih hmb_m).tail (Or.inl ⟨hmc, hnc⟩)
      exact (hspine hPx hpx).trans (hside hpy hmax)

end Reroot

/-! ### 4. Merging forest components along a rooted forest `S_H` on roots -/

section Merge

variable {n : ℕ}

/-- Merged directed spanning forest edges: re-rooted intra-component edges plus chosen bridge edges
for each `(r₁, r₂) ∈ S_H`. -/
@[expose] public def mergeEdges (S₀ S_H : Fin n → Fin n → Prop)
    (Chosen : Fin n → Fin n → Fin n → Fin n → Prop) (u v : Fin n) : Prop :=
  let NewRoot : Fin n → Prop := fun v' => ∃ r₁ r₂ u', S_H r₁ r₂ ∧ Chosen r₁ r₂ u' v'
  rerootEdges S₀ NewRoot u v ∨ ∃ r₁ r₂, S_H r₁ r₂ ∧ Chosen r₁ r₂ u v

/-- `FO`-definable transitive closure of `mergeEdges`. -/
@[expose] public def mergeTC (S₀ S_H : Fin n → Fin n → Prop)
    (Chosen : Fin n → Fin n → Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  let NewRoot : Fin n → Prop := fun v' => ∃ r₁ r₂ u', S_H r₁ r₂ ∧ Chosen r₁ r₂ u' v'
  rerootTC S₀ NewRoot x y ∨
  ∃ r₁ r₂ u' v' r_y,
    IsForestRoot S₀ r₁ ∧ Relation.ReflTransGen S₀ r₁ x ∧
    S_H r₁ r₂ ∧ Chosen r₁ r₂ u' v' ∧
    rerootTC S₀ NewRoot x u' ∧
    IsForestRoot S₀ r_y ∧ Relation.ReflTransGen S₀ r_y y ∧
    Relation.ReflTransGen S_H r₂ r_y

/-- Merging components of a rooted forest `S₀` along a rooted forest `S_H` on `S₀`-roots via
unique chosen bridges yields a rooted forest with exact transitive closure `mergeTC`. -/
public theorem mergeForest_spec {S₀ S_H : Fin n → Fin n → Prop}
    {Chosen : Fin n → Fin n → Fin n → Fin n → Prop}
    (hS₀ : IsRootedForest S₀) (hSH : IsRootedForest S_H)
    (hSH_roots : ∀ r₁ r₂, S_H r₁ r₂ → IsForestRoot S₀ r₁ ∧ IsForestRoot S₀ r₂)
    (hCh_ex : ∀ r₁ r₂, S_H r₁ r₂ → ∃ u' v', Chosen r₁ r₂ u' v')
    (hCh_dom : ∀ r₁ r₂ u' v', S_H r₁ r₂ → Chosen r₁ r₂ u' v' →
      Relation.ReflTransGen S₀ r₁ u' ∧ Relation.ReflTransGen S₀ r₂ v')
    (hCh_uniq : ∀ r₁ r₂ u₁ v₁ u₂ v₂, S_H r₁ r₂ → Chosen r₁ r₂ u₁ v₁ → Chosen r₁ r₂ u₂ v₂ →
      u₁ = u₂ ∧ v₁ = v₂) :
    let S_new := mergeEdges S₀ S_H Chosen
    IsRootedForest S_new ∧
    (∀ x y, Relation.ReflTransGen S_new x y ↔ mergeTC S₀ S_H Chosen x y) ∧
    (∀ x y, (∃ r, Relation.ReflTransGen S_new r x ∧ Relation.ReflTransGen S_new r y) ↔
      ∃ rx ry, IsForestRoot S₀ rx ∧ Relation.ReflTransGen S₀ rx x ∧
        IsForestRoot S₀ ry ∧ Relation.ReflTransGen S₀ ry y ∧
        ∃ r, Relation.ReflTransGen S_H r rx ∧ Relation.ReflTransGen S_H r ry) := by
  intro S_new
  let NewRoot : Fin n → Prop := fun v' => ∃ r₁ r₂ u', S_H r₁ r₂ ∧ Chosen r₁ r₂ u' v'
  let S_rr := rerootEdges S₀ NewRoot
  -- Check `NewRoot` selects at most one vertex per `S₀`-component.
  have hNR_uniq : ∀ w₁ w₂, NewRoot w₁ → NewRoot w₂ →
      (∃ r, Relation.ReflTransGen S₀ r w₁ ∧ Relation.ReflTransGen S₀ r w₂) → w₁ = w₂ := by
    rintro w₁ w₂ ⟨r₁, r₂, u₁, hSH1, hC1⟩ ⟨r₁', r₂', u₂, hSH2, hC2⟩ ⟨r, hr1, hr2⟩
    have hdom1 := hCh_dom r₁ r₂ u₁ w₁ hSH1 hC1
    have hdom2 := hCh_dom r₁' r₂' u₂ w₂ hSH2 hC2
    obtain ⟨r₀, ⟨hr₀, hr₀w1⟩, huniq_r1⟩ := exists_unique_root hS₀ w₁
    obtain ⟨r₀', ⟨hr₀', hr₀'w2⟩, huniq_r2⟩ := exists_unique_root hS₀ w₂
    have hr2_eq : r₂ = r₀ := huniq_r1 r₂ ⟨(hSH_roots _ _ hSH1).2, hdom1.2⟩
    have hr2'_eq : r₂' = r₀' := huniq_r2 r₂' ⟨(hSH_roots _ _ hSH2).2, hdom2.2⟩
    -- `w₁` and `w₂` share ancestor `r`, hence share the same `S₀`-root!
    obtain ⟨rr, ⟨hrr, hrr_r⟩, _⟩ := exists_unique_root hS₀ r
    have h1 : rr = r₀ := huniq_r1 rr ⟨hrr, hrr_r.trans hr1⟩
    have h2 : rr = r₀' := huniq_r2 rr ⟨hrr, hrr_r.trans hr2⟩
    have hr2_eq' : r₂ = r₂' := by rw [hr2_eq, hr2'_eq, ← h1, ← h2]
    subst hr2_eq'
    have hr1_eq : r₁ = r₁' := hSH.1 r₁ r₁' r₂ hSH1 hSH2
    subst hr1_eq
    exact (hCh_uniq r₁ r₂ u₁ w₁ u₂ w₂ hSH1 hC1 hC2).2
  obtain ⟨hrr_RF, hNR_root, hrr_sym, hrr_TC⟩ := rerootForest_spec hS₀ hNR_uniq
  -- Every vertex `x` has a unique `S₀`-root; `S_rr` preserves it, bridges advance along `S_H`.
  have hroot_Srr : ∀ {a b r}, IsForestRoot S₀ r → Relation.ReflTransGen S₀ r a →
      S_rr a b → Relation.ReflTransGen S₀ r b := by
    intro a b r hr hra hab
    have hsym := (hrr_sym a b).mp (Or.inl hab)
    have hwk : Relation.ReflTransGen (SymRel S₀) a b := .single hsym
    obtain ⟨c, hca, hcb⟩ := (weakConn_iff_exists_anc hS₀ a b).mp hwk
    obtain ⟨r', ⟨hr', hr'c⟩, _⟩ := exists_unique_root hS₀ c
    have hrr' : r' = r :=
      (exists_unique_root hS₀ a).unique ⟨hr', hr'c.trans hca⟩ ⟨hr, hra⟩
    rw [← hrr']
    exact hr'c.trans hcb
  have hroot_Srr_star : ∀ {a b r}, IsForestRoot S₀ r → Relation.ReflTransGen S₀ r a →
      Relation.ReflTransGen S_rr a b → Relation.ReflTransGen S₀ r b := by
    intro a b r hr hra h
    induction h with
    | refl => exact hra
    | tail _ hstep ih => exact hroot_Srr hr ih hstep
  -- Key property: if `NewRoot v'` holds with `S₀`-root `r₂`, then `v'` reaches EVERY vertex in
  -- `r₂`'s `S₀`-component via `S_rr`!
  have hNR_reaches_all : ∀ {r₂ v' y : Fin n},
      IsForestRoot S₀ r₂ → NewRoot v' →
      Relation.ReflTransGen S₀ r₂ v' → Relation.ReflTransGen S₀ r₂ y →
      Relation.ReflTransGen S_rr v' y := by
    intro r₂ v' y hr₂ hNR hrv hry
    have hwk0 : Relation.ReflTransGen (SymRel S₀) v' y :=
      (weakConn_iff_exists_anc hS₀ v' y).mpr ⟨r₂, hrv, hry⟩
    have hwk_rr : Relation.ReflTransGen (SymRel S_rr) v' y :=
      Relation.ReflTransGen.mono (fun a b h => (hrr_sym a b).mpr h) _ _ hwk0
    obtain ⟨a, hav, hay⟩ := (weakConn_iff_exists_anc hrr_RF v' y).mp hwk_rr
    cases hav with
    | refl => exact hay
    | tail _ hstep => exact False.elim (hNR_root v' hNR _ hstep)
  -- 1. `IsRootedForest S_new`:
  have hRF_new : IsRootedForest S_new := by
    constructor
    · intro u₁ u₂ v h1 h2
      rcases h1 with hrr1 | ⟨r₁, r₂, hSH1, hC1⟩
      · rcases h2 with hrr2 | ⟨r₁', r₂', hSH2, hC2⟩
        · exact hrr_RF.1 u₁ u₂ v hrr1 hrr2
        · exact False.elim (hNR_root v ⟨r₁', r₂', u₂, hSH2, hC2⟩ u₁ hrr1)
      · rcases h2 with hrr2 | ⟨r₁', r₂', hSH2, hC2⟩
        · exact False.elim (hNR_root v ⟨r₁, r₂, u₁, hSH1, hC1⟩ u₂ hrr2)
        · have hd1 := hCh_dom r₁ r₂ u₁ v hSH1 hC1
          have hd2 := hCh_dom r₁' r₂' u₂ v hSH2 hC2
          have hr2 : r₂ = r₂' :=
            (exists_unique_root hS₀ v).unique ⟨(hSH_roots _ _ hSH1).2, hd1.2⟩
              ⟨(hSH_roots _ _ hSH2).2, hd2.2⟩
          subst hr2
          have hr1 : r₁ = r₁' := hSH.1 r₁ r₁' r₂ hSH1 hSH2
          subst hr1
          exact (hCh_uniq r₁ r₂ u₁ v u₂ v hSH1 hC1 hC2).1
    · -- Acyclicity of `S_new`: lift `TransGen S_new` to `ReflTransGen S_H` on `S₀`-roots,
      -- strict (`TransGen S_H`) whenever at least one bridge is used.
      intro u hcyc
      have hproj : ∀ {a b : Fin n}, Relation.TransGen S_new a b →
          ∀ {ra rb : Fin n}, IsForestRoot S₀ ra → Relation.ReflTransGen S₀ ra a →
            IsForestRoot S₀ rb → Relation.ReflTransGen S₀ rb b →
            Relation.TransGen S_H ra rb ∨ (ra = rb ∧ Relation.TransGen S_rr a b) := by
        intro a b h
        induction h with
        | @single c hstep =>
          intro ra rc hra h_ra hrc h_rc
          rcases hstep with hrr | ⟨r₁, r₂, hSH1, hC1⟩
          · have h_rac := hroot_Srr hra h_ra hrr
            have heq : ra = rc := (exists_unique_root hS₀ c).unique ⟨hra, h_rac⟩ ⟨hrc, h_rc⟩
            exact Or.inr ⟨heq, .single hrr⟩
          · have hd := hCh_dom r₁ r₂ a c hSH1 hC1
            have h1 : ra = r₁ :=
              (exists_unique_root hS₀ a).unique ⟨hra, h_ra⟩ ⟨(hSH_roots _ _ hSH1).1, hd.1⟩
            have h2 : rc = r₂ :=
              (exists_unique_root hS₀ c).unique ⟨hrc, h_rc⟩ ⟨(hSH_roots _ _ hSH1).2, hd.2⟩
            rw [h1, h2]
            exact Or.inl (.single hSH1)
        | @tail m c _ hmc ih =>
          intro ra rc hra h_ra hrc h_rc
          obtain ⟨rm, ⟨hrm, h_rm⟩, _⟩ := exists_unique_root hS₀ m
          rcases ih hra h_ra hrm h_rm with htrH | ⟨rfl, htrRR⟩
          · rcases hmc with hrr | ⟨r₁, r₂, hSH1, hC1⟩
            · have h_rmc := hroot_Srr hrm h_rm hrr
              have heq : rm = rc := (exists_unique_root hS₀ c).unique ⟨hrm, h_rmc⟩ ⟨hrc, h_rc⟩
              rw [← heq]; exact Or.inl htrH
            · have hd := hCh_dom r₁ r₂ m c hSH1 hC1
              have h1 : rm = r₁ :=
                (exists_unique_root hS₀ m).unique ⟨hrm, h_rm⟩ ⟨(hSH_roots _ _ hSH1).1, hd.1⟩
              have h2 : rc = r₂ :=
                (exists_unique_root hS₀ c).unique ⟨hrc, h_rc⟩ ⟨(hSH_roots _ _ hSH1).2, hd.2⟩
              rw [h2]; exact Or.inl (htrH.tail (h1 ▸ hSH1))
          · rcases hmc with hrr | ⟨r₁, r₂, hSH1, hC1⟩
            · have h_rac := hroot_Srr hra h_rm hrr
              have heq : ra = rc := (exists_unique_root hS₀ c).unique ⟨hra, h_rac⟩ ⟨hrc, h_rc⟩
              exact Or.inr ⟨heq, htrRR.tail hrr⟩
            · have hd := hCh_dom r₁ r₂ m c hSH1 hC1
              have h1 : ra = r₁ :=
                (exists_unique_root hS₀ m).unique ⟨hra, h_rm⟩ ⟨(hSH_roots _ _ hSH1).1, hd.1⟩
              have h2 : rc = r₂ :=
                (exists_unique_root hS₀ c).unique ⟨hrc, h_rc⟩ ⟨(hSH_roots _ _ hSH1).2, hd.2⟩
              rw [h1, h2]; exact Or.inl (.single hSH1)
      obtain ⟨ru, ⟨hru, h_ru⟩, _⟩ := exists_unique_root hS₀ u
      rcases hproj hcyc hru h_ru hru h_ru with htrH | ⟨_, htrRR⟩
      · exact hSH.2 ru htrH
      · exact hrr_RF.2 u htrRR
  -- 2. Exact transitive closure `mergeTC`:
  have hTC_new : ∀ x y, Relation.ReflTransGen S_new x y ↔ mergeTC S₀ S_H Chosen x y := by
    intro x y
    constructor
    · intro hxy
      induction hxy with
      | refl => exact Or.inl ((hrr_TC x x).mp .refl)
      | @tail m c _ hmc ih =>
        rcases ih with hrr_xm | ⟨r₁, r₂, u', v', rm, hr₁, hr₁x, hSH1, hC1, hxu', hrm, hrm_m, hr2m⟩
        · rcases hmc with hrr_mc | ⟨r₁, r₂, hSH1, hC1⟩
          · exact Or.inl ((hrr_TC x c).mp (((hrr_TC x m).mpr hrr_xm).tail hrr_mc))
          · have hd := hCh_dom r₁ r₂ m c hSH1 hC1
            have hr₁x : Relation.ReflTransGen S₀ r₁ x := by
              have hwk : Relation.ReflTransGen (SymRel S₀) x m :=
                Relation.ReflTransGen.mono (fun a b h => (hrr_sym a b).mp (Or.inl h)) _ _
                  ((hrr_TC x m).mpr hrr_xm)
              obtain ⟨a, hax, ham⟩ := (weakConn_iff_exists_anc hS₀ x m).mp hwk
              obtain ⟨r₀, ⟨hr₀, hr₀a⟩, _⟩ := exists_unique_root hS₀ a
              have hr0_eq : r₀ = r₁ :=
                (exists_unique_root hS₀ m).unique ⟨hr₀, hr₀a.trans ham⟩
                  ⟨(hSH_roots _ _ hSH1).1, hd.1⟩
              rw [← hr0_eq]; exact hr₀a.trans hax
            exact Or.inr ⟨r₁, r₂, m, c, r₂, (hSH_roots _ _ hSH1).1, hr₁x, hSH1, hC1, hrr_xm,
              (hSH_roots _ _ hSH1).2, hd.2, .refl⟩
        · rcases hmc with hrr_mc | ⟨ra, rb, hSHab, hCab⟩
          · exact Or.inr ⟨r₁, r₂, u', v', rm, hr₁, hr₁x, hSH1, hC1, hxu',
              hrm, hroot_Srr hrm hrm_m hrr_mc, hr2m⟩
          · have hd := hCh_dom ra rb m c hSHab hCab
            have hrm_eq : rm = ra :=
              (exists_unique_root hS₀ m).unique ⟨hrm, hrm_m⟩ ⟨(hSH_roots _ _ hSHab).1, hd.1⟩
            subst hrm_eq
            exact Or.inr ⟨r₁, r₂, u', v', rb, hr₁, hr₁x, hSH1, hC1, hxu',
              (hSH_roots _ _ hSHab).2, hd.2, hr2m.tail hSHab⟩
    · rintro (hrr_xy | ⟨r₁, r₂, u', v', ry, hr₁, _, hSH1, hC1, hxu', hry, hry_y, hr2y⟩)
      · exact Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ ((hrr_TC x y).mpr hrr_xy)
      · have h1 : Relation.ReflTransGen S_new x u' :=
          Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ ((hrr_TC x u').mpr hxu')
        have h2 : S_new u' v' := Or.inr ⟨r₁, r₂, hSH1, hC1⟩
        -- Climb along `hr2y : ReflTransGen S_H r₂ ry`, staying at the new root of each component!
        have hclimb : ∀ {r_cur : Fin n}, Relation.ReflTransGen S_H r₂ r_cur →
            ∀ {w : Fin n}, IsForestRoot S₀ r_cur → Relation.ReflTransGen S₀ r_cur w →
              Relation.ReflTransGen S_new v' w := by
          intro r_cur hwalk
          induction hwalk with
          | refl =>
            intro w hr₂ hw
            have hd := hCh_dom r₁ r₂ u' v' hSH1 hC1
            exact Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _
              (hNR_reaches_all hr₂ ⟨r₁, r₂, u', hSH1, hC1⟩ hd.2 hw)
          | @tail ra rb _ hSHab ih =>
            intro w hrb hrbw
            obtain ⟨ua, vb, hCab⟩ := hCh_ex ra rb hSHab
            have hd := hCh_dom ra rb ua vb hSHab hCab
            have h_v'_ua := ih (hSH_roots _ _ hSHab).1 hd.1
            have h_ua_vb : S_new ua vb := Or.inr ⟨ra, rb, hSHab, hCab⟩
            have h_vb_w : Relation.ReflTransGen S_new vb w :=
              Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _
                (hNR_reaches_all hrb ⟨ra, rb, ua, hSHab, hCab⟩ hd.2 hrbw)
            exact (h_v'_ua.tail h_ua_vb).trans h_vb_w
        exact (h1.tail h2).trans (hclimb hr2y hry hry_y)
  -- 3. Same-component characterization:
  refine ⟨hRF_new, hTC_new, fun x y => ?_⟩
  constructor
  · rintro ⟨r, hrx, hry⟩
    obtain ⟨rx, ⟨hrx0, hrx_x⟩, _⟩ := exists_unique_root hS₀ x
    obtain ⟨ry, ⟨hry0, hry_y⟩, _⟩ := exists_unique_root hS₀ y
    obtain ⟨rr, ⟨hrr0, hrr_r⟩, _⟩ := exists_unique_root hS₀ r
    have hlift_root : ∀ {a b ra rb : Fin n},
        Relation.ReflTransGen S_new a b →
        IsForestRoot S₀ ra → Relation.ReflTransGen S₀ ra a →
        IsForestRoot S₀ rb → Relation.ReflTransGen S₀ rb b →
        Relation.ReflTransGen S_H ra rb := by
      intro a b ra rb hab hra h_ra hrb h_rb
      rcases (hTC_new a b).mp hab with
        hrr_ab | ⟨r₁, r₂, u', v', r_b', hr₁, hr₁a, hSH1, _, _, hrb', hrb'b, hr2b'⟩
      · have h_rab := hroot_Srr_star hra h_ra ((hrr_TC a b).mpr hrr_ab)
        have heq : ra = rb := (exists_unique_root hS₀ b).unique ⟨hra, h_rab⟩ ⟨hrb, h_rb⟩
        rw [heq]
      · have h1 : ra = r₁ := (exists_unique_root hS₀ a).unique ⟨hra, h_ra⟩ ⟨hr₁, hr₁a⟩
        have h2 : rb = r_b' := (exists_unique_root hS₀ b).unique ⟨hrb, h_rb⟩ ⟨hrb', hrb'b⟩
        rw [h1, h2]
        exact Relation.ReflTransGen.head hSH1 hr2b'
    exact ⟨rx, ry, hrx0, hrx_x, hry0, hry_y, rr,
      hlift_root hrx hrr0 hrr_r hrx0 hrx_x, hlift_root hry hrr0 hrr_r hry0 hry_y⟩
  · rintro ⟨rx, ry, hrx0, hrx_x, hry0, hry_y, r, hrrx, hrry⟩
    -- Take the unique `S_new`-root (or simply the `S_rr`-root `v_r` of `r`'s component!).
    -- Wait: in `r`'s `S₀`-component, let `v_r` be the unique `S_rr`-root of `r`!
    obtain ⟨v_r, ⟨hv_r_root, hv_r_r⟩, _⟩ := exists_unique_root hrr_RF r
    -- `v_r` reaches EVERY vertex in `r`'s `S₀`-component via `S_rr`!
    have hvr_all : ∀ w, Relation.ReflTransGen S₀ r w → Relation.ReflTransGen S_rr v_r w := by
      intro w hrw
      have hwk0 : Relation.ReflTransGen (SymRel S₀) r w :=
        (weakConn_iff_exists_anc hS₀ r w).mpr ⟨r, .refl, hrw⟩
      have hwk_rr : Relation.ReflTransGen (SymRel S_rr) r w :=
        Relation.ReflTransGen.mono (fun a b h => (hrr_sym a b).mpr h) _ _ hwk0
      obtain ⟨a, har, haw⟩ := (weakConn_iff_exists_anc hrr_RF r w).mp hwk_rr
      rcases ancestors_total hrr_RF.1 hv_r_r har with h1 | h2
      · exact h1.trans haw
      · cases h2 with
        | refl => exact haw
        | tail _ hstep => exact False.elim (hv_r_root _ hstep)
    -- Now `v_r` reaches every vertex in any component `r_cur` with `ReflTransGen S_H r r_cur`!
    have hreach_comp : ∀ {r_cur w : Fin n},
        Relation.ReflTransGen S_H r r_cur →
        IsForestRoot S₀ r_cur → Relation.ReflTransGen S₀ r_cur w →
        Relation.ReflTransGen S_new v_r w := by
      intro r_cur w hwalk
      induction hwalk generalizing w with
      | refl =>
        intro _ hrw
        exact Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ (hvr_all w hrw)
      | @tail ra rb _ hSHab ih =>
        intro hrb hrbw
        obtain ⟨ua, vb, hCab⟩ := hCh_ex ra rb hSHab
        have hd := hCh_dom ra rb ua vb hSHab hCab
        have h1 := ih (hSH_roots _ _ hSHab).1 hd.1
        have h2 : S_new ua vb := Or.inr ⟨ra, rb, hSHab, hCab⟩
        have h3 : Relation.ReflTransGen S_new vb w :=
          Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _
            (hNR_reaches_all hrb ⟨ra, rb, ua, hSHab, hCab⟩ hd.2 hrbw)
        exact (h1.tail h2).trans h3
    exact ⟨v_r, hreach_comp hrrx hrx0 hrx_x, hreach_comp hrry hry0 hry_y⟩

end Merge

end CslibFrontier.Combinatorics.Graph
