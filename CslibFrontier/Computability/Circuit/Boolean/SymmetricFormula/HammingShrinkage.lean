module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis

/-!
# Hamming-Weight Subspace Shrinkage over Finite Prime Fields

Orthogonal complements, minimum dual Hamming weight `muSubspace V W = min_{v ∈ V^⊥ \ W^⊥} |v|`,
and a greedy minimum-weight shrinkage theorem for linear subspaces of `Fin k → ZMod p`: given
`U ≤ H < W` with `dim W = dim H + 1`, there exists `T > U` with `dim T = dim U + 1`, `H ⊔ T = W`,
and `muSubspace H W ≤ (dim H - dim U + 1) * muSubspace U T`.

## Main definitions

* `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.dotProd`: standard bilinear dot
  product on `Fin k → ZMod p`.
* `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.hammingSupp`,
  `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.hammingWeight`: coordinate support
  and Hamming weight of a vector in `Fin k → ZMod p`.
* `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.orthoComp`: orthogonal complement
  `V^⊥` of a `ZMod p`-subspace `V ≤ (Fin k → ZMod p)`.
* `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.muSubspace`: minimum Hamming
  weight of a vector in `V^⊥ \ W^⊥`.

## Main results

* `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.finrank_add_finrank_orthoComp`,
  `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.orthoComp_orthoComp`:
  dimension-complementarity and double-orthogonal identities over `ZMod p` for prime `p`.
* `CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula.subspace_hamming_shrinkage`:
  greedy minimum-weight shrinkage bound relating `muSubspace H W` to `muSubspace U T`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula

section FiniteFieldSubspaces

variable {p k : ℕ}

/-- Standard dot product on `Fin k → ZMod p`. -/
def dotProd (x y : Fin k → ZMod p) : ZMod p :=
  ∑ i : Fin k, x i * y i

theorem dotProd_eq_sum (x y : Fin k → ZMod p) :
    dotProd x y = ∑ i : Fin k, x i * y i := by
  dsimp [dotProd]

theorem dotProd_single_left (i : Fin k) (c : ZMod p) (x : Fin k → ZMod p) :
    dotProd (Pi.single i c) x = c * x i := by
  simp [dotProd, Pi.single_apply]

theorem dotProd_comm (x y : Fin k → ZMod p) : dotProd x y = dotProd y x := by
  simp only [dotProd, mul_comm]

theorem dotProd_add_left (x y z : Fin k → ZMod p) :
    dotProd (x + y) z = dotProd x z + dotProd y z := by
  simp only [dotProd, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dotProd_add_right (x y z : Fin k → ZMod p) :
    dotProd x (y + z) = dotProd x y + dotProd x z := by
  simp only [dotProd, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dotProd_smul_left (c : ZMod p) (x y : Fin k → ZMod p) :
    dotProd (c • x) y = c * dotProd x y := by
  simp only [dotProd, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem dotProd_smul_right (c : ZMod p) (x y : Fin k → ZMod p) :
    dotProd x (c • y) = c * dotProd x y := by
  rw [dotProd_comm, dotProd_smul_left, dotProd_comm]

/-- Support `Supp(x) = { i ∈ Fin k | x i ≠ 0 }` of `x : Fin k → ZMod p`. -/
def hammingSupp (x : Fin k → ZMod p) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ x i ≠ 0

/-- Hamming weight `|x| = |Supp(x)|` of `x : Fin k → ZMod p`. -/
def hammingWeight (x : Fin k → ZMod p) : ℕ :=
  (hammingSupp x).card

theorem hammingWeight_eq_card_hammingSupp (x : Fin k → ZMod p) :
    hammingWeight x = (hammingSupp x).card := by
  dsimp [hammingWeight]

theorem mem_hammingSupp {x : Fin k → ZMod p} {i : Fin k} :
    i ∈ hammingSupp x ↔ x i ≠ 0 := by
  simp [hammingSupp]

theorem hammingWeight_zero : hammingWeight (0 : Fin k → ZMod p) = 0 := by
  simp [hammingWeight, hammingSupp]

theorem hammingWeight_le (x : Fin k → ZMod p) : hammingWeight x ≤ k := by
  calc
    hammingWeight x ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
    _ = k := Fintype.card_fin k

theorem hammingWeight_pos_iff {x : Fin k → ZMod p} : 0 < hammingWeight x ↔ x ≠ 0 := by
  simp only [hammingWeight, Finset.card_pos, Finset.Nonempty, mem_hammingSupp]
  constructor
  · rintro ⟨i, hi⟩ h0
    exact hi (congrFun h0 i)
  · intro hne
    by_contra hall
    push Not at hall
    exact hne (funext hall)

theorem hammingWeight_smul [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0) (x : Fin k → ZMod p) :
    hammingWeight (c • x) = hammingWeight x := by
  simp only [hammingWeight]
  congr 1
  ext i
  simp [mem_hammingSupp, mul_eq_zero, hc]

theorem hammingWeight_smul_le [Fact p.Prime] (c : ZMod p) (x : Fin k → ZMod p) :
    hammingWeight (c • x) ≤ hammingWeight x := by
  by_cases hc : c = 0
  · subst hc; simp [hammingWeight_zero]
  · exact (hammingWeight_smul hc x).le

theorem hammingWeight_add_le (x y : Fin k → ZMod p) :
    hammingWeight (x + y) ≤ hammingWeight x + hammingWeight y := by
  have hsub : hammingSupp (x + y) ⊆ hammingSupp x ∪ hammingSupp y := by
    intro i hi
    rw [Finset.mem_union, mem_hammingSupp, mem_hammingSupp]
    rw [mem_hammingSupp, Pi.add_apply] at hi
    by_contra h
    push Not at h
    exact hi (by simp [h.1, h.2])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem hammingWeight_sum_le {ι : Type*} (s : Finset ι) (f : ι → (Fin k → ZMod p)) :
    hammingWeight (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hammingWeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hammingWeight_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hammingWeight_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Orthogonal complement `V^⊥ = { x | ∀ v ∈ V, dotProd v x = 0 }` in `Fin k → ZMod p`. -/
def orthoComp (V : Submodule (ZMod p) (Fin k → ZMod p)) :
    Submodule (ZMod p) (Fin k → ZMod p) where
  carrier := { x | ∀ v ∈ V, dotProd v x = 0 }
  add_mem' {x y} hx hy v hv := by rw [dotProd_add_right, hx v hv, hy v hv, add_zero]
  zero_mem' v _ := by simp [dotProd]
  smul_mem' c {x} hx v hv := by rw [dotProd_smul_right, hx v hv, mul_zero]

@[simp]
theorem mem_orthoComp {V : Submodule (ZMod p) (Fin k → ZMod p)} {x : Fin k → ZMod p} :
    x ∈ orthoComp V ↔ ∀ v ∈ V, dotProd v x = 0 := Iff.rfl

theorem orthoComp_anti {V W : Submodule (ZMod p) (Fin k → ZMod p)} (h : V ≤ W) :
    orthoComp W ≤ orthoComp V :=
  fun _ hx v hv ↦ hx v (h hv)

theorem le_orthoComp_orthoComp (V : Submodule (ZMod p) (Fin k → ZMod p)) :
    V ≤ orthoComp (orthoComp V) :=
  fun v hv x hx ↦ by rw [dotProd_comm]; exact hx v hv

variable [Fact p.Prime]

theorem finrank_add_finrank_orthoComp (V : Submodule (ZMod p) (Fin k → ZMod p)) :
    Module.finrank (ZMod p) V + Module.finrank (ZMod p) (orthoComp V) = k := by
  let Φ : (Fin k → ZMod p) →ₗ[ZMod p] Module.Dual (ZMod p) V :=
    { toFun := fun x ↦
        { toFun := fun v ↦ dotProd v.1 x
          map_add' := fun v₁ v₂ ↦ dotProd_add_left v₁.1 v₂.1 x
          map_smul' := fun c v ↦ by simp [dotProd_smul_left] }
      map_add' := fun x y ↦ by ext v; exact dotProd_add_right v.1 x y
      map_smul' := fun c x ↦ by ext v; simp [dotProd_smul_right] }
  have hker : LinearMap.ker Φ = orthoComp V := by
    ext x
    simp only [LinearMap.mem_ker, mem_orthoComp, LinearMap.ext_iff, LinearMap.zero_apply,
      Subtype.forall]
    rfl
  let Ψ : (Fin k → ZMod p) →ₗ[ZMod p] Module.Dual (ZMod p) (Fin k → ZMod p) :=
    { toFun := fun x ↦
        { toFun := fun v ↦ dotProd v x
          map_add' := fun v₁ v₂ ↦ dotProd_add_left v₁ v₂ x
          map_smul' := fun c v ↦ by simp [dotProd_smul_left] }
      map_add' := fun x y ↦ LinearMap.ext fun v ↦ dotProd_add_right v x y
      map_smul' := fun c x ↦ LinearMap.ext fun v ↦ by simp [dotProd_smul_right] }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    funext i
    have hi := congrArg (fun f : Module.Dual (ZMod p) (Fin k → ZMod p) ↦ f (Pi.single i 1)) hx
    have hdot : dotProd (Pi.single i (1 : ZMod p)) x = x i := by
      simp [dotProd, Pi.single_apply]
    simpa [Ψ, hdot] using hi
  have hΨ_surj : Function.Surjective Ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Ψ)
      (Subspace.dual_finrank_eq (K := ZMod p) (V := Fin k → ZMod p)).symm).mp hΨ_inj
  have hΦ_surj : Function.Surjective Φ := by
    intro f
    rcases Submodule.exists_isCompl V with ⟨W, hW⟩
    let extF : Module.Dual (ZMod p) (Fin k → ZMod p) :=
      f.comp (Submodule.projectionOnto V W hW)
    rcases hΨ_surj extF with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    ext v
    have hv := congrArg (fun g : Module.Dual (ZMod p) (Fin k → ZMod p) ↦ g v.1) hx
    have hproj : Submodule.projectionOnto V W hW v.1 = v :=
      Submodule.projectionOnto_apply_left hW v
    simpa [Φ, Ψ, extF, hproj] using hv
  have hrange : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hΦ_surj
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrange, hker, finrank_top, Subspace.dual_finrank_eq, Module.finrank_fin_fun] at hrk
  exact hrk

theorem orthoComp_orthoComp (V : Submodule (ZMod p) (Fin k → ZMod p)) :
    orthoComp (orthoComp V) = V := by
  apply (Submodule.eq_of_le_of_finrank_eq (le_orthoComp_orthoComp V) _).symm
  have h1 := finrank_add_finrank_orthoComp V
  have h2 := finrank_add_finrank_orthoComp (orthoComp V)
  omega

theorem orthoComp_sup (V W : Submodule (ZMod p) (Fin k → ZMod p)) :
    orthoComp (V ⊔ W) = orthoComp V ⊓ orthoComp W := by
  ext x
  simp only [mem_orthoComp, Submodule.mem_inf]
  constructor
  · intro h
    exact ⟨fun v hv ↦ h v (Submodule.mem_sup_left hv),
      fun w hw ↦ h w (Submodule.mem_sup_right hw)⟩
  · rintro ⟨hV, hW⟩ z hz
    rcases Submodule.mem_sup.mp hz with ⟨v, hv, w, hw, rfl⟩
    rw [dotProd_add_left, hV v hv, hW w hw, add_zero]

theorem orthoComp_inf (V W : Submodule (ZMod p) (Fin k → ZMod p)) :
    orthoComp (V ⊓ W) = orthoComp V ⊔ orthoComp W := by
  have h := orthoComp_sup (orthoComp V) (orthoComp W)
  rw [orthoComp_orthoComp, orthoComp_orthoComp] at h
  rw [← h, orthoComp_orthoComp]

theorem orthoComp_top : orthoComp (⊤ : Submodule (ZMod p) (Fin k → ZMod p)) = ⊥ := by
  ext x
  simp only [mem_orthoComp, Submodule.mem_top, forall_const, Submodule.mem_bot]
  constructor
  · intro h
    funext i
    have hi := h (Pi.single i 1)
    simpa [dotProd, Pi.single_apply] using hi
  · rintro rfl v
    simp [dotProd]

theorem orthoComp_strictAnti {V W : Submodule (ZMod p) (Fin k → ZMod p)} (h : V < W) :
    orthoComp W < orthoComp V := by
  refine lt_of_le_of_ne (orthoComp_anti h.le) fun heq ↦ h.ne ?_
  rw [← orthoComp_orthoComp V, ← orthoComp_orthoComp W, heq]

/-- Pairwise subspace witness `μ(V, W) = min_{v ∈ V^⊥ \ W^⊥} |v|` for `V, W ≤ (Fin k → ZMod p)`. -/
noncomputable def muSubspace (V W : Submodule (ZMod p) (Fin k → ZMod p)) : ℕ :=
  sInf { w : ℕ | ∃ v ∈ orthoComp V, v ∉ orthoComp W ∧ hammingWeight v = w }

theorem exists_min_weight_of_lt {V W : Submodule (ZMod p) (Fin k → ZMod p)} (hVW : V < W) :
    ∃ v ∈ orthoComp V, v ∉ orthoComp W ∧ hammingWeight v = muSubspace V W := by
  have hne : { w : ℕ | ∃ v ∈ orthoComp V, v ∉ orthoComp W ∧ hammingWeight v = w }.Nonempty := by
    have hlt := orthoComp_strictAnti hVW
    have hex : ∃ v ∈ orthoComp V, v ∉ orthoComp W := by
      by_contra hno
      push Not at hno
      exact hlt.ne (le_antisymm hlt.le hno)
    rcases hex with ⟨v, hv1, hv2⟩
    exact ⟨hammingWeight v, v, hv1, hv2, rfl⟩
  exact Nat.sInf_mem hne

omit [Fact p.Prime] in
theorem muSubspace_le {V W : Submodule (ZMod p) (Fin k → ZMod p)} {v : Fin k → ZMod p}
    (hv1 : v ∈ orthoComp V) (hv2 : v ∉ orthoComp W) :
    muSubspace V W ≤ hammingWeight v :=
  Nat.sInf_le ⟨v, hv1, hv2, rfl⟩

theorem le_muSubspace {V W : Submodule (ZMod p) (Fin k → ZMod p)} (hVW : V < W) {m : ℕ}
    (hm : ∀ v ∈ orthoComp V, v ∉ orthoComp W → m ≤ hammingWeight v) :
    m ≤ muSubspace V W := by
  rcases exists_min_weight_of_lt hVW with ⟨v, hv1, hv2, hveq⟩
  rw [← hveq]
  exact hm v hv1 hv2

theorem one_le_muSubspace {V W : Submodule (ZMod p) (Fin k → ZMod p)} (hVW : V < W) :
    1 ≤ muSubspace V W := by
  apply le_muSubspace hVW
  intro v _ hv2
  have hv0 : v ≠ 0 := fun h ↦ hv2 (h ▸ (orthoComp W).zero_mem)
  exact hammingWeight_pos_iff.mpr hv0

theorem muSubspace_le_k {V W : Submodule (ZMod p) (Fin k → ZMod p)} (hVW : V < W) :
    muSubspace V W ≤ k := by
  rcases exists_min_weight_of_lt hVW with ⟨v, _, _, hveq⟩
  rw [← hveq]
  exact hammingWeight_le v

/-- Subspace Hamming-weight shrinkage over `Fin k → ZMod p`:
for `U ≤ H < W ≤ (Fin k → ZMod p)` with `dim W = dim H + 1`, there exists `T > U` with
`dim T = dim U + 1`, `H ⊔ T = W`, and
`muSubspace H W ≤ (dim H - dim U + 1) * muSubspace U T`. -/
theorem subspace_hamming_shrinkage {U H W : Submodule (ZMod p) (Fin k → ZMod p)}
    (hUH : U ≤ H) (hHW : H < W)
    (hdimW : Module.finrank (ZMod p) W = Module.finrank (ZMod p) H + 1) :
    ∃ T : Submodule (ZMod p) (Fin k → ZMod p),
      U < T ∧ Module.finrank (ZMod p) T = Module.finrank (ZMod p) U + 1 ∧
      H ⊔ T = W ∧
      muSubspace H W ≤ (Module.finrank (ZMod p) H - Module.finrank (ZMod p) U + 1) *
        muSubspace U T := by
  classical
  let m : ℕ := Module.finrank (ZMod p) H - Module.finrank (ZMod p) U + 1
  have hdimU_le_H : Module.finrank (ZMod p) U ≤ Module.finrank (ZMod p) H :=
    Submodule.finrank_mono hUH
  have hortho_W_le_H : orthoComp W ≤ orthoComp H := orthoComp_anti hHW.le
  have hortho_H_le_U : orthoComp H ≤ orthoComp U := orthoComp_anti hUH
  have hdim_diff :
      Module.finrank (ZMod p) (orthoComp W) + m = Module.finrank (ZMod p) (orthoComp U) := by
    have hU := finrank_add_finrank_orthoComp U
    have hH := finrank_add_finrank_orthoComp H
    have hW := finrank_add_finrank_orthoComp W
    omega
  have hgreedy : ∀ (t : ℕ) (ht : t ≤ m),
      ∃ u : Fin t → (Fin k → ZMod p),
        (∀ i : Fin t, u i ∈ orthoComp U) ∧
        (∀ i : Fin t,
          let Si := orthoComp W ⊔ Submodule.span (ZMod p)
            (Set.range fun r : { r : Fin t // r.val < i.val } ↦ u r.1)
          u i ∉ Si ∧ ∀ v ∈ orthoComp U, v ∉ Si → hammingWeight (u i) ≤ hammingWeight v) ∧
        Module.finrank (ZMod p)
          ↥(orthoComp W ⊔ Submodule.span (ZMod p) (Set.range u)) =
          Module.finrank (ZMod p) (orthoComp W) + t := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
      have hspan :
          Submodule.span (ZMod p) (Set.range (Fin.elim0 : Fin 0 → Fin k → ZMod p)) = ⊥ := by
        rw [Set.range_eq_empty, Submodule.span_empty]
      rw [hspan, sup_bot_eq, add_zero]
    | succ t iht =>
      intro ht
      rcases iht (by omega) with ⟨u, hu_mem, hu_min, hdim_t⟩
      let St : Submodule (ZMod p) (Fin k → ZMod p) :=
        orthoComp W ⊔ Submodule.span (ZMod p) (Set.range u)
      have hdim_St : Module.finrank (ZMod p) St = Module.finrank (ZMod p) (orthoComp W) + t :=
        hdim_t
      have hSt_le : St ≤ orthoComp U := by
        apply sup_le (hortho_W_le_H.trans hortho_H_le_U)
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hu_mem i
      have hSt_lt : St < orthoComp U := by
        refine lt_of_le_of_ne hSt_le fun heq ↦ ?_
        have := congrArg (fun M : Submodule (ZMod p) (Fin k → ZMod p) ↦
          Module.finrank (ZMod p) M) heq
        omega
      have hex_out : { w : ℕ | ∃ v ∈ orthoComp U, v ∉ St ∧ hammingWeight v = w }.Nonempty := by
        have : ∃ v ∈ orthoComp U, v ∉ St := by
          by_contra hno; push Not at hno
          exact hSt_lt.ne (le_antisymm hSt_lt.le hno)
        rcases this with ⟨v, hv1, hv2⟩
        exact ⟨hammingWeight v, v, hv1, hv2, rfl⟩
      rcases Nat.sInf_mem hex_out with ⟨v_new, hv_U, hv_notSt, hv_min_eq⟩
      have hv_min : ∀ v ∈ orthoComp U, v ∉ St → hammingWeight v_new ≤ hammingWeight v := by
        intro v hv1 hv2
        rw [hv_min_eq]
        exact Nat.sInf_le ⟨v, hv1, hv2, rfl⟩
      let u' : Fin (t + 1) → (Fin k → ZMod p) := Fin.snoc u v_new
      refine ⟨u', ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa [u'] using hv_U
        · intro j; simpa [u'] using hu_mem j
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · have hrange_eq :
              (Set.range fun r : { r : Fin (t + 1) // r.val < (Fin.last t).val } ↦ u' r.1) =
                Set.range u := by
            ext x
            simp only [Set.mem_range, Subtype.exists]
            constructor
            · rintro ⟨r, hr, rfl⟩
              have hrt : r.val < t := hr
              refine ⟨⟨r.val, hrt⟩, ?_⟩
              have hval : u' r = u ⟨r.val, hrt⟩ := by
                simp only [u', Fin.snoc, hrt, ↓reduceDIte]; rfl
              exact hval.symm
            · rintro ⟨r, rfl⟩
              refine ⟨r.castSucc, r.isLt, by simp [u']⟩
          dsimp only
          rw [hrange_eq]
          simpa [u', St] using And.intro hv_notSt hv_min
        · intro j
          have hrange_eq :
              (Set.range fun r : { r : Fin (t + 1) // r.val < j.castSucc.val } ↦ u' r.1) =
                (Set.range fun r : { r : Fin t // r.val < j.val } ↦ u r.1) := by
            ext x
            simp only [Set.mem_range, Subtype.exists]
            constructor
            · rintro ⟨r, hr, rfl⟩
              have hrt : r.val < t := lt_trans hr j.isLt
              refine ⟨⟨r.val, hrt⟩, hr, ?_⟩
              have hval : u' r = u ⟨r.val, hrt⟩ := by
                simp only [u', Fin.snoc, hrt, ↓reduceDIte]; rfl
              exact hval.symm
            · rintro ⟨r, hr, rfl⟩
              refine ⟨r.castSucc, hr, by simp [u']⟩
          dsimp only
          rw [hrange_eq]
          simpa [u'] using hu_min j
      · have hrange_snoc : Set.range u' = insert v_new (Set.range u) := by
          ext x
          simp only [Set.mem_range, Set.mem_insert_iff]
          constructor
          · rintro ⟨i, rfl⟩
            refine Fin.lastCases (Or.inl (by simp [u'])) (fun j ↦ Or.inr ⟨j, by simp [u']⟩) i
          · rintro (rfl | ⟨j, rfl⟩)
            · exact ⟨Fin.last t, by simp [u']⟩
            · exact ⟨j.castSucc, by simp [u']⟩
        have hsup_eq : orthoComp W ⊔ Submodule.span (ZMod p) (Set.range u') =
            St ⊔ Submodule.span (ZMod p) {v_new} := by
          rw [hrange_snoc, Submodule.span_insert, sup_comm (Submodule.span _ {v_new}),
            ← sup_assoc]
        rw [hsup_eq]
        have hinf : St ⊓ Submodule.span (ZMod p) {v_new} = ⊥ := by
          rw [eq_bot_iff]
          intro y ⟨hySt, hyS⟩
          rcases Submodule.mem_span_singleton.mp hyS with ⟨c, rfl⟩
          by_cases hc : c = 0
          · subst hc; simp
          · exfalso
            have : c⁻¹ • (c • v_new) ∈ St := St.smul_mem c⁻¹ hySt
            rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
            exact hv_notSt this
        have hv0 : v_new ≠ 0 := fun h ↦ hv_notSt (h ▸ St.zero_mem)
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq St (Submodule.span (ZMod p) {v_new})
        rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv0, hdim_t] at hadd
        omega
  rcases hgreedy m le_rfl with ⟨u, hu_mem, hu_min, hdim_full⟩
  let S : ℕ → Submodule (ZMod p) (Fin k → ZMod p) := fun t ↦
    orthoComp W ⊔ Submodule.span (ZMod p) (Set.range fun r : { r : Fin m // r.val < t } ↦ u r.1)
  have hS_mono : ∀ {a b : ℕ}, a ≤ b → S a ≤ S b := by
    intro a b hab
    apply sup_le_sup_left
    apply Submodule.span_mono
    rintro _ ⟨⟨r, hr⟩, rfl⟩
    exact ⟨⟨r, lt_of_lt_of_le hr hab⟩, rfl⟩
  have hSm_eq : S m = orthoComp U := by
    have hrange : (Set.range fun r : { r : Fin m // r.val < m } ↦ u r.1) = Set.range u := by
      ext x; simp only [Set.mem_range, Subtype.exists]
      exact ⟨fun ⟨r, _, h⟩ ↦ ⟨r, h⟩, fun ⟨r, h⟩ ↦ ⟨r, r.isLt, h⟩⟩
    have hSeq : S m = orthoComp W ⊔ Submodule.span (ZMod p) (Set.range u) := by
      simp [S, hrange]
    have hle : S m ≤ orthoComp U := by
      rw [hSeq]
      apply sup_le (hortho_W_le_H.trans hortho_H_le_U)
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩; exact hu_mem i
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [hSeq, hdim_full, hdim_diff]
  rcases exists_min_weight_of_lt hHW with ⟨h, hh_H, hh_notW, _⟩
  have hh_Sm : h ∈ S m := hSm_eq ▸ hortho_H_le_U hh_H
  have hex_step : ∃ t : ℕ, t < m ∧ h ∈ S (t + 1) := by
    have hm1 : m - 1 + 1 = m := by omega
    exact ⟨m - 1, by omega, hm1 ▸ hh_Sm⟩
  let j_val : ℕ := Nat.find hex_step
  have hj_spec := Nat.find_spec hex_step
  let j : Fin m := ⟨j_val, hj_spec.1⟩
  have hh_in_Sj1 : h ∈ S (j.val + 1) := hj_spec.2
  have hh_not_Sj : h ∉ S j.val := by
    change h ∉ S j_val
    cases hj0 : j_val with
    | zero =>
      have hS0 : S 0 = orthoComp W := by
        have hempty : (Set.range fun r : { r : Fin m // r.val < 0 } ↦ u r.1) = ∅ := by
          ext x; simp
        simp [S, hempty]
      rw [hS0]
      exact hh_notW
    | succ t =>
      have hlt : t < j_val := by omega
      have hnot := Nat.find_min hex_step hlt
      push Not at hnot
      exact hnot (by omega)
  have hwt_bound : muSubspace H W ≤ m * hammingWeight (u j) := by
    rcases Submodule.mem_sup.mp hh_in_Sj1 with ⟨w, hwW, y, hySpan, hwy⟩
    have hhw_H : h - w ∈ orthoComp H := (orthoComp H).sub_mem hh_H (hortho_W_le_H hwW)
    have hhw_notW : h - w ∉ orthoComp W := by
      intro hmem
      have : h ∈ orthoComp W := by
        simpa [add_sub_cancel] using (orthoComp W).add_mem hwW hmem
      exact hh_notW this
    have hy_eq : y = h - w := eq_sub_of_add_eq' hwy
    let I_le : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ r.val ≤ j.val
    have hrange_eq : (Set.range fun r : { r : Fin m // r.val < j.val + 1 } ↦ u r.1) =
        u '' (I_le : Set (Fin m)) := by
      ext x
      simp only [Set.mem_range, Subtype.exists, Set.mem_image, Finset.mem_coe, I_le,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, hr, rfl⟩; exact ⟨r, by omega, rfl⟩
      · rintro ⟨r, hr, rfl⟩; exact ⟨r, by omega, rfl⟩
    rw [hrange_eq, Finsupp.mem_span_image_iff_linearCombination] at hySpan
    rcases hySpan with ⟨c, hc_supp, hc_eq⟩
    have hy_sum : y = ∑ r ∈ I_le, c r • u r := by
      rw [← hc_eq, Finsupp.linearCombination_apply]
      exact Finsupp.sum_of_support_subset c (by simpa [Finsupp.mem_supported] using hc_supp) _
        (fun _ _ ↦ by simp)
    have hle_uj : ∀ r ∈ I_le, hammingWeight (u r) ≤ hammingWeight (u j) := by
      intro r hr
      have hrle : r.val ≤ j.val := (Finset.mem_filter.mp hr).2
      have huj_notSr : u j ∉ S r.val := fun hmem ↦ (hu_min j).1 (hS_mono hrle hmem)
      exact (hu_min r).2 (u j) (hu_mem j) huj_notSr
    have hI_card : I_le.card ≤ m := (Finset.card_le_univ I_le).trans (by simp)
    calc
      muSubspace H W ≤ hammingWeight (h - w) := muSubspace_le hhw_H hhw_notW
      _ = hammingWeight y := by rw [hy_eq]
      _ = hammingWeight (∑ r ∈ I_le, c r • u r) := by rw [hy_sum]
      _ ≤ ∑ r ∈ I_le, hammingWeight (c r • u r) := hammingWeight_sum_le I_le _
      _ ≤ ∑ r ∈ I_le, hammingWeight (u r) :=
          Finset.sum_le_sum fun r _ ↦ hammingWeight_smul_le (c r) (u r)
      _ ≤ ∑ _r ∈ I_le, hammingWeight (u j) := Finset.sum_le_sum hle_uj
      _ = I_le.card * hammingWeight (u j) := by simp
      _ ≤ m * hammingWeight (u j) := Nat.mul_le_mul_right _ hI_card
  let S_omit : Submodule (ZMod p) (Fin k → ZMod p) :=
    orthoComp W ⊔ Submodule.span (ZMod p) (u '' ({ r : Fin m | r ≠ j } : Set (Fin m)))
  have hS_omit_le : S_omit ≤ orthoComp U := by
    apply sup_le (hortho_W_le_H.trans hortho_H_le_U)
    rw [Submodule.span_le]
    rintro _ ⟨r, _, rfl⟩
    exact hu_mem r
  have hS_omit_sup_uj : S_omit ⊔ Submodule.span (ZMod p) {u j} = orthoComp U := by
    rw [← hSm_eq]
    have hrange : (Set.range fun r : { r : Fin m // r.val < m } ↦ u r.1) =
        insert (u j) (u '' { r : Fin m | r ≠ j }) := by
      ext x
      simp only [Set.mem_range, Subtype.exists, Set.mem_insert_iff, Set.mem_image,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨r, _, rfl⟩
        by_cases hrj : r = j
        · exact Or.inl (hrj ▸ rfl)
        · exact Or.inr ⟨r, hrj, rfl⟩
      · rintro (rfl | ⟨r, _, rfl⟩)
        · exact ⟨j, j.isLt, rfl⟩
        · exact ⟨r, r.isLt, rfl⟩
    simp only [S, S_omit, hrange, Submodule.span_insert, sup_comm (Submodule.span _ {u j}),
      sup_assoc]
  have hfinrank_omit_le :
      Module.finrank (ZMod p) S_omit ≤ Module.finrank (ZMod p) (orthoComp W) + (m - 1) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (orthoComp W)
      (Submodule.span (ZMod p) (u '' { r : Fin m | r ≠ j }))
    let F_ne : Finset (Fin m) := Finset.univ.erase j
    have himg : (u '' { r : Fin m | r ≠ j }) = (F_ne.image u : Set (Fin k → ZMod p)) := by
      ext x; simp [F_ne]
    have hspan_le : Module.finrank (ZMod p) (Submodule.span (ZMod p) (u '' { r : Fin m | r ≠ j })) ≤
        m - 1 := by
      rw [himg]
      have hcard := finrank_span_le_card (R := ZMod p) (F_ne.image u : Set (Fin k → ZMod p))
      have hcard_eq : (F_ne.image u : Set (Fin k → ZMod p)).toFinset = F_ne.image u := by
        ext x; simp
      rw [hcard_eq] at hcard
      have hcard_le : (F_ne.image u).card ≤ m - 1 := by
        calc
          (F_ne.image u).card ≤ F_ne.card := Finset.card_image_le
          _ = m - 1 := by simp [F_ne]
      exact hcard.trans hcard_le
    change Module.finrank (ZMod p)
      ↥(orthoComp W ⊔ Submodule.span (ZMod p) (u '' { r : Fin m | r ≠ j })) ≤ _
    omega
  have huj_not_omit : u j ∉ S_omit := by
    intro hmem
    have heq : S_omit = orthoComp U := by
      rw [← hS_omit_sup_uj]
      exact (sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem (u j) S_omit).mpr hmem)).symm
    have := congrArg (fun M : Submodule (ZMod p) (Fin k → ZMod p) ↦
      Module.finrank (ZMod p) M) heq
    omega
  have hfinrank_omit :
      Module.finrank (ZMod p) S_omit = Module.finrank (ZMod p) (orthoComp U) - 1 := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq S_omit (Submodule.span (ZMod p) {u j})
    rw [hS_omit_sup_uj] at hadd
    have hle1 : Module.finrank (ZMod p) (Submodule.span (ZMod p) {u j}) ≤ 1 := by
      by_cases h0 : u j = 0
      · rw [h0, Submodule.span_zero_singleton, finrank_bot]
        exact Nat.zero_le 1
      · rw [finrank_span_singleton h0]
    omega
  have hSj_le_omit : S j.val ≤ S_omit := by
    apply sup_le_sup_left
    apply Submodule.span_mono
    rintro _ ⟨⟨r, hr⟩, rfl⟩
    exact ⟨r, fun h ↦ by subst h; omega, rfl⟩
  let T : Submodule (ZMod p) (Fin k → ZMod p) := orthoComp S_omit
  have hT_ortho : orthoComp T = S_omit := orthoComp_orthoComp S_omit
  have hU_lt_T : U < T := by
    rw [← orthoComp_orthoComp U]
    exact orthoComp_strictAnti (lt_of_le_of_ne hS_omit_le fun heq ↦
      huj_not_omit (heq ▸ hu_mem j))
  have hdimT : Module.finrank (ZMod p) T = Module.finrank (ZMod p) U + 1 := by
    have hU := finrank_add_finrank_orthoComp U
    have hT := finrank_add_finrank_orthoComp T
    rw [hT_ortho] at hT
    omega
  have hH_sup_T : H ⊔ T = W := by
    rw [← orthoComp_orthoComp (H ⊔ T), ← orthoComp_orthoComp W]
    congr 1
    rw [orthoComp_sup, hT_ortho]
    apply le_antisymm
    · have hh_not_omit : h ∉ S_omit := by
        intro hh_om
        have hSj1_eq : S (j.val + 1) = S j.val ⊔ Submodule.span (ZMod p) {u j} := by
          have hrange : (Set.range fun r : { r : Fin m // r.val < j.val + 1 } ↦ u r.1) =
              insert (u j) (Set.range fun r : { r : Fin m // r.val < j.val } ↦ u r.1) := by
            ext x
            simp only [Set.mem_range, Subtype.exists, Set.mem_insert_iff]
            constructor
            · rintro ⟨r, hr, rfl⟩
              by_cases hrj : r.val = j.val
              · exact Or.inl (congrArg u (Fin.ext hrj))
              · exact Or.inr ⟨r, by omega, rfl⟩
            · rintro (rfl | ⟨r, hr, rfl⟩)
              · exact ⟨j, by omega, rfl⟩
              · exact ⟨r, by omega, rfl⟩
          simp only [S, hrange, Submodule.span_insert, sup_comm (Submodule.span _ {u j}),
            sup_assoc]
        rw [hSj1_eq] at hh_in_Sj1
        rcases Submodule.mem_sup.mp hh_in_Sj1 with ⟨s, hs, z, hz, heq_h⟩
        rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
        have hc : c ≠ 0 := by
          intro hc0
          subst hc0
          rw [zero_smul, add_zero] at heq_h
          exact hh_not_Sj (heq_h ▸ hs)
        have hcu : c • u j ∈ S_omit := by
          have := S_omit.sub_mem hh_om (hSj_le_omit hs)
          rw [← heq_h] at this
          simpa using this
        have huj_mem : u j ∈ S_omit := by
          have := S_omit.smul_mem c⁻¹ hcu
          rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
        exact huj_not_omit huj_mem
      have hlt : orthoComp H ⊓ S_omit < orthoComp H :=
        lt_of_le_of_ne inf_le_left fun heq ↦ hh_not_omit ((heq ▸ hh_H).2)
      have hdim_lt : Module.finrank (ZMod p) ↥(orthoComp H ⊓ S_omit) <
          Module.finrank (ZMod p) (orthoComp H) := Submodule.finrank_lt_finrank_of_lt hlt
      have hle_W : orthoComp W ≤ orthoComp H ⊓ S_omit := le_inf hortho_W_le_H le_sup_left
      have hdim_H : Module.finrank (ZMod p) (orthoComp H) =
          Module.finrank (ZMod p) (orthoComp W) + 1 := by
        have h1 := finrank_add_finrank_orthoComp H
        have h2 := finrank_add_finrank_orthoComp W
        omega
      have hdim_W_le : Module.finrank (ZMod p) (orthoComp W) ≤
          Module.finrank (ZMod p) ↥(orthoComp H ⊓ S_omit) := Submodule.finrank_mono hle_W
      exact (Submodule.eq_of_le_of_finrank_eq hle_W (by omega)).symm.le
    · exact le_inf hortho_W_le_H le_sup_left
  refine ⟨T, hU_lt_T, hdimT, hH_sup_T, ?_⟩
  have huj_le_mu : hammingWeight (u j) ≤ muSubspace U T := by
    apply le_muSubspace hU_lt_T
    intro v hvU hvNotT
    rw [hT_ortho] at hvNotT
    exact (hu_min j).2 v hvU (fun hvSj ↦ hvNotT (hSj_le_omit hvSj))
  exact hwt_bound.trans (Nat.mul_le_mul_left m huj_le_mu)

end FiniteFieldSubspaces

end CslibFrontier.Computability.Circuit.Boolean.SymmetricFormula

end
