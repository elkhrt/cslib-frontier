/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.AsyncChannel.Basic

import Mathlib.Data.List.Perm.Basic

/-!
# Communication Networks and Weak Bisimilarity up to Loss

This module defines communication-network process combinators (`distributor`, `bridge`, `loser`,
`duplicator`, `duploser`) and finite composition helpers (`parList`, `resList`, `losers`,
`bridges`, `withPackets`) over `Proc`, establishes packet-bag and list-composition strong/weak
bisimilarity infrastructure, and defines weak bisimilarity up to channel loss
(`WeakBisimUpToLoss`) together with its equivalence, congruence, and monotonicity properties.

## Main definitions

* `CslibFrontier.Languages.AsyncChannel.Proc.distributor`, `bridge`, `loser`, `duplicator`,
  `duploser`: derived communication-network combinators embedded in `Proc`.
* `CslibFrontier.Languages.AsyncChannel.Proc.parList`, `resList`, `losers`, `bridges`,
  `withPackets`: finite parallel, restriction, and packet-bag combinators.
* `CslibFrontier.Languages.AsyncChannel.WeakBisimUpToLoss`: weak bisimilarity up to packet loss
  on a list of channels.

## Main results

* `CslibFrontier.Languages.AsyncChannel.weakBisimUpToLoss_refl`, `weakBisimUpToLoss_symm`,
  `weakBisimUpToLoss_trans`: equivalence properties of weak bisimilarity up to loss.
* `CslibFrontier.Languages.AsyncChannel.weakBisimUpToLoss_congr_par_left`,
  `CslibFrontier.Languages.AsyncChannel.weakBisimUpToLoss_congr_par_right`,
  `CslibFrontier.Languages.AsyncChannel.weakBisimUpToLoss_congr_res`: congruence properties of
  weak bisimilarity up to loss.
* `CslibFrontier.Languages.AsyncChannel.weakBisimUpToLoss_mono`: monotonicity when enlarging the
  lossy channel list.
* `CslibFrontier.Languages.AsyncChannel.Proc.bisim_withPackets_perm`,
  `bisim_withPackets_append`, `bisim_resList_withPackets_fresh`: packet-bag structural strong
  bisimilarities.
-/

public section

namespace CslibFrontier.Languages.AsyncChannel


open Cslib.LTS

universe u v

namespace Proc

section NetCombinators

variable {Chan : Type u} {Val : Type v}

/-- Asynchronously send a value `v` to every channel in `bs`. -/
@[expose] def sendAll (bs : List Chan) (v : Val) : Proc Chan Val :=
  match bs with
  | [] => .nil
  | b :: bs => (Proc.send b v).par (sendAll bs v)

@[simp]
theorem sendAll_nil (v : Val) : sendAll ([] : List Chan) v = .nil := rfl

@[simp]
theorem sendAll_cons (b : Chan) (bs : List Chan) (v : Val) :
    sendAll (b :: bs) v = (Proc.send b v).par (sendAll bs v) := rfl

/-- A distributor `a ⇒ [b₁, ..., bₙ]`, continuously forwarding packets from `a` to all `bᵢ`. -/
@[expose] def distributor (a : Chan) (bs : List Chan) : Proc Chan Val :=
  .rep (.recv a (fun v => sendAll bs v))

/-- A bridge `a → b`, continuously forwarding packets from `a` to `b`. -/
@[expose] def bridge (a b : Chan) : Proc Chan Val :=
  distributor a [b]

/-- A loser `? a`, continuously dropping packets from channel `a`. -/
@[expose] def loser (a : Chan) : Proc Chan Val :=
  distributor a []

/-- A duplicator `+ a`, continuously duplicating packets in channel `a`. -/
@[expose] def duplicator (a : Chan) : Proc Chan Val :=
  distributor a [a, a]

/-- A duploser `* a`, continuously dropping and duplicating packets in channel `a`. -/
@[expose] def duploser (a : Chan) : Proc Chan Val :=
  (loser a).par (duplicator a)

/-- Parallel composition of a finite list of processes. -/
@[expose] def parList (ps : List (Proc Chan Val)) : Proc Chan Val :=
  ps.foldr .par .nil

@[simp]
theorem parList_nil : parList ([] : List (Proc Chan Val)) = .nil := rfl

@[simp]
theorem parList_cons (p : Proc Chan Val) (ps : List (Proc Chan Val)) :
    parList (p :: ps) = p.par (parList ps) := rfl

/-- Nested channel restriction over a list of channels. -/
@[expose] def resList (cs : List Chan) (p : Proc Chan Val) : Proc Chan Val :=
  cs.foldr .res p

@[simp]
theorem resList_nil (p : Proc Chan Val) : resList ([] : List Chan) p = p := rfl

@[simp]
theorem resList_cons (c : Chan) (cs : List Chan) (p : Proc Chan Val) :
    resList (c :: cs) p = (resList cs p).res c := rfl

/-- Parallel composition of losers on all channels in `rs`. -/
@[expose] def losers (rs : List Chan) : Proc Chan Val :=
  parList (rs.map loser)

@[simp]
theorem losers_nil : (losers ([] : List Chan) : Proc Chan Val) = .nil := rfl

@[simp]
theorem losers_cons (r : Chan) (rs : List Chan) :
    (losers (r :: rs) : Proc Chan Val) = (loser r).par (losers rs) := rfl

/-- Parallel composition of bridges from `a` to each channel in `bs`. -/
@[expose] def bridges (a : Chan) (bs : List Chan) : Proc Chan Val :=
  parList (bs.map (bridge a))

@[simp]
theorem bridges_nil (a : Chan) : (bridges a ([] : List Chan) : Proc Chan Val) = .nil := rfl

@[simp]
theorem bridges_cons (a b : Chan) (bs : List Chan) :
    (bridges a (b :: bs) : Proc Chan Val) = (bridge a b).par (bridges a bs) := rfl

/-- A base process accompanied by a list of in-flight asynchronous `(channel, packet)` pairs. -/
@[expose] def withPackets (base : Proc Chan Val) (pkts : List (Chan × Val)) : Proc Chan Val :=
  pkts.foldr (fun kv acc => (Proc.send kv.1 kv.2).par acc) base

@[simp]
theorem withPackets_nil (base : Proc Chan Val) :
    withPackets base [] = base := rfl

@[simp]
theorem withPackets_cons (c : Chan) (v : Val) (pkts : List (Chan × Val))
    (base : Proc Chan Val) :
    withPackets base ((c, v) :: pkts) = (Proc.send c v).par (withPackets base pkts) := rfl

end NetCombinators

section StructuralLemmas

variable {Chan : Type u} {Val : Type v}

theorem not_freeIn_sendAll_of_not_mem {a : Chan} {bs : List Chan} {v : Val}
    (ha : a ∉ bs) : ¬ FreeIn a (sendAll bs v) := by
  induction bs with
  | nil => exact not_freeIn_nil a
  | cons b bs ih =>
    have hne : b ≠ a := fun h => ha (h ▸ List.mem_cons_self)
    have habs : a ∉ bs := fun h => ha (List.mem_cons_of_mem b h)
    rw [sendAll_cons, not_freeIn_par_iff]
    refine ⟨?_, ih habs⟩
    intro hf
    cases hf with
    | send => exact hne rfl

theorem not_freeIn_distributor_of_ne {a b : Chan} {bs : List Chan}
    (hab : a ≠ b) (habs : a ∉ bs) :
    ¬ FreeIn a (distributor b bs : Proc Chan Val) := by
  rw [distributor, not_freeIn_rep_iff]
  intro hf
  cases hf with
  | recvHead => exact hab rfl
  | recvCont v h => exact not_freeIn_sendAll_of_not_mem habs h

theorem not_freeIn_bridge_of_ne {a b c : Chan} (hab : a ≠ b) (hac : a ≠ c) :
    ¬ FreeIn a (bridge b c : Proc Chan Val) :=
  not_freeIn_distributor_of_ne hab (by simpa using hac)

theorem not_freeIn_loser_of_ne {a b : Chan} (hab : a ≠ b) :
    ¬ FreeIn a (loser b : Proc Chan Val) :=
  not_freeIn_distributor_of_ne hab (by simp)

theorem not_freeIn_duplicator_of_ne {a b : Chan} (hab : a ≠ b) :
    ¬ FreeIn a (duplicator b : Proc Chan Val) :=
  not_freeIn_distributor_of_ne hab (by simp [hab])

theorem not_freeIn_duploser_of_ne {a b : Chan} (hab : a ≠ b) :
    ¬ FreeIn a (duploser b : Proc Chan Val) := by
  rw [duploser, not_freeIn_par_iff]
  exact ⟨not_freeIn_loser_of_ne hab, not_freeIn_duplicator_of_ne hab⟩

theorem not_freeIn_parList {a : Chan} {ps : List (Proc Chan Val)}
    (hps : ∀ p ∈ ps, ¬ FreeIn a p) : ¬ FreeIn a (parList ps) := by
  induction ps with
  | nil => exact not_freeIn_nil a
  | cons p ps ih =>
    rw [parList_cons, not_freeIn_par_iff]
    exact ⟨hps p List.mem_cons_self, ih fun q hq => hps q (List.mem_cons_of_mem p hq)⟩

theorem not_freeIn_losers_of_not_mem {a : Chan} {rs : List Chan}
    (ha : a ∉ rs) : ¬ FreeIn a (losers rs : Proc Chan Val) := by
  apply not_freeIn_parList
  intro p hp
  rw [List.mem_map] at hp
  obtain ⟨r, hr, rfl⟩ := hp
  exact not_freeIn_loser_of_ne fun h => ha (h ▸ hr)

theorem not_freeIn_withPackets {a : Chan} {base : Proc Chan Val} {pkts : List (Chan × Val)}
    (hbase : ¬ FreeIn a base) (hpkts : ∀ kv ∈ pkts, kv.1 ≠ a) :
    ¬ FreeIn a (withPackets base pkts) := by
  induction pkts with
  | nil => exact hbase
  | cons kv pkts ih =>
    rw [withPackets_cons, not_freeIn_par_iff]
    refine ⟨?_, ih fun x hx => hpkts x (List.mem_cons_of_mem kv hx)⟩
    intro hf
    cases hf with
    | send => exact hpkts kv List.mem_cons_self rfl

theorem bisim_parList_append (ps₁ ps₂ : List (Proc Chan Val)) :
    parList (ps₁ ++ ps₂) ~ₚ (parList ps₁).par (parList ps₂) := by
  induction ps₁ with
  | nil => exact (bisim_nil_par (parList ps₂)).symm
  | cons p ps₁ ih =>
    calc
      parList ((p :: ps₁) ++ ps₂) = p.par (parList (ps₁ ++ ps₂)) := rfl
      _ ~ₚ p.par ((parList ps₁).par (parList ps₂)) := bisim_congr_par_right p ih
      _ ~ₚ (p.par (parList ps₁)).par (parList ps₂) := (bisim_par_assoc _ _ _).symm

theorem bisim_parList_perm {ps₁ ps₂ : List (Proc Chan Val)} (h : ps₁.Perm ps₂) :
    parList ps₁ ~ₚ parList ps₂ := by
  induction h with
  | nil => exact strongBisim_refl .nil
  | cons p _ ih => exact bisim_congr_par_right p ih
  | swap p q l =>
    calc
      q.par (p.par (parList l)) ~ₚ (q.par p).par (parList l) := (bisim_par_assoc _ _ _).symm
      _ ~ₚ (p.par q).par (parList l) := bisim_congr_par_left _ (bisim_par_comm q p)
      _ ~ₚ p.par (q.par (parList l)) := bisim_par_assoc _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem bisim_congr_resList (cs : List Chan) {p q : Proc Chan Val} (h : p ~ₚ q) :
    resList cs p ~ₚ resList cs q := by
  induction cs with
  | nil => exact h
  | cons c cs ih => exact bisim_congr_res c ih

theorem weakBisim_congr_resList (cs : List Chan) {p q : Proc Chan Val} (h : p ≈ₚ q) :
    resList cs p ≈ₚ resList cs q := by
  induction cs with
  | nil => exact h
  | cons c cs ih => exact weakBisim_congr_res c ih

theorem bisim_resList_perm {cs₁ cs₂ : List Chan} (h : cs₁.Perm cs₂) (p : Proc Chan Val) :
    resList cs₁ p ~ₚ resList cs₂ p := by
  induction h with
  | nil => exact strongBisim_refl p
  | cons c _ ih => exact bisim_congr_res c ih
  | swap c d l => exact bisim_res_swap d c (resList l p)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem bisim_resList_par_fresh (cs : List Chan) {p q : Proc Chan Val}
    (hq : ∀ c ∈ cs, ¬ FreeIn c q) :
    resList cs (p.par q) ~ₚ (resList cs p).par q := by
  induction cs with
  | nil => exact strongBisim_refl _
  | cons c cs ih =>
    have hc : ¬ FreeIn c q := hq c List.mem_cons_self
    have hcs : ∀ d ∈ cs, ¬ FreeIn d q := fun d hd => hq d (List.mem_cons_of_mem c hd)
    calc
      resList (c :: cs) (p.par q) = (resList cs (p.par q)).res c := rfl
      _ ~ₚ ((resList cs p).par q).res c := bisim_congr_res c (ih hcs)
      _ ~ₚ ((resList cs p).res c).par q := bisim_res_par_fresh c hc

theorem bisim_resList_par_fresh_left (cs : List Chan) {p q : Proc Chan Val}
    (hp : ∀ c ∈ cs, ¬ FreeIn c p) :
    resList cs (p.par q) ~ₚ p.par (resList cs q) :=
  (bisim_congr_resList cs (bisim_par_comm p q)).trans
    ((bisim_resList_par_fresh cs hp).trans (bisim_par_comm (resList cs q) p))

theorem bisim_congr_withPackets {p q : Proc Chan Val} (pkts : List (Chan × Val))
    (h : p ~ₚ q) : withPackets p pkts ~ₚ withPackets q pkts := by
  induction pkts with
  | nil => exact h
  | cons kv pkts ih => exact bisim_congr_par_right (Proc.send kv.1 kv.2) ih

theorem bisim_withPackets_append (base : Proc Chan Val) (pkts₁ pkts₂ : List (Chan × Val)) :
    withPackets base (pkts₁ ++ pkts₂) ~ₚ withPackets (withPackets base pkts₂) pkts₁ := by
  induction pkts₁ with
  | nil => exact strongBisim_refl _
  | cons kv pkts₁ ih => exact bisim_congr_par_right (Proc.send kv.1 kv.2) ih

theorem bisim_withPackets_perm (base : Proc Chan Val) {pkts₁ pkts₂ : List (Chan × Val)}
    (h : pkts₁.Perm pkts₂) : withPackets base pkts₁ ~ₚ withPackets base pkts₂ := by
  induction h with
  | nil => exact strongBisim_refl base
  | cons kv _ ih => exact bisim_congr_par_right (Proc.send kv.1 kv.2) ih
  | swap kv₁ kv₂ l =>
    calc
      (Proc.send kv₂.1 kv₂.2).par ((Proc.send kv₁.1 kv₁.2).par (withPackets base l))
        ~ₚ ((Proc.send kv₂.1 kv₂.2).par (Proc.send kv₁.1 kv₁.2)).par (withPackets base l) :=
          (bisim_par_assoc _ _ _).symm
      _ ~ₚ ((Proc.send kv₁.1 kv₁.2).par (Proc.send kv₂.1 kv₂.2)).par (withPackets base l) :=
          bisim_congr_par_left _ (bisim_par_comm _ _)
      _ ~ₚ (Proc.send kv₁.1 kv₁.2).par ((Proc.send kv₂.1 kv₂.2).par (withPackets base l)) :=
          bisim_par_assoc _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem bisim_withPackets_withPackets (base : Proc Chan Val) (pkts₁ pkts₂ : List (Chan × Val)) :
    withPackets (withPackets base pkts₁) pkts₂ ~ₚ withPackets base (pkts₁ ++ pkts₂) :=
  (bisim_withPackets_append base pkts₂ pkts₁).symm.trans
    (bisim_withPackets_perm base List.perm_append_comm)

theorem bisim_withPackets_par_left (p q : Proc Chan Val) (pkts : List (Chan × Val)) :
    withPackets (p.par q) pkts ~ₚ (withPackets p pkts).par q := by
  induction pkts with
  | nil => exact strongBisim_refl _
  | cons kv pkts ih =>
    calc
      (Proc.send kv.1 kv.2).par (withPackets (p.par q) pkts)
        ~ₚ (Proc.send kv.1 kv.2).par ((withPackets p pkts).par q) :=
          bisim_congr_par_right _ ih
      _ ~ₚ ((Proc.send kv.1 kv.2).par (withPackets p pkts)).par q :=
          (bisim_par_assoc _ _ _).symm

theorem bisim_withPackets_par_right (p q : Proc Chan Val) (pkts : List (Chan × Val)) :
    withPackets (p.par q) pkts ~ₚ p.par (withPackets q pkts) :=
  (bisim_congr_withPackets pkts (bisim_par_comm p q)).trans
    ((bisim_withPackets_par_left q p pkts).trans (bisim_par_comm (withPackets q pkts) p))

theorem bisim_sendAll_withPackets (bs : List Chan) (v : Val) :
    sendAll bs v ~ₚ withPackets .nil (bs.map (·, v)) := by
  induction bs with
  | nil => exact strongBisim_refl .nil
  | cons b bs ih => exact bisim_congr_par_right (Proc.send b v) ih

theorem bisim_resList_withPackets_fresh (cs : List Chan) (base : Proc Chan Val)
    (pkts : List (Chan × Val)) (hfresh : ∀ c ∈ cs, ∀ kv ∈ pkts, kv.1 ≠ c) :
    resList cs (withPackets base pkts) ~ₚ withPackets (resList cs base) pkts := by
  induction pkts with
  | nil => exact strongBisim_refl _
  | cons kv pkts ih =>
    have hkv : ∀ c ∈ cs, ¬ FreeIn c (Proc.send kv.1 kv.2 : Proc Chan Val) := by
      intro c hc hf
      cases hf with
      | send => exact hfresh kv.1 hc kv List.mem_cons_self rfl
    have ih' := ih fun c hc x hx => hfresh c hc x (List.mem_cons_of_mem kv hx)
    calc
      resList cs ((Proc.send kv.1 kv.2).par (withPackets base pkts))
        ~ₚ (Proc.send kv.1 kv.2).par (resList cs (withPackets base pkts)) :=
          bisim_resList_par_fresh_left cs hkv
      _ ~ₚ (Proc.send kv.1 kv.2).par (withPackets (resList cs base) pkts) :=
          bisim_congr_par_right _ ih'

theorem bisim_loser_par_loser (a : Chan) :
    (loser a : Proc Chan Val).par (loser a) ~ₚ loser a :=
  bisim_rep_par_rep _

theorem bisim_loser_mem_losers {r : Chan} {rs : List Chan} (hr : r ∈ rs) :
    (losers rs : Proc Chan Val) ~ₚ (loser r).par (losers rs) := by
  obtain ⟨rs₁, rs₂, rfl⟩ := List.mem_iff_append.mp hr
  have hperm : (rs₁ ++ r :: rs₂).Perm (r :: rs₁ ++ rs₂) :=
    List.perm_middle (a := r) (l₁ := rs₁) (l₂ := rs₂)
  calc
    losers (rs₁ ++ r :: rs₂)
      ~ₚ losers (r :: rs₁ ++ rs₂) := bisim_parList_perm (hperm.map loser)
    _ = (loser r).par (losers (rs₁ ++ rs₂)) := rfl
    _ ~ₚ ((loser r).par (loser r)).par (losers (rs₁ ++ rs₂)) :=
      bisim_congr_par_left _ (bisim_loser_par_loser r).symm
    _ ~ₚ (loser r).par ((loser r).par (losers (rs₁ ++ rs₂))) := bisim_par_assoc _ _ _
    _ = (loser r).par (losers (r :: rs₁ ++ rs₂)) := rfl
    _ ~ₚ (loser r).par (losers (rs₁ ++ r :: rs₂)) :=
      bisim_congr_par_right _ (bisim_parList_perm (hperm.symm.map loser))

theorem bisim_losers_subset {rs₁ rs₂ : List Chan} (hsub : ∀ r ∈ rs₁, r ∈ rs₂) :
    (losers rs₂ : Proc Chan Val) ~ₚ (losers rs₁).par (losers rs₂) := by
  induction rs₁ with
  | nil => exact (bisim_nil_par (losers rs₂)).symm
  | cons r rs₁ ih =>
    have hr := hsub r List.mem_cons_self
    have ih' := ih fun x hx => hsub x (List.mem_cons_of_mem r hx)
    calc
      losers rs₂ ~ₚ (loser r).par (losers rs₂) := bisim_loser_mem_losers hr
      _ ~ₚ (loser r).par ((losers rs₁).par (losers rs₂)) := bisim_congr_par_right _ ih'
      _ ~ₚ ((loser r).par (losers rs₁)).par (losers rs₂) := (bisim_par_assoc _ _ _).symm

end StructuralLemmas

end Proc

section WeakBisimUpToLoss

open Proc

variable {Chan : Type u} {Val : Type v}

/-- Weak bisimilarity up to packet loss on receive channels `rs`: `p` and `q` are weakly
bisimilar when placed in parallel with packet-dropping `loser` processes on all channels in
`rs`. -/
@[expose] def WeakBisimUpToLoss (rs : List Chan) (p q : Proc Chan Val) : Prop :=
  (Proc.losers rs).par p ≈ₚ (Proc.losers rs).par q

/-- Reflexivity of weak bisimilarity up to loss. -/
@[refl]
theorem weakBisimUpToLoss_refl (rs : List Chan) (p : Proc Chan Val) :
    WeakBisimUpToLoss rs p p :=
  Proc.weakBisim_refl _

/-- Symmetry of weak bisimilarity up to loss. -/
@[symm]
theorem weakBisimUpToLoss_symm {rs : List Chan} {p q : Proc Chan Val}
    (h : WeakBisimUpToLoss rs p q) : WeakBisimUpToLoss rs q p :=
  Proc.weakBisim_symm h

/-- Transitivity of weak bisimilarity up to loss. -/
theorem weakBisimUpToLoss_trans {rs : List Chan} {p q r : Proc Chan Val}
    (h₁ : WeakBisimUpToLoss rs p q) (h₂ : WeakBisimUpToLoss rs q r) :
    WeakBisimUpToLoss rs p r :=
  Proc.weakBisim_trans h₁ h₂

/-- Weak bisimilarity implies weak bisimilarity up to loss on any channel list. -/
theorem weakBisimUpToLoss_of_weakBisim (rs : List Chan) {p q : Proc Chan Val}
    (h : p ≈ₚ q) : WeakBisimUpToLoss rs p q :=
  Proc.weakBisim_congr_par_right (Proc.losers rs) h

/-- Congruence of weak bisimilarity up to loss under parallel composition on the left. -/
theorem weakBisimUpToLoss_congr_par_left {rs : List Chan} {p q : Proc Chan Val}
    (r : Proc Chan Val) (h : WeakBisimUpToLoss rs p q) :
    WeakBisimUpToLoss rs (p.par r) (q.par r) :=
  calc
    (Proc.losers rs).par (p.par r)
      ~ₚ ((Proc.losers rs).par p).par r := (Proc.bisim_par_assoc _ _ _).symm
    _ ≈ₚ ((Proc.losers rs).par q).par r := Proc.weakBisim_congr_par_left r h
    _ ~ₚ (Proc.losers rs).par (q.par r) := Proc.bisim_par_assoc _ _ _

/-- Congruence of weak bisimilarity up to loss under parallel composition on the right. -/
theorem weakBisimUpToLoss_congr_par_right {rs : List Chan} (p : Proc Chan Val)
    {q r : Proc Chan Val} (h : WeakBisimUpToLoss rs q r) :
    WeakBisimUpToLoss rs (p.par q) (p.par r) :=
  calc
    (Proc.losers rs).par (p.par q)
      ~ₚ (Proc.losers rs).par (q.par p) := Proc.bisim_congr_par_right _ (Proc.bisim_par_comm p q)
    _ ≈ₚ (Proc.losers rs).par (r.par p) := weakBisimUpToLoss_congr_par_left p h
    _ ~ₚ (Proc.losers rs).par (p.par r) := Proc.bisim_congr_par_right _ (Proc.bisim_par_comm r p)

/-- Congruence of weak bisimilarity up to loss under channel restriction on a non-lossy
channel `a ∉ rs`. -/
theorem weakBisimUpToLoss_congr_res {rs : List Chan} {a : Chan} (ha : a ∉ rs)
    {p q : Proc Chan Val} (h : WeakBisimUpToLoss rs p q) :
    WeakBisimUpToLoss rs (p.res a) (q.res a) := by
  have hfresh : ¬ Proc.FreeIn a (Proc.losers rs : Proc Chan Val) :=
    Proc.not_freeIn_losers_of_not_mem ha
  calc
    (Proc.losers rs).par (p.res a)
      ~ₚ ((Proc.losers rs).par p).res a := (Proc.bisim_res_par_fresh_left a hfresh).symm
    _ ≈ₚ ((Proc.losers rs).par q).res a := Proc.weakBisim_congr_res a h
    _ ~ₚ (Proc.losers rs).par (q.res a) := Proc.bisim_res_par_fresh_left a hfresh

/-- Monotonicity of weak bisimilarity up to loss when enlarging the set of lossy channels. -/
theorem weakBisimUpToLoss_mono {rs₁ rs₂ : List Chan} (hsub : ∀ r ∈ rs₁, r ∈ rs₂)
    {p q : Proc Chan Val} (h : WeakBisimUpToLoss rs₁ p q) :
    WeakBisimUpToLoss rs₂ p q :=
  calc
    (Proc.losers rs₂).par p
      ~ₚ ((Proc.losers rs₁).par (Proc.losers rs₂)).par p :=
        Proc.bisim_congr_par_left p (Proc.bisim_losers_subset hsub)
    _ ~ₚ (Proc.losers rs₂).par ((Proc.losers rs₁).par p) := by
        calc
          ((Proc.losers rs₁).par (Proc.losers rs₂)).par p
            ~ₚ ((Proc.losers rs₂).par (Proc.losers rs₁)).par p :=
              Proc.bisim_congr_par_left p (Proc.bisim_par_comm _ _)
          _ ~ₚ (Proc.losers rs₂).par ((Proc.losers rs₁).par p) := Proc.bisim_par_assoc _ _ _
    _ ≈ₚ (Proc.losers rs₂).par ((Proc.losers rs₁).par q) :=
        Proc.weakBisim_congr_par_right _ h
    _ ~ₚ ((Proc.losers rs₁).par (Proc.losers rs₂)).par q := by
        calc
          (Proc.losers rs₂).par ((Proc.losers rs₁).par q)
            ~ₚ ((Proc.losers rs₂).par (Proc.losers rs₁)).par q := (Proc.bisim_par_assoc _ _ _).symm
          _ ~ₚ ((Proc.losers rs₁).par (Proc.losers rs₂)).par q :=
              Proc.bisim_congr_par_left q (Proc.bisim_par_comm _ _)
    _ ~ₚ (Proc.losers rs₂).par q :=
        Proc.bisim_congr_par_left q (Proc.bisim_losers_subset hsub).symm

end WeakBisimUpToLoss
end CslibFrontier.Languages.AsyncChannel
