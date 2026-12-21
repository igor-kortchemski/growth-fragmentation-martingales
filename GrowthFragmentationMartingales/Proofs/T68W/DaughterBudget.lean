/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.DaughterHeight

public section

open PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68W

open T68 T68R

private theorem leftFace_pow {m : BMap} (d : m.Dart) (n : ℕ) :
    m.leftFace ((m.face ^ n) d) = m.leftFace d :=
  Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _)).symm

private theorem daughter_countP_lt {m : BMap} (hm : HasFiniteApproximants m)
    {n : ℕ} {d : m.Dart} (hd : layerAlgorithm.next m (layerAlgorithm.explore m n) = some d)
    {c b : List m.Dart} (hdc : d ∈ c)
    (hb : b ∈ peelHole (layerAlgorithm.explore m n).faces d (after d c)) :
    let low : m.Dart → Bool := fun a => decide (boundarySideHeight m a = boundarySideHeight m d)
    b.countP low < c.countP low := by
  dsimp only
  let low : m.Dart → Bool := fun a => decide (boundarySideHeight m a = boundarySideHeight m d)
  let e := layerAlgorithm.explore m n
  let l := after d c
  have hp := List.Perm.countP_eq low
    (show (d :: l).Perm c by rw [cons_after hdc]; exact List.rotate_perm _ _)
  have hc' : c.countP low = l.countP low + 1 := by
    simpa [low, List.countP_cons] using hp.symm
  change b.countP low < c.countP low
  suffices h : b.countP low ≤ l.countP low by omega
  change b ∈ peelHole e.faces d l at hb
  unfold peelHole at hb
  split at hb
  · have H := (List.mem_filter.mp hb).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    rcases H with rfl | rfl
    · exact (List.takeWhile_sublist _).countP_le
    · exact ((List.drop_sublist _ _).trans (List.dropWhile_sublist _)).countP_le
  · rename_i hnew
    rw [List.mem_singleton] at hb
    let a := (List.range (Function.minimalPeriod m.face d - 1)).map
      (fun i => m.edge ((m.face ^ (Function.minimalPeriod m.face d - 1 - i)) d))
    change b = a ++ l at hb
    have hz : a.countP low = 0 := by
      apply List.countP_eq_zero.mpr
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      have hh := faceHeight_discovery (explore_reachable layerAlgorithm m n) hnew
        (layerAlgorithm_next_min_height_of_approximants m hm n hd)
      change ¬ decide (faceHeight m.toRootedMap
        (m.leftFace (m.edge (m.edge ((m.face ^ _) d)))) = boundarySideHeight m d) = true
      rw [m.edge_edge,leftFace_pow,hh]
      simp [boundarySideHeight]
    rw [hb,List.countP_append,hz,zero_add]

/-- Number of own peels of the selected daughter before the given global
elapsed time, excluding interleaved peels in other holes. -/
@[expose] noncomputable def daughterPeels (m : BMap) (birth slot : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    daughterPeels m birth slot i +
      if ∃ b d, daughterAt layerAlgorithm m birth slot i = some b ∧
        layerAlgorithm.next m (layerAlgorithm.explore m (birth+i)) = some d ∧ d ∈ b
      then 1 else 0

/-- A partial layer uses at most the initial number of sides at the
birth height, even when other frontier holes are peeled between hits. -/
theorem daughterPeels_le_initialLowSides {m : BMap} (hm : HasFiniteApproximants m)
    {t slot k j : ℕ} {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    (hs : DaughterLayerStop (t+1) slot (boundarySideHeight m d) m k j)
    {b : List m.Dart} (hb : daughterAt layerAlgorithm m (t+1) slot 0 = some b) :
    daughterPeels m (t+1) slot k ≤
      b.countP (fun a => decide (boundarySideHeight m a = boundarySideHeight m d)) := by
  let A := layerAlgorithm
  let r := boundarySideHeight m d
  let low : m.Dart → Bool := fun a => decide (boundarySideHeight m a = r)
  let D := daughterAt A m (t+1) slot
  let E (i : ℕ) := A.explore m (t+1+i)
  let P := daughterPeels m (t+1) slot
  have he (i : ℕ) {c : List m.Dart} (hc : D i = some c) {a : m.Dart} (ha : a ∈ c) :
      exploredHeight (E i) (m.edge a) = (boundarySideHeight m a : WithTop ℕ) := by
    let F := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m (t+1+i))
    exact exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m hm (t+1+i) _
      (F.right_side c (daughterAt_mem A m (t+1) slot i hc) a ha))
  have hlo : LayerSettled r (E 0) := by
    intro c hc a ha
    have H := (peel_daughter_height_band hm hd hc a ha).1
    let F := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m (t+1))
    rw [exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m hm (t+1) _
      (F.right_side c hc a ha))]
    exact WithTop.coe_le_coe.mpr H
  obtain ⟨c,hc,_,_,hprev⟩ := hs
  have H (i : ℕ) (hi : i ≤ k) (v : List m.Dart) (hv : D i = some v) :
      P i + v.countP low ≤ b.countP low := by
    induction i generalizing v with
    | zero =>
      have he := Option.some.inj (hv.symm.trans hb)
      subst v
      change 0 + b.countP low ≤ b.countP low
      simp
    | succ i ih =>
      obtain ⟨w,a,hw,ha,hl⟩ := hprev i (by omega)
      have hi' := ih (by omega) w hw
      have hwl := daughterAt_mem A m (t+1) slot i hw
      rw [he i hw ha] at hl
      have hl' : boundarySideHeight m a ≤ r := WithTop.coe_le_coe.mp hl
      have hv' := hv
      change daughterAt A m (t+1) slot (i+1) = some v at hv'
      simp only [daughterAt, show daughterAt A m (t+1) slot i = some w from hw, Option.bind_some] at hv'
      cases hn : A.next m (E i) with
      | none =>
        have hnone : ¬ ∃ b d, D i = some b ∧ A.next m (E i) = some d ∧ d ∈ b := by simp [hn]
        simp only [show A.next m (A.explore m (t+1+i)) = none from hn] at hv'
        have hvw := Option.some.inj hv'
        subst v
        change (P i + (if _ then 1 else 0)) + w.countP low ≤ b.countP low
        rw [ite_eq_right hnone, Nat.add_zero]
        exact hi'
      | some z =>
        have hn' : A.next m (A.explore m (t+1+i)) = some z := hn
        simp only [hn'] at hv'
        by_cases hzw : z ∈ w
        · rw [ite_eq_left hzw] at hv'
          obtain ⟨s,hs,hzs⟩ := A.mem_hole m _ z hn
          have hg := layerSettled_mono_time hm (show t+1+0 ≤ t+1+i by omega) hlo s hs z hzs
          let F := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m (t+1+i))
          rw [exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m hm (t+1+i) _
            (F.right_side s hs z hzs))] at hg
          have hz : boundarySideHeight m z = r := le_antisymm
            ((layerAlgorithm_next_min_height_of_approximants m hm _ hn' w hwl a ha).trans hl')
            (WithTop.coe_le_coe.mp hg)
          have hh := daughter_countP_lt hm hn' hzw (List.mem_of_find?_eq_some hv')
          simp only [hz] at hh
          change v.countP low < w.countP low at hh
          have hhit : ∃ b d, D i = some b ∧ A.next m (E i) = some d ∧ d ∈ b :=
            ⟨w,z,hw,hn,hzw⟩
          change (P i + (if _ then 1 else 0)) + v.countP low ≤ b.countP low
          rw [ite_eq_left hhit]
          omega
        · rw [ite_eq_right hzw, Option.some.injEq] at hv'
          subst v
          have hnone : ¬ ∃ b d, D i = some b ∧ A.next m (E i) = some d ∧ d ∈ b := by
            rintro ⟨b,d,hb,hd,hdb⟩
            exact hzw ((Option.some.inj (hn.symm.trans hd)).symm ▸
              ((Option.some.inj (hb.symm.trans hw)) ▸ hdb))
          change (P i + (if _ then 1 else 0)) + w.countP low ≤ b.countP low
          rw [ite_eq_right hnone, Nat.add_zero]
          exact hi'
  exact (Nat.le_add_right _ _).trans (H k le_rfl c hc)

end GrowthFragmentationMartingales.T68W
