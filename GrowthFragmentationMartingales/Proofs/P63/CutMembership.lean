/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.CutGeometry

@[expose] public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles UIPT
open scoped Classical

namespace GrowthFragmentationMartingales.P63

/-- For a cut, the left face at the reverse dart is determined by the
two boundary flags and the left face at the original dart. -/
theorem inside_edge_iff {m : BMap} {e : WithHoles m.toRootedMap} (h : CutGeometry e)
    {c : List m.Dart} (hc : c ∈ e.holes) (d : m.Dart) :
    m.leftFace (m.edge d) ∈ m.inside c ↔
      (m.edge d ∈ c ∧ d ∉ c) ∨ (m.edge d ∉ c ∧ d ∉ c ∧ m.leftFace d ∈ m.inside c) := by
  by_cases hd : d ∈ c
  · have H : m.leftFace (m.edge d) ∉ m.inside c :=
      disjoint_left.mp (h.separated.disjoint h.frontier hc) (h.frontier.valid.right_side c hc d hd)
    simp [hd, H]
  · by_cases he : m.edge d ∈ c
    · have H : m.leftFace (m.edge d) ∈ m.inside c :=
        leftFace_mem_inside he (by rwa [m.edge_edge])
      simp [hd, he, H]
    · simp only [hd, he, not_false_eq_true, false_and, true_and, false_or]
      refine ⟨fun hh => ?_, fun hh => leftFace_edge_mem_inside hh hd he⟩
      simpa only [m.edge_edge] using
        leftFace_edge_mem_inside hh he (by rwa [m.edge_edge])

/-- The cut membership of each dart in an inner ball is determined by
the larger ambient ball and the ordered boundary. -/
theorem inside_iff_of_ballIso {u v : BMap} {e : WithHoles u.toRootedMap} {s : WithHoles v.toRootedMap}
    (hu : CutGeometry e) (hv : CutGeometry s) {c : List u.Dart} (hc : c ∈ e.holes)
    {R : ℕ} (F : BallIso (R + 1) u.toRootedMap v.toRootedMap)
    (hc' : c.map F.darts ∈ s.holes) (hn : ∀ a ∈ c, a ∈ near u.toRootedMap (R + 1))
    {d : u.Dart} (hd : d ∈ near u.toRootedMap R) :
    u.leftFace d ∈ u.inside c ↔ v.leftFace (F.darts d) ∈ v.inside (c.map F.darts) := by
  let P (a : u.Dart) :=
    u.leftFace a ∈ u.inside c ↔ v.leftFace (F.darts a) ∈ v.inside (c.map F.darts)
  have hcmap {a : u.Dart} (ha : a ∈ near u.toRootedMap (R + 1)) :
      F.darts a ∈ c.map F.darts ↔ a ∈ c := by
    constructor
    · intro hm
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
      exact F.bij.injOn (hn b hb) ha he ▸ hb
    · exact fun hm => List.mem_map.mpr ⟨a, hm, rfl⟩
  have hedge {a : u.Dart} (ha : a ∈ near u.toRootedMap (R + 1))
      (he : u.edge a ∈ near u.toRootedMap (R + 1)) (h : P a) : P (u.edge a) := by
    change (u.leftFace a ∈ u.inside c) ↔ (v.leftFace (F.darts a) ∈ v.inside (c.map F.darts)) at h
    change (u.leftFace (u.edge a) ∈ u.inside c) ↔ _
    rw [Proposition3Infinite.edge_map F ha he, inside_edge_iff hu hc, inside_edge_iff hv hc',
      ← Proposition3Infinite.edge_map F ha he, hcmap ha, hcmap he, h]
  have hroot : P u.root := by
    have hr := root_near u.toRootedMap R
    have h : P (u.edge u.root) := by
      change (u.externalFace ∈ u.inside c) ↔ _
      rw [Proposition3Infinite.edge_map F (root_near u.toRootedMap _) (edge_near_succ hr), F.root]
      change _ ↔ v.externalFace ∈ v.inside (c.map F.darts)
      exact iff_of_false
        (disjoint_left.mp (hu.separated.disjoint hu.frontier hc) hu.frontier.valid.external)
        (disjoint_left.mp (hv.separated.disjoint hv.frontier hc') hv.frontier.valid.external)
    simpa only [u.edge_edge] using hedge (edge_near_succ hr) (by rw [u.edge_edge]; exact root_near u.toRootedMap _) h
  have hvert {a : u.Dart} (ha : a ∈ near u.toRootedMap R) (h : P a) : P (u.vertex a) := by
    have ha' := near_mono (Nat.le_succ R) ha
    have he := edge_near_succ ha
    have H := hedge ha' he h
    change (u.leftFace (u.vertex a) ∈ u.inside c) ↔ _
    rw [F.vertex _ ha', K5Potential.leftFace_vertex, K5Potential.leftFace_vertex,
      ← Proposition3Infinite.edge_map F ha' he]
    exact H
  refine near_induction (P := P) hroot ?_ ?_ hd
  · intro a b ha hab h
    let V : Set u.Dart := {x | u.vertex.SameCycle a x}
    have hV : u.vertex.IsCycleOn V :=
      ⟨u.vertex.bijOn (fun a => Equiv.Perm.sameCycle_apply_right),
        fun _ h₁ _ h₂ => (show u.vertex.SameCycle a _ from h₁).symm.trans h₂⟩
    obtain ⟨k, rfl⟩ := hV.exists_pow_eq' (u.locallyFinite a) (.refl _ _) hab
    have H (k : ℕ) : (u.vertex ^ k) a ∈ near u.toRootedMap R ∧ P ((u.vertex ^ k) a) := by
      induction k with
      | zero => exact ⟨ha, h⟩
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ⟨vertex_near ih.1, hvert ih.1 ih.2⟩
    exact (H _).2
  · intro a ha he h
    exact hedge (near_mono (Nat.le_succ R) ha) (near_mono (Nat.le_succ R) he) h

/-- The retained dart set agrees on the inner ambient ball. -/
theorem cutDartSet_iff_of_ballIso {u v : BMap} {e : WithHoles u.toRootedMap} {s : WithHoles v.toRootedMap}
    (hu : CutGeometry e) (hv : CutGeometry s) {c : List u.Dart} (hc : c ∈ e.holes)
    {R : ℕ} (F : BallIso (R + 1) u.toRootedMap v.toRootedMap)
    (hc' : c.map F.darts ∈ s.holes) (hn : ∀ a ∈ c, a ∈ near u.toRootedMap (R + 1))
    {d : u.Dart} (hd : d ∈ near u.toRootedMap R) :
    d ∈ cutDartSet u.toRootedMap c ↔ F.darts d ∈ cutDartSet v.toRootedMap (c.map F.darts) := by
  have h1 := inside_iff_of_ballIso hu hv hc F hc' hn hd
  have he := edge_near_succ hd
  have h2 : u.edge d ∈ c ↔ F.darts (u.edge d) ∈ c.map F.darts := by
    refine ⟨fun hm => List.mem_map.mpr ⟨_, hm, rfl⟩, ?_⟩
    intro hm
    obtain ⟨a, ha, heq⟩ := List.mem_map.mp hm
    exact F.bij.injOn (hn a ha) he heq ▸ ha
  change (_ ∨ _) ↔ (_ ∨ v.edge (F.darts d) ∈ c.map F.darts)
  rw [← Proposition3Infinite.edge_map F (near_mono (Nat.le_succ R) hd) he]
  exact or_congr h1 h2

end GrowthFragmentationMartingales.P63
