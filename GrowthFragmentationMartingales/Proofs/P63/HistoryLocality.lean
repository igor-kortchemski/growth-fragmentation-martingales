/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.Replay
public import PlanarMapsGrowthFragmentations.Proofs.Proposition3InfiniteHistory

@[expose] public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles UIPT
open scoped Classical

namespace GrowthFragmentationMartingales.P63

/-- An explored-state isomorphism gives the side embedding used for replay. -/
theorem sideEmbedding_of_isIso {m u : BMap} {e : WithHoles m.toRootedMap}
    {s : WithHoles u.toRootedMap} {f : m.Dart → u.Dart} (hf : IsIso f e s) :
    SideEmbedding e f :=
  ⟨hf.bijOn.injOn, hf.root, hf.face, fun d hd =>
    hf.edge d hd.1 fun c hc hb => hd.2.2 (List.mem_flatten.mpr ⟨c, hc, hb⟩)⟩

private theorem exists_near_of_steps {m : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} (h : Frontier e) (d : m.Dart)
    (hd : Relation.ReflTransGen (GluedStep e) (m.edge m.root) d) :
    d ∈ e.sides ∧ ∃ r : ℕ, ∀ (u : BMap) (f : m.Dart → u.Dart), SideEmbedding e f →
      f d ∈ near u.toRootedMap r := by
  induction hd with
  | refl =>
    refine ⟨h.valid.external, 1, fun u f hf => ?_⟩
    rw [hf.root]
    exact edge_near_succ (root_near u.toRootedMap 0)
  | @tail a d _ hstep ih =>
    obtain ⟨ha, r, hr⟩ := ih
    rcases hstep with hface | ⟨hedge, hgl⟩
    · subst d
      refine ⟨face_mem_sides.mpr ha, r + 1, fun u f hf => ?_⟩
      rw [hf.face a ha]
      exact vertex_near (edge_near_succ (hr u f hf))
    · subst d
      refine ⟨((isGlued_edge h a).mpr hgl).1, r + 1, fun u f hf => ?_⟩
      rw [hf.edge a hgl]
      exact edge_near_succ (hr u f hf)

/-- In every completion, all explored darts lie in a ball of a single
radius depending only on the finite explored reference state. -/
theorem exists_exploredSides_near {m : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} (h : Frontier e) :
    ∃ r : ℕ, ∀ (u : BMap) (f : m.Dart → u.Dart), SideEmbedding e f →
      MapsTo f e.sides (near u.toRootedMap r) := by
  have H (d : e.sides) := (exists_near_of_steps h d.val (h.connected _ d.property)).2
  choose r hr using H
  let : Fintype e.sides := Fintype.ofFinite _
  refine ⟨Finset.univ.sup r, fun u f hf d hd => ?_⟩
  let a : e.sides := ⟨d, hd⟩
  exact near_mono (Finset.le_sup (f := r) (Finset.mem_univ a)) (hr a u f hf)

theorem sideEmbedding_ballIso {m u v : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} (h : Frontier e) {f : m.Dart → u.Dart}
    (hf : SideEmbedding e f) {r : ℕ} (hn : MapsTo f e.sides (near u.toRootedMap (r + 1)))
    (F : BallIso (r + 1) u.toRootedMap v.toRootedMap) :
    SideEmbedding e (F.darts ∘ f) := by
  refine ⟨fun a ha b hb he => hf.inj ha hb (F.bij.injOn (hn ha) (hn hb) he), ?_, ?_, ?_⟩
  · change F.darts (f (m.edge m.root)) = v.edge v.root
    rw [hf.root, ← F.root]
    exact Proposition3Infinite.edge_map F (root_near u.toRootedMap _) (by
      rw [← hf.root]
      exact hn h.valid.external)
  · intro d hd
    change F.darts (f (m.face d)) = v.face (F.darts (f d))
    rw [hf.face d hd]
    have hn' : u.edge (f d) ∈ near u.toRootedMap (r + 1) := by
      have hh := hn (face_mem_sides.mpr hd)
      rw [hf.face d hd] at hh
      have H : u.vertex.symm (u.face (f d)) ∈ near u.toRootedMap (r + 1) := by
        simpa only [near, mem_ofPred_eq, origin_vertex_symm] using hh
      change u.vertex.symm (u.vertex (u.edge (f d))) ∈ near u.toRootedMap (r + 1) at H
      rwa [Equiv.symm_apply_apply] at H
    change F.darts (u.vertex (u.edge (f d))) = v.vertex (v.edge (F.darts (f d)))
    rw [F.vertex _ hn', Proposition3Infinite.edge_map F (hn hd) hn']
  · intro d hd
    change F.darts (f (m.edge d)) = v.edge (F.darts (f d))
    have hne := hn ((isGlued_edge h d).mpr hd).1
    rw [hf.edge d hd] at hne ⊢
    exact Proposition3Infinite.edge_map F (hn hd.1) hne

/-- Agreement on one fixed ball preserves the explored-state event. The
radius is uniform over all completions of the given finite state. -/
theorem exploreEvent_ball_invariant (A : EdgePeelingAlgorithm) (m : BMap) [Finite m.Dart]
    (n : ℕ) :
    ∃ r, ∀ u v : BMap, u.toRootedMap.AgreeUpTo r v.toRootedMap →
      ((A.explore m n).Same (A.explore u n) ↔ (A.explore m n).Same (A.explore v n)) := by
  let h := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  obtain ⟨r, hr⟩ := exists_exploredSides_near h
  have step {u v : BMap} (F : BallIso (r + 1) u.toRootedMap v.toRootedMap)
      (hu : (A.explore m n).Same (A.explore u n)) :
      (A.explore m n).Same (A.explore v n) := by
    obtain ⟨f, hf⟩ := hu
    have H := sideEmbedding_of_isIso hf
    have hn : MapsTo f (A.explore m n).sides (near u.toRootedMap (r + 1)) :=
      fun d hd => near_mono (Nat.le_succ r) (hr u f H hd)
    have hF := sideEmbedding_ballIso h H hn F
    exact ⟨F.darts ∘ f, (replay_image A (perimeter_pos m) hF n le_rfl).symm ▸
      hF.image_iso subset_rfl le_rfl h⟩
  refine ⟨r + 1, fun u v hUV => ?_⟩
  obtain ⟨F⟩ := BallIso.nonempty_iff.mpr hUV
  exact ⟨step F, step F.symm⟩

end GrowthFragmentationMartingales.P63
