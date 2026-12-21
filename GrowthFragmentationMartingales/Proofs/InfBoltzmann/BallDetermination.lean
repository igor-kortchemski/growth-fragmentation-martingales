/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.Histories
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.BallLimits

public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.UIPT
open RootedMap WithHoles

namespace GrowthFragmentationMartingales.InfBoltzmann

open P63

theorem near_of_origin_eq {T : RootedMap} {d e : T.Dart} {r : ℕ}
    (hd : d ∈ near T r) (he : T.origin d = T.origin e) : e ∈ near T r := by
  change T.graph.dist (T.origin T.root) (T.origin e) ≤ r
  rwa [← he]

theorem near_predecessor {T : RootedMap} {r : ℕ} {d : T.Dart} (hd : d ∈ near T (r + 1)) :
    ∃ a ∈ near T r, T.origin a = T.origin d ∨ T.origin (T.edge a) = T.origin d := by
  obtain ⟨w, hw⟩ := (reachable_origin T d).exists_walk_length_eq_dist
  have H {x y : T.Vertex} (w : T.graph.Walk x y) (hx : x = T.origin T.root)
      (hy : y = T.origin d) (hlen : w.length ≤ r + 1) :
      ∃ a ∈ near T r, T.origin a = T.origin d ∨ T.origin (T.edge a) = T.origin d := by
    induction w using SimpleGraph.Walk.concatRec with
    | Hnil => exact ⟨T.root, root_near T r, Or.inl (hx.symm.trans hy)⟩
    | Hconcat w h _ =>
      rw [SimpleGraph.Walk.length_concat] at hlen
      obtain ⟨a, ha, ha'⟩ := BallIso.adj_darts h
      refine ⟨a, ?_, Or.inr (ha'.trans hy)⟩
      change T.graph.dist (T.origin T.root) (T.origin a) ≤ r
      rw [ha, ← hx]
      exact (SimpleGraph.dist_le w).trans (by omega)
  exact H w rfl rfl (hw.trans_le hd)

private theorem vertex_pow_exists {T : RootedMap} {d a : T.Dart} (h : T.origin d = T.origin a) :
    ∃ n : ℕ, (T.vertex ^ n) d = a := by
  let S := {v | T.vertex.SameCycle d v}
  have hc : T.vertex.IsCycleOn S :=
    ⟨T.vertex.bijOn (fun _ => Equiv.Perm.sameCycle_apply_right),
      fun _ h₁ _ h₂ => (show T.vertex.SameCycle d _ from h₁).symm.trans h₂⟩
  exact hc.exists_pow_eq' (T.locallyFinite d) (.refl _ _) (Quotient.exact h)

/-- Once every dart incident to the radius-`r` vertex neighborhood has
been glued, any completion of the explored state has the same rooted ball. -/
theorem ballIso_data_of_glued_neighborhood {m u : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} (he : EdgeReachable e) (r : ℕ)
    (hgl : ∀ d ∈ near m.toRootedMap r, IsGlued e d)
    {e' : WithHoles u.toRootedMap} {f : m.Dart → u.Dart} (hf : IsIso f e e') :
    BijOn f (near m.toRootedMap r) (near u.toRootedMap r) ∧ f m.root = u.root ∧
      (∀ d ∈ near m.toRootedMap r, f (m.vertex d) = u.vertex (f d)) ∧
      (∀ d ∈ near m.toRootedMap r, ∀ a ∈ near m.toRootedMap r,
        m.edge d = a ↔ u.edge (f d) = f a) := by
  have H := sideEmbedding_of_isIso hf
  have hfront := frontier_of_reachable (perimeter_pos m) he
  have hside {d} (hd : d ∈ near m.toRootedMap r) : d ∈ e.sides := (hgl d hd).1
  have hroot : f m.root = u.root := by
    have hh := H.edge _ (hgl _ (root_near _ _))
    rw [H.root] at hh
    exact u.edge.injective hh.symm
  have hv (d) (hd : d ∈ near m.toRootedMap r) : f (m.vertex d) = u.vertex (f d) := by
    have hs := ((isGlued_edge hfront d).mpr (hgl d hd)).1
    have heq : m.face (m.edge d) = m.vertex d := by
      change m.vertex (m.edge (m.edge d)) = _
      rw [m.edge_edge]
    rw [← heq, H.face _ hs, H.edge _ (hgl d hd)]
    change u.vertex (u.edge (u.edge (f d))) = _
    rw [u.edge_edge]
  have hpow (d) (hd : d ∈ near m.toRootedMap r) (n : ℕ) :
      f ((m.vertex ^ n) d) = (u.vertex ^ n) (f d) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        hv _ (near_of_origin_eq hd (Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _)))), ih]
  have horigin {d a} (hd : d ∈ near m.toRootedMap r) (ha : m.origin d = m.origin a) :
      u.origin (f d) = u.origin (f a) := by
    obtain ⟨n, rfl⟩ := vertex_pow_exists ha
    rw [hpow _ hd]
    exact Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _))
  have hlift {d} (hd : d ∈ near m.toRootedMap r) {a} (ha : u.origin (f d) = u.origin a) :
      ∃ b, m.origin d = m.origin b ∧ f b = a := by
    obtain ⟨n, hn⟩ := vertex_pow_exists ha
    exact ⟨(m.vertex ^ n) d, Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _)),
      (hpow _ hd n).trans hn⟩
  have hb (s : ℕ) (hs : s ≤ r) : BijOn f (near m.toRootedMap s) (near u.toRootedMap s) := by
    induction s with
    | zero =>
      refine ⟨?_, H.inj.mono (fun _ hd => hside (near_mono hs hd)), ?_⟩
      · intro a ha
        have ha' : m.origin m.root = m.origin a :=
          (reachable_origin _ a).dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ha)
        have hnr : f m.root ∈ near u.toRootedMap 0 := by rw [hroot]; exact root_near _ _
        exact near_of_origin_eq hnr (horigin (root_near _ _) ha')
      · intro a ha
        have ha' : u.origin (f m.root) = u.origin a := by
          rw [hroot]
          exact (reachable_origin _ a).dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ha)
        obtain ⟨b, hb, rfl⟩ := hlift (root_near _ _) ha'
        exact ⟨b, near_of_origin_eq (root_near _ _) hb, rfl⟩
    | succ s ih =>
      have h := ih (Nat.le_of_succ_le hs)
      refine ⟨?_, H.inj.mono (fun _ hd => hside (near_mono hs hd)), ?_⟩
      · intro a ha
        obtain ⟨d, hd, heq | heq⟩ := near_predecessor ha
        · exact near_of_origin_eq (near_mono (Nat.le_succ s) (h.mapsTo hd))
            (horigin (near_mono (by omega) hd) heq)
        · have hd' := edge_near_succ hd
          have hg := H.edge _ (hgl d (near_mono (by omega) hd))
          have hnd := edge_near_succ (h.mapsTo hd)
          rw [← hg] at hnd
          exact near_of_origin_eq hnd (horigin (near_mono hs hd') heq)
      · intro a ha
        obtain ⟨d, hd, heq | heq⟩ := near_predecessor ha
        · obtain ⟨b, hb, rfl⟩ := h.surjOn hd
          obtain ⟨e, he, rfl⟩ := hlift (near_mono (by omega) hb) heq
          exact ⟨e, near_of_origin_eq (near_mono (Nat.le_succ s) hb) he, rfl⟩
        · obtain ⟨b, hb, rfl⟩ := h.surjOn hd
          rw [← H.edge _ (hgl b (near_mono (by omega) hb))] at heq
          have hn := edge_near_succ hb
          obtain ⟨e, he, rfl⟩ := hlift (near_mono hs hn) heq
          exact ⟨e, near_of_origin_eq hn he, rfl⟩
  refine ⟨hb r le_rfl, hroot, hv, fun d hd a ha => ?_⟩
  rw [← H.edge _ (hgl d hd)]
  exact ⟨congrArg f, H.inj ((isGlued_edge hfront d).mpr (hgl d hd)).1 (hside ha)⟩

/-- Once every dart incident to the radius-`r` vertex neighborhood has
been glued, any completion of the explored state has the same rooted ball. -/
theorem agreeUpTo_of_glued_neighborhood {m u : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} (he : EdgeReachable e) (r : ℕ)
    (hgl : ∀ d ∈ near m.toRootedMap r, IsGlued e d)
    {e' : WithHoles u.toRootedMap} (hiso : e.Same e') :
    m.toRootedMap.AgreeUpTo r u.toRootedMap := by
  obtain ⟨f, hf⟩ := hiso
  exact ⟨f, ballIso_data_of_glued_neighborhood he r hgl hf⟩

/-- The isomorphism of explored states preserves the glued edges. -/
theorem isGlued_image_of_iso {m u : BMap} [Finite m.Dart] [Finite u.Dart]
    {e : WithHoles m.toRootedMap} {s : WithHoles u.toRootedMap}
    (h : Frontier e) (h' : Frontier s) {f : m.Dart → u.Dart} (hf : IsIso f e s)
    {d : m.Dart} (hd : IsGlued e d) : IsGlued s (f d) := by
  apply (isGlued_iff h' (hf.bijOn.mapsTo hd.1)).mpr
  intro hm
  have hflat : s.holes.flatten = e.holes.flatten.map (across f) := by
    rw [hf.holes]
    generalize e.holes = l
    induction l with
    | nil => rfl
    | cons c l ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
  rw [hflat] at hm
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
  obtain ⟨c, hc, hac⟩ := List.mem_flatten.mp ha
  have he' : f (m.edge a) = f d :=
    u.edge.injective he
  have heq := hf.bijOn.injOn (h.valid.right_side c hc a hac) hd.1 he'
  exact hd.2.2 (by rw [← heq, m.edge_edge]; exact ha)

/-- A glued neighborhood is preserved across histories with the same
exploration state. -/
theorem glued_neighborhood_of_same {m u : BMap} [Finite m.Dart] [Finite u.Dart]
    {e : WithHoles m.toRootedMap} {s : WithHoles u.toRootedMap}
    (he : EdgeReachable e) (hs : EdgeReachable s) {r : ℕ}
    (hg : ∀ d ∈ near m.toRootedMap r, IsGlued e d) (h : e.Same s) :
    ∀ d ∈ near u.toRootedMap r, IsGlued s d := by
  obtain ⟨f, hf⟩ := h
  have hmaps := (ballIso_data_of_glued_neighborhood he r hg hf).1.surjOn
  intro d hd
  obtain ⟨a, ha, rfl⟩ := hmaps hd
  exact isGlued_image_of_iso (frontier_of_reachable (perimeter_pos m) he)
    (frontier_of_reachable (perimeter_pos u) hs) hf (hg a ha)

/-- Once a neighborhood is glued, the current finite history bounds the
radii needed to see the incident face cycles in all of its completions. -/
theorem exists_face_window_of_glued_neighborhood {m : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} (he : EdgeReachable e) (s : ℕ)
    (hg : ∀ d ∈ near m.toRootedMap s, IsGlued e d) :
    ∃ r ≥ s, ∀ (u : BMap) [Finite u.Dart] {t : WithHoles u.toRootedMap} (_ht : EdgeReachable t),
      e.Same t → ∀ d ∈ near u.toRootedMap s, FaceVisible u.toRootedMap r d := by
  obtain ⟨R, hR⟩ := exists_exploredSides_near (frontier_of_reachable (perimeter_pos m) he)
  refine ⟨max s (R + 1), le_max_left _ _, ?_⟩
  intro u hfin t ht hsame d hd a ha
  have hd' := glued_neighborhood_of_same he ht hg hsame d hd
  obtain ⟨f, hf⟩ := hsame
  have heq : u.leftFace d = u.leftFace a := Quotient.sound ha
  have hside : a ∈ t.sides := by
    change u.leftFace a ∈ t.faces
    rw [← heq]
    exact hd'.1
  obtain ⟨b, hb, rfl⟩ := hf.bijOn.surjOn hside
  have hnear := hR u f (sideEmbedding_of_isIso hf) hb
  exact ⟨near_mono (by omega) hnear, near_mono (le_max_right _ _) (edge_near_succ hnear)⟩

/-- A glued neighborhood certifies a whole cylinder uniformly over
completions of the history. -/
theorem historyEvent_subset_cylinder (A : EdgePeelingAlgorithm) {ℓ : ℕ}
    (n r : ℕ) (x : allMapClasses ℓ)
    (hgl : ∀ d ∈ near (Quotient.out x.val).toRootedMap r,
      IsGlued (A.explore (Quotient.out x.val) n) d) :
    historyEvent A n x ⊆ mapCylinder r (Quotient.out x.val) := by
  let : Finite (Quotient.out x.val).Dart := allMapClasses_out_finite x
  intro u hu
  exact agreeUpTo_of_glued_neighborhood (explore_reachable A _ _) r hgl hu

theorem visible_neighborhood_of_agree {m u : BMap} {s r : ℕ} (hs : s ≤ r)
    (h : m.toRootedMap.AgreeUpTo r u.toRootedMap)
    (hv : ∀ d ∈ near m.toRootedMap s, FaceVisible m.toRootedMap r d) :
    ∀ d ∈ near u.toRootedMap s, FaceVisible u.toRootedMap r d := by
  obtain ⟨f⟩ := BallIso.nonempty_iff.mpr h
  intro d hd
  have hc := faceVisible_of_ballIso f (hv _ (f.symm.mapsTo_near hs hd))
  rwa [f.darts_symm_apply (near_mono hs hd)] at hc

/-- If a history has glued a large enough ball and that ball displays all
faces meeting a smaller neighborhood, every completion meets the finite
window condition at those radii. -/
theorem historyEvent_subset_closedFaceBalls (A : EdgePeelingAlgorithm) {ℓ : ℕ}
    (n : ℕ) {s r : ℕ} (hs : s ≤ r) (x : allMapClasses ℓ)
    (hgl : ∀ d ∈ near (Quotient.out x.val).toRootedMap r,
      IsGlued (A.explore (Quotient.out x.val) n) d)
    (hv : ∀ d ∈ near (Quotient.out x.val).toRootedMap s,
      FaceVisible (Quotient.out x.val).toRootedMap r d) :
    historyEvent A n x ⊆ Quotient.mk (P63.allBallSetoid (r + 1)) ⁻¹' closedFaceBalls s r := by
  intro u hu
  let b : Ball (r + 1) := Quotient.mk (P63.allBallSetoid (r + 1)) u
  have hb : u.toRootedMap.AgreeUpTo (r + 1) b.out.toRootedMap :=
    Quotient.exact (s := P63.allBallSetoid (r + 1)) (Quotient.out_eq b).symm
  have hu' := historyEvent_subset_cylinder A n r x hgl hu
  exact visible_neighborhood_of_agree hs
    ((agreeUpTo_equivalence r).trans hu' (agreeUpTo_mono (Nat.le_succ r) hb)) hv

end GrowthFragmentationMartingales.InfBoltzmann
