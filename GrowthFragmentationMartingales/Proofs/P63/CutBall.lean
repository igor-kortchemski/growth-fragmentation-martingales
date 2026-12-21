/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.CutMembership

@[expose] public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles UIPT PercolationLooptrees PercolationLooptrees.Proofs.SubmapPlanar
open scoped Classical

namespace GrowthFragmentationMartingales.P63

private theorem near_congr_origin {T : RootedMap} {d e : T.Dart} {r : ℕ}
    (hd : d ∈ near T r) (he : T.origin d = T.origin e) : e ∈ near T r := by
  change T.graph.dist (T.origin T.root) (T.origin e) ≤ r
  rwa [← he]

private theorem near_predecessor {W : RootedMap} {r : ℕ} {d : W.Dart} (hd : d ∈ near W (r + 1)) :
    ∃ a ∈ near W r, W.origin a = W.origin d ∨ W.origin (W.edge a) = W.origin d := by
  obtain ⟨w, hw⟩ := (reachable_origin W d).exists_walk_length_eq_dist
  have H {x y : W.Vertex} (w : W.graph.Walk x y) (hx : x = W.origin W.root)
      (hy : y = W.origin d) (hlen : w.length ≤ r + 1) :
      ∃ a ∈ near W r, W.origin a = W.origin d ∨ W.origin (W.edge a) = W.origin d := by
    induction w using SimpleGraph.Walk.concatRec with
    | Hnil => exact ⟨W.root, root_near W r, Or.inl (hx.symm.trans hy)⟩
    | Hconcat w h _ =>
      rw [SimpleGraph.Walk.length_concat] at hlen
      obtain ⟨a, ha, ha'⟩ := BallIso.adj_darts h
      refine ⟨a, ?_, Or.inr (ha'.trans hy)⟩
      change W.graph.dist (W.origin W.root) (W.origin a) ≤ r
      rw [ha, ← hx]
      exact (SimpleGraph.dist_le w).trans (by omega)
  exact H w rfl rfl (hw.trans_le hd)

/-- A submap ball lies in the ambient ball enlarged by the distance
between the roots. -/
theorem submap_incl_near {U T : RootedMap} {i : U.Dart → T.Dart}
    (hi : IsSubmap U T i) {b : ℕ} (hb : i U.root ∈ near T b) (r : ℕ) :
    ∀ d ∈ near U r, i d ∈ near T (b + r) := by
  induction r with
  | zero =>
    intro d hd
    have H : U.origin U.root = U.origin d :=
      (reachable_origin U d).dist_eq_zero_iff.mp (Nat.le_zero.mp hd)
    exact near_congr_origin (by simpa only [add_zero] using hb) (hi.origin_eq_iff.mp H)
  | succ r ih =>
    intro d hd
    obtain ⟨a, ha, ha' | ha'⟩ := near_predecessor hd
    · exact near_congr_origin (near_mono (Nat.le_succ _) (ih a ha)) (hi.origin_eq_iff.mp ha')
    · have h := edge_near_succ (ih a ha)
      rw [← hi.edge] at h
      exact near_congr_origin h (hi.origin_eq_iff.mp ha')

private theorem ball_vertex_iterate {T V : RootedMap} {R : ℕ} (F : BallIso R T V)
    {d : T.Dart} (hd : d ∈ near T R) (k : ℕ) :
    F.darts (T.vertex^[k] d) = V.vertex^[k] (F.darts d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ← ih]
    apply F.vertex
    have hx : T.vertex.SameCycle d (T.vertex^[k] d) := sameCycle_iterate T.vertex d k
    exact near_congr_origin hd (Quotient.sound hx)

private theorem cutBall_lift {u v : BMap} {e : WithHoles u.toRootedMap} {s : WithHoles v.toRootedMap}
    (hu : CutGeometry e) (hv : CutGeometry s) {c : List u.Dart} (hc : c ∈ e.holes)
    {R b r : ℕ} (F : BallIso (R + 1) u.toRootedMap v.toRootedMap)
    (hc' : c.map F.darts ∈ s.holes) (hn : ∀ a ∈ c, a ∈ near u.toRootedMap (R + 1))
    (hbr : b + r ≤ R) (hb : hu.incl hc (hu.filling hc).root ∈ near u.toRootedMap b)
    {d : (hu.filling hc).Dart} (hd : d ∈ near (hu.filling hc).toRootedMap r) :
    ∃ a ∈ near (hv.filling hc').toRootedMap r, hv.incl hc' a = F.darts (hu.incl hc d) := by
  let U := (hu.filling hc).toRootedMap
  let V := (hv.filling hc').toRootedMap
  let i := hu.incl hc
  let j := hv.incl hc'
  have hnear {d : U.Dart} (hd : d ∈ near U r) : i d ∈ near u.toRootedMap R :=
    near_mono hbr (submap_incl_near (hu.incl_isSubmap hc) hb r d hd)
  have he (d : U.Dart) (hd : d ∈ near U r) : ∃ a : V.Dart, j a = F.darts (i d) := by
    have hx : i d ∈ cutDartSet u.toRootedMap c := by rw [← hu.incl_range hc]; exact ⟨d, rfl⟩
    have hy := (cutDartSet_iff_of_ballIso hu hv hc F hc' hn (hnear hd)).mp hx
    rwa [← hv.incl_range hc'] at hy
  have iedge (d : U.Dart) : i (U.edge d) = u.edge (i d) := hu.incl_edge hc d
  have jedge (d : V.Dart) : j (V.edge d) = v.edge (j d) := hv.incl_edge hc' d
  have hroot : j V.root = F.darts (i U.root) := by
    change hv.incl hc' (hv.filling hc').root = F.darts (hu.incl hc (hu.filling hc).root)
    rw [hv.incl_root, hu.incl_root, List.getElem_map]
  have hold {a a' : U.Dart} {x y : V.Dart}
      (ha : a ∈ near U r) (ha' : a' ∈ near U r)
      (hx : j x = F.darts (i a)) (hy : j y = F.darts (i a'))
      (ho : U.origin a = U.origin a') : V.origin x = V.origin y := by
    apply (hv.incl_isSubmap hc').origin_eq_iff.mpr
    change v.origin (j x) = v.origin (j y)
    rw [hx, hy]
    exact (F.origin_eq_iff (near_mono (Nat.le_succ R) (hnear ha))
      (near_mono (Nat.le_succ R) (hnear ha'))).mpr
      ((hu.incl_isSubmap hc).origin_eq_iff.mp ho)
  have H (k : ℕ) (hk : k ≤ r) (d : U.Dart) (hd : d ∈ near U k) :
      ∃ a ∈ near V k, j a = F.darts (i d) := by
    induction k generalizing d with
    | zero =>
      obtain ⟨y, hy⟩ := he d (near_mono hk hd)
      have ho : U.origin U.root = U.origin d :=
        (reachable_origin U d).dist_eq_zero_iff.mp (Nat.le_zero.mp hd)
      exact ⟨y, near_congr_origin (root_near V 0) (hold (root_near U r) (near_mono hk hd)
        hroot hy ho), hy⟩
    | succ k ih =>
      obtain ⟨y, hy⟩ := he d (near_mono hk hd)
      obtain ⟨a, ha, ho | ho⟩ := near_predecessor hd
      · obtain ⟨x, hx, hxe⟩ := ih (Nat.le_of_succ_le hk) a ha
        exact ⟨y, near_congr_origin (near_mono (Nat.le_succ k) hx)
          (hold (near_mono (Nat.le_of_succ_le hk) ha) (near_mono hk hd) hxe hy ho), hy⟩
      · obtain ⟨x, hx, hxe⟩ := ih (Nat.le_of_succ_le hk) a ha
        have ha' := near_mono (Nat.le_of_succ_le hk) ha
        have hea := near_mono hk (edge_near_succ ha)
        have hxe' : j (V.edge x) = F.darts (i (U.edge a)) := by
          rw [jedge, hxe, iedge]
          exact (Proposition3Infinite.edge_map F (near_mono (Nat.le_succ R) (hnear ha'))
            (by rw [← iedge]; exact near_mono (Nat.le_succ R) (hnear hea))).symm
        exact ⟨y, near_congr_origin (edge_near_succ hx)
          (hold hea (near_mono hk hd) hxe' hy ho), hy⟩
  exact H r le_rfl d hd

/-- A ball containing the hole boundary and the required neighborhood of
its root transports the canonical filling ball. -/
theorem cutBall_agreeUpTo {u v : BMap} {e : WithHoles u.toRootedMap} {s : WithHoles v.toRootedMap}
    (hu : CutGeometry e) (hv : CutGeometry s) {c : List u.Dart} (hc : c ∈ e.holes)
    {R b r : ℕ} (F : BallIso (R + 1) u.toRootedMap v.toRootedMap)
    (hc' : c.map F.darts ∈ s.holes) (hn : ∀ a ∈ c, a ∈ near u.toRootedMap (R + 1))
    (hbr : b + r ≤ R) (hb : hu.incl hc (hu.filling hc).root ∈ near u.toRootedMap b) :
    (hu.filling hc).toRootedMap.AgreeUpTo r (hv.filling hc').toRootedMap := by
  let U := (hu.filling hc).toRootedMap
  let V := (hv.filling hc').toRootedMap
  let i := hu.incl hc
  let j := hv.incl hc'
  have iedge (d : U.Dart) : i (U.edge d) = u.edge (i d) := hu.incl_edge hc d
  have jedge (d : V.Dart) : j (V.edge d) = v.edge (j d) := hv.incl_edge hc' d
  have hroot : j V.root = F.darts (i U.root) := by
    change hv.incl hc' (hv.filling hc').root = F.darts (hu.incl hc (hu.filling hc).root)
    rw [hv.incl_root, hu.incl_root, List.getElem_map]
  have hnear {d : U.Dart} (hd : d ∈ near U r) : i d ∈ near u.toRootedMap R :=
    near_mono hbr (submap_incl_near (hu.incl_isSubmap hc) hb r d hd)
  let G (d : U.Dart) : V.Dart := if hd : d ∈ near U r then
    (cutBall_lift hu hv hc F hc' hn hbr hb hd).choose else V.root
  have hG {d : U.Dart} (hd : d ∈ near U r) : G d ∈ near V r ∧ j (G d) = F.darts (i d) := by
    dsimp only [G]
    rw [dite_eq_left hd]
    exact (cutBall_lift hu hv hc F hc' hn hbr hb hd).choose_spec
  refine ⟨G, ⟨fun _ hd => (hG hd).1, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a ha b hb he
    apply hu.incl_injective hc
    exact F.bij.injOn (near_mono (Nat.le_succ R) (hnear ha))
      (near_mono (Nat.le_succ R) (hnear hb)) ((hG ha).2.symm.trans ((congrArg j he).trans (hG hb).2))
  · have hmap : (c.map F.darts).map F.symm.darts = c := by
      rw [List.map_map]
      nth_rw 2 [← List.map_id c]
      apply List.map_congr_left
      intro a ha
      exact F.symm_darts_apply (hn a ha)
    have hn' : ∀ a ∈ c.map F.darts, a ∈ near v.toRootedMap (R + 1) := by
      rintro a ha
      obtain ⟨b, hb', rfl⟩ := List.mem_map.mp ha
      exact F.bij.mapsTo (hn b hb')
    have hb' : j V.root ∈ near v.toRootedMap b :=
      hroot.symm ▸ F.mapsTo_near (by omega) hb
    intro x hx
    have H (hc'' : (c.map F.darts).map F.symm.darts ∈ e.holes) :
        ∃ d ∈ near (hu.filling hc'').toRootedMap r,
          hu.incl hc'' d = F.symm.darts (j x) :=
      cutBall_lift hv hu hc' F.symm hc'' hn' hbr hb' hx
    rw [hmap] at H
    obtain ⟨d, hd, he⟩ := H hc
    refine ⟨d, hd, hv.incl_injective hc' ?_⟩
    change j (G d) = j x
    change i d = F.symm.darts (j x) at he
    rw [(hG hd).2, he, F.darts_symm_apply (near_mono (by omega)
      (submap_incl_near (hv.incl_isSubmap hc') hb' r x hx))]
  · exact hv.incl_injective hc' ((hG (root_near U r)).2.trans hroot.symm)
  · intro d hd
    apply hv.incl_injective hc'
    obtain ⟨k, hk, hret, hmin⟩ := (hu.incl_isSubmap hc).vertex d
    have hnD := hnear hd
    have hw (l : ℕ) : u.vertex^[l] (i d) ∈ near u.toRootedMap R :=
      near_congr_origin hnD (Quotient.sound (sameCycle_iterate u.vertex (i d) l))
    have hm (l : ℕ) : F.darts (u.vertex^[l] (i d)) = v.vertex^[l] (j (G d)) := by
      rw [(hG hd).2]
      exact ball_vertex_iterate F (near_mono (Nat.le_succ R) hnD) l
    have hret' : v.vertex^[k] (j (G d)) = j (G (U.vertex d)) := by
      rw [← hm k, hret, (hG (vertex_near hd)).2]
    have hmem : v.vertex^[k] (j (G d)) ∈ range j := ⟨G (U.vertex d), hret'.symm⟩
    have hmin' (l : ℕ) (hl : 0 < l) (hlt : l < k) : v.vertex^[l] (j (G d)) ∉ range j := by
      rw [← hm l, hv.incl_range hc']
      apply (cutDartSet_iff_of_ballIso hu hv hc F hc' hn (hw l)).not.mp
      rw [← hu.incl_range hc]
      exact hmin l hl hlt
    obtain ⟨l, hl, hretv, hminv⟩ := (hv.incl_isSubmap hc').vertex (G d)
    have he := (firstReturn_eq_iterate hk hmem hmin').symm.trans
      (firstReturn_eq_iterate hl (show v.vertex^[l] (j (G d)) ∈ range j from
        ⟨V.vertex (G d), hretv.symm⟩) hminv)
    exact hret'.symm.trans (he.trans hretv)
  · intro a ha b hb
    have H := F.edge (i a) (near_mono (Nat.le_succ R) (hnear ha))
      (i b) (near_mono (Nat.le_succ R) (hnear hb))
    rw [← iedge, ← (hG ha).2, ← (hG hb).2, ← jedge] at H
    exact (hu.incl_injective hc).eq_iff.symm.trans (H.trans (hv.incl_injective hc').eq_iff)

end GrowthFragmentationMartingales.P63

