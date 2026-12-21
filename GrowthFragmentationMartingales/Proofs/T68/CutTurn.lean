/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.CutMembership
public import GrowthFragmentationMartingales.Proofs.P66.WatchTransport
public import GrowthFragmentationMartingales.Proofs.T68.LayerChoiceReplay
public import GrowthFragmentationMartingales.Proofs.T68.GlobalTurn

public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68

/-- The canonical cut starts with its boundary in precisely the stored slot order. -/
theorem cut_boundary_image {m : BMap} {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes) :
    (H.filling hc).boundary.map (H.incl hc) = c := by
  let : SeparatedHoles e := H.separated
  exact cutRootedMap_boundary H.frontier hc

/-- The canonical filling is realized by its dart inclusion. -/
theorem cut_fillingVia {m : BMap} {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes) :
    IsFillingVia c (H.filling hc).toRootedMap (H.incl hc) := by
  let : SeparatedHoles e := H.separated
  exact ⟨cutRootedMap_boundary H.frontier hc, by
    refine ⟨?_, Subtype.val_injective.injOn, ?_⟩
    · intro a ha
      exact not_not.mp ((cutRootedMap_external_iff H.frontier hc a).not.mp ha)
    · intro a ha
      exact ⟨⟨a, Or.inl ha⟩, (cutRootedMap_external_iff H.frontier hc _).not.mpr
        (not_not_intro ha), rfl⟩,
    Subtype.val_injective.injOn, fun a ha => by
      change ((cutRootedMap H.frontier hc).face a).val = _
      rw [cutRootedMap_face]
      exact cutFace_inner H.frontier hc a
        (not_not.mp ((cutRootedMap_external_iff H.frontier hc a).not.mp ha)),
    fun _ _ _ => rfl⟩

private theorem cut_arc_image {m : BMap} {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes)
    (b : List (H.filling hc).Dart) (d : (H.filling hc).Dart) :
    gluingFront (H.incl hc d) (b.map (H.incl hc)) = (gluingFront d b).map (H.incl hc) ∧
    gluingBack (H.incl hc d) (b.map (H.incl hc)) = (gluingBack d b).map (H.incl hc) := by
  let u := H.filling hc
  let g := H.incl hc
  have he (a : u.Dart) : g (u.edge a) = m.edge (g a) := H.incl_edge hc a
  have hp : ((fun a : m.Dart => decide (a ≠ m.edge (g d))) ∘ g) =
      (fun a : u.Dart => decide (a ≠ u.edge d)) := by
    funext a
    change decide (g a ≠ m.edge (g d)) = decide (a ≠ u.edge d)
    by_cases h : a = u.edge d
    · simp [h, he]
    · have h' : g a ≠ m.edge (g d) := fun h' => h (H.incl_injective hc (h'.trans (he d).symm))
      simp [h, h']
  have ha := after_map_on g (d := d) (cy := b) (fun _ _ h => H.incl_injective hc h)
  constructor
  · unfold gluingFront
    rw [ha, List.takeWhile_map, hp]
  · unfold gluingBack
    rw [ha, List.dropWhile_map, hp, ← List.map_drop]

private theorem cut_gluing_iff {m : BMap} {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes)
    {A B : EdgePeelingAlgorithm} {j k : ℕ}
    (hm : HasFiniteApproximants m) (hu : HasFiniteApproximants (H.filling hc))
    {b : List (H.filling hc).Dart} {d : (H.filling hc).Dart}
    (hb : b ∈ (A.explore (H.filling hc) j).holes)
    (hb' : b.map (H.incl hc) ∈ (B.explore m k).holes) (hd : d ∈ b) :
    m.leftFace (H.incl hc d) ∈ (B.explore m k).faces ↔
      (H.filling hc).leftFace d ∈ (A.explore (H.filling hc) j).faces := by
  rw [mem_exploredFaces_iff_opposite_mem hm B hb' (List.mem_map_of_mem hd),
    mem_exploredFaces_iff_opposite_mem hu A hb hd, ← H.incl_edge hc d, List.mem_map]
  exact ⟨fun ⟨a, ha, he⟩ => H.incl_injective hc he ▸ ha, fun h => ⟨_, h, rfl⟩⟩

/-- At synchronized peels in a filling and its ambient map, the ordered
lists of daughters agree through the filling inclusion. -/
theorem cut_peelHole_image {m : BMap} {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes)
    {A B : EdgePeelingAlgorithm} {j k : ℕ}
    (hm : HasFiniteApproximants m) (hu : HasFiniteApproximants (H.filling hc))
    {b : List (H.filling hc).Dart} {d : (H.filling hc).Dart}
    (hb : b ∈ (A.explore (H.filling hc) j).holes)
    (hb' : b.map (H.incl hc) ∈ (B.explore m k).holes) (hd : d ∈ b) :
    peelHole (B.explore m k).faces (H.incl hc d) (after (H.incl hc d) (b.map (H.incl hc))) =
      (peelHole (A.explore (H.filling hc) j).faces d (after d b)).map (List.map (H.incl hc)) := by
  let u := H.filling hc
  let g := H.incl hc
  have hg := cut_fillingVia H hc
  have hinj := H.incl_injective hc
  have hedge (a : u.Dart) : g (u.edge a) = m.edge (g a) := H.incl_edge hc a
  have hbranch := cut_gluing_iff H hc hm hu hb hb' hd
  by_cases hglue : u.leftFace d ∈ (A.explore u j).faces
  · rw [peelHole_eq_gluingDaughters (hbranch.mpr hglue), peelHole_eq_gluingDaughters hglue]
    obtain ⟨hfront, hback⟩ := cut_arc_image H hc b d
    rw [hfront, hback]
    let l := [gluingFront d b, gluingBack d b]
    change (l.map (List.map g)).filter (· ≠ []) = (l.filter (· ≠ [])).map (List.map g)
    rw [List.filter_map]
    congr 1
    apply congrArg (fun p => l.filter p)
    funext a
    cases a <;> rfl
  · have hnew := hglue
    rw [after_map_on g (fun _ _ he => hinj he)]
    unfold peelHole
    rw [ite_eq_right (hbranch.not.mpr hnew), ite_eq_right hnew]
    have hinner : u.leftFace d ≠ u.externalFace := fun he =>
      hnew (he.symm ▸ (valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u j)).external)
    have hperiod : Function.minimalPeriod m.face (g d) = Function.minimalPeriod u.face d :=
      (fillingVia_face_period hg hinner).2
    have hpow (n : ℕ) : g ((u.face ^ n) d) = (m.face ^ n) (g d) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih]
        exact hg.2.2.2.1 _
          (fun he => hinner ((Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _))).trans he))
    simp only [List.map_cons, List.map_nil, List.map_append, List.map_map]
    congr 2
    rw [show Function.minimalPeriod m.face (H.incl hc d) =
      Function.minimalPeriod (H.filling hc).face d from hperiod]
    apply List.map_congr_left
    intro i _
    change m.edge ((m.face ^ _) (g d)) = g (u.edge ((u.face ^ _) d))
    rw [hedge, hpow]

/-- Every exterior side of the canonical cut is the reverse of a side of
the original slot. Hence it has the slot's ambient height. -/
theorem cut_exterior_height {m : BMap} {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes) {r : ℕ}
    (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    {d : (H.filling hc).Dart} (hd : (H.filling hc).leftFace d = (H.filling hc).externalFace) :
    faceHeight m.toRootedMap (m.leftFace (H.incl hc d)) = r := by
  let : SeparatedHoles e := H.separated
  have hout := (cutRootedMap_external_iff H.frontier hc d).mp hd
  obtain ⟨i, hi⟩ := (cutExteriorEquiv H.frontier hc).surjective ⟨d, hout⟩
  have he : H.incl hc d = m.edge (c.get i) :=
    (congrArg (fun x => x.val.val) hi).symm.trans (cutExteriorEquiv_val H.frontier hc i)
  rw [he]
  exact hh _ (List.getElem_mem i.isLt)

/-- A cut path of length `n` reaches ambient height at most `r+n`.
The collapsed exterior face can contain several ambient faces, all of height `r`. -/
theorem cut_ambient_height_le_of_exploredPath {m : BMap} {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes) {r : ℕ}
    (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    {s : WithHoles (H.filling hc).toRootedMap} {n : ℕ} {d : (H.filling hc).Dart}
    (hp : ExploredPath s n d) :
    faceHeight m.toRootedMap (m.leftFace (H.incl hc d)) ≤ r+n := by
  let u := H.filling hc
  let g := H.incl hc
  have hg := cut_fillingVia H hc
  change faceHeight m.toRootedMap (m.leftFace (g d)) ≤ r+n
  induction hp with
  | root =>
    rw [cut_exterior_height H hc hh (d := u.edge u.root) rfl]
    exact Nat.le_add_right _ _
  | @face n a _ ih =>
    by_cases ha : u.leftFace a = u.externalFace
    · have hfa : u.leftFace (u.face a) = u.externalFace := (leftFace_face _).trans ha
      rw [cut_exterior_height H hc hh hfa]
      exact Nat.le_add_right _ _
    · have he : g (u.face a) = m.face (g a) := hg.2.2.2.1 a ha
      rwa [he, leftFace_face]
  | @cross n a _ _ ih =>
    have he : g (u.edge a) = m.edge (g a) := H.incl_edge hc a
    rw [he]
    have h := faceHeight_edge_le m.toRootedMap (m.edge (g a))
    rw [m.edge_edge] at h
    omega

/-- An explored path arriving inside the hole has length at least the
initial height plus the height measured in the cut. In the induction the
last entrance into the hole takes place across the original boundary. -/
theorem cut_height_le_of_ambient_exploredPath {m : BMap} {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes) {r : ℕ}
    (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    {t : WithHoles m.toRootedMap} {n : ℕ} {d : m.Dart} (hp : ExploredPath t n d)
    (hd : m.leftFace d ∈ m.inside c) :
    r + faceHeight (H.filling hc).toRootedMap
      ((H.filling hc).leftFace ⟨d, Or.inl hd⟩) ≤ n := by
  let : SeparatedHoles e := H.separated
  let u := H.filling hc
  let g := H.incl hc
  have hg := cut_fillingVia H hc
  have he (a : u.Dart) : g (u.edge a) = m.edge (g a) := H.incl_edge hc a
  change r + faceHeight u.toRootedMap (u.leftFace ⟨d, Or.inl hd⟩) ≤ n
  induction hp with
  | root =>
    exact (Set.disjoint_left.mp (H.separated.disjoint H.frontier hc) H.frontier.valid.external hd).elim
  | @face n a _ ih =>
    have ha : m.leftFace a ∈ m.inside c := by simpa only [leftFace_face] using hd
    let x : u.Dart := ⟨a, Or.inl ha⟩
    have hx : u.leftFace x ≠ u.externalFace :=
      (cutRootedMap_external_iff H.frontier hc x).not.mpr (not_not_intro ha)
    have hfx : u.face x = ⟨m.face a, Or.inl hd⟩ := Subtype.ext (hg.2.2.2.1 x hx)
    rw [← hfx, leftFace_face]
    exact ih ha
  | @cross n a hpath _ ih =>
    let y : u.Dart := ⟨m.edge a, Or.inl hd⟩
    by_cases ha : m.leftFace a ∈ m.inside c
    · let x : u.Dart := ⟨a, Or.inl ha⟩
      have hy : u.edge x = y := Subtype.ext (he x)
      have h := faceHeight_edge_le u.toRootedMap (u.edge x)
      rw [u.edge_edge, hy] at h
      have Hn := ih ha
      change r + faceHeight u.toRootedMap (u.leftFace x) ≤ n at Hn
      change r + faceHeight u.toRootedMap (u.leftFace y) ≤ n + 1
      omega
    · have hcy : m.edge a ∈ c := by
        rcases (inside_edge_iff H hc a).mp hd with hh | hh
        · exact hh.1
        · exact (ha hh.2.2).elim
      have hr : faceHeight m.toRootedMap (m.leftFace a) = r := by
        simpa only [m.edge_edge] using hh _ hcy
      have hbound := hpath.height_le
      rw [hr] at hbound
      let x : u.Dart := ⟨a, Or.inr hcy⟩
      have hx : u.leftFace x = u.externalFace :=
        (cutRootedMap_external_iff H.frontier hc x).mpr ha
      have hy : u.edge x = y := Subtype.ext (he x)
      have h := faceHeight_edge_le u.toRootedMap (u.edge x)
      rw [u.edge_edge, hx, (faceHeight_eq_zero _ _).mpr rfl, hy] at h
      change r + faceHeight u.toRootedMap (u.leftFace y) ≤ n + 1
      omega

private theorem full_exploredPath (m : BMap) (d : m.Dart) :
    ExploredPath (⟨[], univ⟩ : WithHoles m.toRootedMap)
      (faceHeight m.toRootedMap (m.leftFace d)) d := by
  let e : WithHoles m.toRootedMap := ⟨[], univ⟩
  have H {f g : m.Face} (w : (dualGraph m.toRootedMap).Walk f g)
      (hf : f = m.externalFace) (a : m.Dart) (ha : m.leftFace a = g) :
      ExploredPath e w.length a := by
    induction w using SimpleGraph.Walk.concatRec generalizing a with
    | Hnil => exact (ExploredPath.root (e := e)).rotate (ha.trans hf)
    | Hconcat w h ih =>
      obtain ⟨b, hb, hb'⟩ : ∃ b : m.Dart, m.leftFace (m.edge b) = _ ∧ m.leftFace b = _ := by
        rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with ⟨b, h₁, h₂⟩ | ⟨b, h₁, h₂⟩
        · exact ⟨m.edge b, by simpa only [m.edge_edge] using h₁, h₂⟩
        · exact ⟨b, h₂, h₁⟩
      have hw := (ih hf (m.edge b) hb).cross (by simp [e])
      rw [m.edge_edge] at hw
      rw [SimpleGraph.Walk.length_concat]
      exact hw.rotate (ha.trans hb'.symm)
  obtain ⟨w, hw⟩ := (dualGraph_reachable m.toRootedMap (m.leftFace d)).exists_walk_length_eq_dist
  rw [faceHeight, ← hw]
  exact H w rfl d rfl

/-- A uniform-height slot shifts all dual heights of the canonical filling
by its starting height. This includes the exterior faces collapsed by the cut. -/
theorem cut_height_shift {m : BMap} {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes) {r : ℕ}
    (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (d : (H.filling hc).Dart) :
    faceHeight m.toRootedMap (m.leftFace (H.incl hc d)) =
      r + faceHeight (H.filling hc).toRootedMap ((H.filling hc).leftFace d) := by
  let : SeparatedHoles e := H.separated
  apply le_antisymm (cut_ambient_height_le_of_exploredPath H hc hh (full_exploredPath _ d))
  by_cases hd : (H.filling hc).leftFace d = (H.filling hc).externalFace
  · rw [cut_exterior_height H hc hh hd, (faceHeight_eq_zero _ _).mpr hd, add_zero]
  · have hin : m.leftFace (H.incl hc d) ∈ m.inside c :=
      not_not.mp ((cutRootedMap_external_iff H.frontier hc d).not.mp hd)
    exact cut_height_le_of_ambient_exploredPath H hc hh (full_exploredPath m (H.incl hc d)) hin

/-- The layer rule restricted to the watched ambient hole chooses the
image of the focused cut's dart when the cut retains boundary geodesics. -/
theorem cut_next_of_global {m : BMap} {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes) {r : ℕ}
    (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (hm : HasFiniteApproximants m) {j k : ℕ}
    {b : List (H.filling hc).Dart} {d : (H.filling hc).Dart}
    (hb : b.map (H.incl hc) ∈ (layerAlgorithm.explore m k).holes) (hd : d ∈ b)
    (hn : layerAlgorithm.next m (layerAlgorithm.explore m k) = some (H.incl hc d))
    (hbig : EdgePeelingAlgorithm.pickLargest (largestLayerAlgorithm.explore (H.filling hc) j).holes =
      some b)
    (hpaths : ∀ a ∈ b, ExploredPath (largestLayerAlgorithm.explore (H.filling hc) j)
      (faceHeight (H.filling hc).toRootedMap ((H.filling hc).leftFace ((H.filling hc).edge a)))
      ((H.filling hc).edge a)) :
    largestLayerAlgorithm.next (H.filling hc) (largestLayerAlgorithm.explore (H.filling hc) j) =
      some d := by
  obtain ⟨v, hfin, f, hf⟩ := exists_finite_explore_same layerAlgorithm m hm k
  let : Finite v.Dart := hfin
  have hr := explore_reachable layerAlgorithm v k
  have F := frontier_of_same hf (frontier_of_reachable (perimeter_pos v) hr)
    (valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m k))
    (frontier_chain_of_reachable hr)
  apply largestLayerAlgorithm_next_map_of_global F (H.incl hc) hb hd hn hbig (H.incl_injective hc)
  have he (a : (H.filling hc).Dart) :
      faceHeight m.toRootedMap (m.leftFace (m.edge (H.incl hc a))) =
        r + faceHeight (H.filling hc).toRootedMap ((H.filling hc).leftFace ((H.filling hc).edge a)) := by
    rw [← H.incl_edge hc a]
    exact cut_height_shift H hc hh _
  have hglob (a : (H.filling hc).Dart) (ha : a ∈ b) :=
    exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m hm k _
      (F.valid.right_side _ hb _ (List.mem_map_of_mem ha)))
  intro a ha z hz
  rw [hglob a ha, hglob z hz, exploredHeight_eq (hpaths a ha), exploredHeight_eq (hpaths z hz)]
  constructor
  · intro h
    have H : faceHeight m.toRootedMap (m.leftFace (m.edge (H.incl hc a))) ≤
        faceHeight m.toRootedMap (m.leftFace (m.edge (H.incl hc z))) :=
      WithTop.coe_le_coe.mp h
    rw [he a, he z] at H
    exact WithTop.coe_le_coe.mpr (Nat.le_of_add_le_add_left H)
  · intro h
    apply WithTop.coe_le_coe.mpr
    rw [he a, he z]
    exact Nat.add_le_add_left (WithTop.coe_le_coe.mp h) r

private theorem cut_daughter_paths {m : BMap} {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes) {r : ℕ}
    (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (hm : HasFiniteApproximants m) (hu : HasFiniteApproximants (H.filling hc))
    {j k : ℕ} {b q : List (H.filling hc).Dart} {d : (H.filling hc).Dart}
    (hb : b ∈ (largestLayerAlgorithm.explore (H.filling hc) j).holes)
    (hb' : b.map (H.incl hc) ∈ (layerAlgorithm.explore m k).holes) (hd : d ∈ b)
    (hn : largestLayerAlgorithm.next (H.filling hc) (largestLayerAlgorithm.explore (H.filling hc) j) = some d)
    (hn' : layerAlgorithm.next m (layerAlgorithm.explore m k) = some (H.incl hc d))
    (hq : q ∈ peelHole (largestLayerAlgorithm.explore (H.filling hc) j).faces d (after d b))
    (hpath : ∀ a ∈ b, ExploredPath (largestLayerAlgorithm.explore (H.filling hc) j)
      (faceHeight (H.filling hc).toRootedMap ((H.filling hc).leftFace ((H.filling hc).edge a)))
      ((H.filling hc).edge a)) :
    ∀ a ∈ q, ExploredPath (largestLayerAlgorithm.explore (H.filling hc) (j+1))
      (faceHeight (H.filling hc).toRootedMap ((H.filling hc).leftFace ((H.filling hc).edge a)))
      ((H.filling hc).edge a) := by
  let u := H.filling hc
  let g := H.incl hc
  let A := largestLayerAlgorithm
  let G := layerAlgorithm
  intro a ha
  rcases daughter_dart_old_or_new hd hq ha with hold | ⟨he, hnew⟩
  · exact exploredPath_step A hu j hn (hpath a hold)
  · have hnew' := (cut_gluing_iff H hc hm hu hb hb' hd).not.mpr hnew
    have hg := faceHeight_discovery (explore_reachable G m k) hnew'
      (layerAlgorithm_next_min_height_of_approximants m hm k hn')
    change faceHeight m.toRootedMap (m.leftFace (g d)) =
      faceHeight m.toRootedMap (m.leftFace (m.edge (g d))) + 1 at hg
    have hedge : g (u.edge d) = m.edge (g d) := H.incl_edge hc d
    rw [← hedge, cut_height_shift H hc hh d, cut_height_shift H hc hh (u.edge d)] at hg
    change r + faceHeight u.toRootedMap (u.leftFace d) =
      r + faceHeight u.toRootedMap (u.leftFace (u.edge d)) + 1 at hg
    have hs : faceHeight u.toRootedMap (u.leftFace d) =
        faceHeight u.toRootedMap (u.leftFace (u.edge d)) + 1 := by omega
    rw [he, hs]
    have hp := exploredPath_step A hu j hn (hpath d hd)
    have hnot := (explore_glued_step A hu j hn).2.2.2
    have hcross := hp.cross hnot
    rw [(H.filling hc).edge_edge] at hcross
    exact hcross.rotate he

private theorem cut_letter {m : BMap} {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes)
    {A B : EdgePeelingAlgorithm} {j k : ℕ}
    (hm : HasFiniteApproximants m) (hu : HasFiniteApproximants (H.filling hc))
    {pu : List (List (H.filling hc).Dart) → Option (List (H.filling hc).Dart)}
    {pm : List (List m.Dart) → Option (List m.Dart)}
    (V : WatchedPeel A (H.filling hc) pu j) (W : WatchedPeel B m pm k)
    (hb : V.cycle ∈ (A.explore (H.filling hc) V.time).holes)
    (hb' : W.cycle ∈ (B.explore m W.time).holes)
    (hcy : W.cycle = V.cycle.map (H.incl hc))
    (hd : W.dart = H.incl hc V.dart)
    (hq : W.daughter = V.daughter.map (H.incl hc)) :
    W.letter = V.letter := by
  have hb'' := hcy ▸ hb'
  have hg := cut_gluing_iff H hc hm hu hb hb'' V.dart_mem
  simp only [WatchedPeel.letter, hd, hcy, hq, hg]
  by_cases hn : (H.filling hc).leftFace V.dart ∈ (A.explore (H.filling hc) V.time).faces
  · rw [ite_eq_right (not_not_intro hn), ite_eq_right (not_not_intro hn)]
    obtain ⟨hf, hk⟩ := cut_arc_image H hc V.cycle V.dart
    rw [hf, hk, List.length_map, List.length_map]
    have hmap := List.map_injective_iff.mpr (H.incl_injective hc)
    by_cases h : V.daughter = gluingFront V.dart V.cycle
    · simp [h]
    · have h' : (V.daughter.map (H.incl hc)) ≠ (gluingFront V.dart V.cycle).map (H.incl hc) :=
        fun he => h (hmap he)
      rw [ite_eq_right h', ite_eq_right h]
  · have hinner : (H.filling hc).leftFace V.dart ≠ (H.filling hc).externalFace := fun he =>
      hn (he.symm ▸ (valid_of_edgeReachable (perimeter_pos (H.filling hc))
        (explore_reachable A (H.filling hc) V.time)).external)
    have hper := (fillingVia_face_period (cut_fillingVia H hc) hinner).2
    rw [ite_eq_left hn, ite_eq_left hn, faceDeg_eq_period, faceDeg_eq_period, hper]

/-- The watched prefix inside an ambient slot is the localized prefix of
its cut-out filling. The restart is at watched index `k`. The two daughter
rules must agree under inclusion on the encountered lists. -/
theorem cut_watched_prefix_replay {m : BMap} {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes) {r : ℕ}
    (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (hm : HasFiniteApproximants m) (hu : HasFiniteApproximants (H.filling hc))
    {p n k t : ℕ} (h0 : 0 < p) (P : ℕ → ℕ) (word : ℕ → OrientedStep)
    (hper : (H.filling hc).perimeter = 2*p) (hP : P 0 = p)
    (hw : ∀ i ≤ n, 3*p ≤ 4*P i ∧ 4*P i ≤ 5*p)
    (hinc : ∀ i < n, (P (i+1) : ℤ) = P i + (word i).increment)
    (pu : List (List (H.filling hc).Dart) → Option (List (H.filling hc).Dart))
    (pm : List (List m.Dart) → Option (List m.Dart))
    (hpu : ∀ l b, pu l = some b → b ∈ l)
    (hpm : ∀ l b, pm l = some b → b ∈ l)
    (hcomm : ∀ i j, t ≤ j → ∀ l : List (List (H.filling hc).Dart),
      (∀ a ∈ l, a ∈ (largestLayerAlgorithm.explore (H.filling hc) (i+1)).holes ∧
        a.map (H.incl hc) ∈ (layerAlgorithm.explore m (j+1)).holes) →
      pm (l.map (List.map (H.incl hc))) = (pu l).map (List.map (H.incl hc)))
    (hstart : layerAlgorithm.distSeq m pm k = (t, some c))
    (hobs : orientedPrefix largestLayerAlgorithm (H.filling hc) pu n = fun i => some (word i.val)) :
    ∀ i : Fin n, orientedObservation layerAlgorithm m pm (k+i.val) = some (word i.val) := by
  let u := H.filling hc
  let g := H.incl hc
  let A := largestLayerAlgorithm
  let G := layerAlgorithm
  obtain ⟨he, hseq⟩ := geometricWordEvent_of_watched hu h0 P word hper hP hw hinc pu hpu hobs
  have move (i : ℕ) (hi : i < n) {s : ℕ} {b : List u.Dart}
      (hts : t ≤ s) (hsA : A.distSeq u pu i = (i, some b))
      (hsG : G.distSeq m pm (k+i) = (s, some (b.map g)))
      (hpath : ∀ a ∈ b, ExploredPath (A.explore u i)
        (faceHeight u.toRootedMap (u.leftFace (u.edge a))) (u.edge a)) :
      orientedObservation G m pm (k+i) = some (word i) ∧
        ∃ s' q, t ≤ s' ∧ A.distSeq u pu (i+1) = (i+1, some q) ∧
          G.distSeq m pm (k+(i+1)) = (s', some (q.map g)) ∧
          ∀ a ∈ q, ExploredPath (A.explore u (i+1))
            (faceHeight u.toRootedMap (u.leftFace (u.edge a))) (u.edge a) := by
    have hb := distSeq_mem_at_start A u pu hpu i hsA
    have hbG := distSeq_mem_at_start G m pm hpm (k+i) hsG
    obtain ⟨b', _, hlen, hs⟩ := hseq i hi.le
    have hbb' : b = b' := Option.some.inj (Prod.mk.inj (hsA.symm.trans hs)).2
    have hblen := hbb'.symm ▸ hlen
    obtain ⟨v, hfin, hp, hv, hfocus⟩ := exists_realized_word h0 i P word hP
      (fun j hj => hw j (hj.trans hi.le)) (fun j hj => hinc j (hj.trans hi))
    let : Finite v.Dart := hfin
    obtain ⟨f, hf⟩ := same_history_of_realized_word A (hp.trans hper.symm) i P word hv
      (fun j hj => he.2 j (hj.trans hi))
    obtain ⟨big, _, _, hside⟩ := hfocus.map hf
    have hlarge : p < 2 * P i := by have H := (hw i hi.le).1; omega
    have hbbig : b = big := by
      by_contra hbne
      have hh := hside b hb hbne
      omega
    have hstrict (z : List u.Dart) (hz : z ∈ (A.explore u i).holes)
        (hne : z ≠ b) : z.length < b.length := by
      have hh := hside z hz (fun h => hne (h.trans hbbig.symm))
      omega
    have hbig : EdgePeelingAlgorithm.pickLargest (A.explore u i).holes = some b := by
      cases hsel : EdgePeelingAlgorithm.pickLargest (A.explore u i).holes with
      | none =>
        exact False.elim ((List.find?_eq_none.mp hsel b hb) (decide_eq_true (fun z hz => by
          by_cases h : z = b
          · exact h ▸ le_rfl
          · exact (hstrict z hz h).le)))
      | some z =>
        have hz := List.mem_of_find?_eq_some hsel
        have hle := of_decide_eq_true ((List.find?_eq_some_iff_append.mp hsel).1) b hb
        by_cases h : z = b
        · exact congrArg some h
        · exact ((not_lt_of_ge hle) (hstrict z hz h)).elim
    let used := exists_global_peel_on_hole hm hbG
    let j := Nat.find used
    obtain ⟨hsj, a, ha, hn⟩ := Nat.find_spec used
    have hfirst (z : ℕ) (hsz : s ≤ z) (hzj : z < j) (x : m.Dart) (hx : x ∈ b.map g) :
        G.next m (G.explore m z) ≠ some x :=
      fun h => Nat.find_min used hzj ⟨hsz, x, hx, h⟩
    have hcy := hole_mem_until_watched_peel hsj hbG hfirst
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    have hdA := cut_next_of_global H hc hh hm hcy hd hn hbig hpath
    obtain ⟨q, _, _, hsq⟩ := hseq (i+1) hi
    have hsA' := distSeq_succ_of_first A u pu hsA le_rfl hdA hd (by omega)
    rw [hsq] at hsA'
    have hqA := (Prod.mk.inj hsA').2.symm
    let l := peelHole (A.explore u i).faces d (after d b)
    have hmap := cut_peelHole_image H hc hm hu hb hcy hd
    have hchildren (a : List u.Dart) (ha : a ∈ l) :
        a ∈ (A.explore u (i+1)).holes ∧ a.map g ∈ (G.explore m (j+1)).holes := by
      constructor
      · rw [EdgePeelingAlgorithm.explore, hdA]
        exact List.mem_flatMap.mpr ⟨b, hb, by rwa [ite_eq_left hd]⟩
      · rw [EdgePeelingAlgorithm.explore, hn]
        exact List.mem_flatMap.mpr ⟨b.map g, hcy, by
          rw [ite_eq_left (List.mem_map_of_mem hd), hmap]
          exact List.mem_map_of_mem ha⟩
    have hqG : pm (peelHole (G.explore m j).faces (g d) (after (g d) (b.map g))) =
        some (q.map g) := by
      rw [hmap, hcomm i j (hts.trans hsj) l hchildren, hqA, Option.map_some]
    let V : WatchedPeel A u pu i := ⟨i, i, b, d, q, hsA, le_rfl, hdA, hd, by omega, hqA⟩
    let W : WatchedPeel G m pm (k+i) := ⟨s, j, b.map g, g d, q.map g, hsG, hsj, hn,
      List.mem_map_of_mem hd, hfirst, hqG⟩
    have hlet := cut_letter H hc hm hu V W hb hcy rfl rfl rfl
    have hobs' := congrFun hobs ⟨i, hi⟩
    exact ⟨W.observe.trans ((congrArg some hlet).trans (V.observe.symm.trans hobs')),
      j+1, q, (hts.trans hsj).trans (Nat.le_succ j), hsq, W.succ_eq, cut_daughter_paths H hc hh hm hu hb hcy hd hdA hn
        (hpu _ _ hqA) hpath⟩
  have states (i : ℕ) (hi : i ≤ n) : ∃ s b, t ≤ s ∧ A.distSeq u pu i = (i, some b) ∧
      G.distSeq m pm (k+i) = (s, some (b.map g)) ∧
        ∀ a ∈ b, ExploredPath (A.explore u i)
          (faceHeight u.toRootedMap (u.leftFace (u.edge a))) (u.edge a) := by
    induction i with
    | zero =>
      refine ⟨t, u.boundary, le_rfl, rfl, ?_, ?_⟩
      · rw [Nat.add_zero, cut_boundary_image H hc]
        exact hstart
      · intro a ha
        have hh := (boundary_mem (perimeter_pos u) _).mp ha
        rw [hh, (faceHeight_eq_zero _ _).mpr rfl]
        exact (ExploredPath.root (e := WithHoles.start u.toRootedMap)).rotate hh
    | succ i ih =>
      have hil : i < n := hi
      obtain ⟨s, b, hts, hsA, hsG, hp⟩ := ih hil.le
      exact (move i hil hts hsA hsG hp).2
  intro i
  obtain ⟨_, _, hts, hsA, hsG, hp⟩ := states i i.isLt.le
  exact (move i i.isLt hts hsA hsG hp).1

/-- The ordinary localized cut prefix records the later ambient watched word. -/
theorem cut_ordinary_prefix_replay {m : BMap} [Finite m.Dart] {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes) {r k t p : ℕ}
    (hh : ∀ a ∈ c, boundarySideHeight m a = r) (hlen : c.length = 2*p)
    (hstart : layerAlgorithm.distSeq m EdgePeelingAlgorithm.pickLargest k = (t, some c))
    {δ : ℝ} (hw : orientedPrefix largestLayerAlgorithm (H.filling hc)
      EdgePeelingAlgorithm.pickLargest (2*p) ∈ turnWindow δ p) :
    let w := orientedPrefix largestLayerAlgorithm (H.filling hc) EdgePeelingAlgorithm.pickLargest (2*p)
    ∀ i : Fin (2*p), orientedObservation layerAlgorithm m EdgePeelingAlgorithm.pickLargest (k+i.val) =
      w i := by
  let u := H.filling hc
  let w := orientedPrefix largestLayerAlgorithm u EdgePeelingAlgorithm.pickLargest (2*p)
  let : Finite u.Dart := inferInstanceAs (Finite (cutDartSet m.toRootedMap c))
  have hcomm (l : List (List u.Dart)) :
      EdgePeelingAlgorithm.pickLargest (l.map (List.map (H.incl hc))) =
        (EdgePeelingAlgorithm.pickLargest l).map (List.map (H.incl hc)) :=
    P66.pickLargest_map (H.incl hc) l
  have hobs := cut_watched_prefix_replay H hc hh (finite_hasFiniteApproximants m)
    (finite_hasFiniteApproximants u) hw.1 (prefixPerimeter w) (prefixLetter w)
    ((H.filling_perimeter hc).trans hlen) (prefixPerimeter_zero w) hw.2.2.1
    (fun _ hi => prefixPerimeter_succ hw hi) EdgePeelingAlgorithm.pickLargest EdgePeelingAlgorithm.pickLargest
    (fun _ _ => List.mem_of_find?_eq_some) (fun _ _ => List.mem_of_find?_eq_some) (fun _ _ _ l _ => hcomm l) hstart
    (funext (prefixLetter_observed hw))
  exact fun i => (hobs i).trans (prefixLetter_observed hw i).symm

/-- The locally largest watch makes the same next turn in a finite cut
and in the ambient interleaved exploration, in watched peeling time. -/
theorem cut_ordinary_turn_restart {m : BMap} [Finite m.Dart] {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes) {r k t p : ℕ}
    (hh : ∀ a ∈ c, boundarySideHeight m a = r) (hlen : c.length = 2*p)
    (hstart : layerAlgorithm.distSeq m EdgePeelingAlgorithm.pickLargest k = (t, some c))
    {δ : ℝ} (hw : orientedPrefix largestLayerAlgorithm (H.filling hc)
      EdgePeelingAlgorithm.pickLargest (2*p) ∈ turnWindow δ p) :
    let w := orientedPrefix largestLayerAlgorithm (H.filling hc) EdgePeelingAlgorithm.pickLargest (2*p)
    watchedRemaining m EdgePeelingAlgorithm.pickLargest r (k+prefixTurnTime w) = 0 ∧
      ∀ i < prefixTurnTime w, watchedRemaining m EdgePeelingAlgorithm.pickLargest r (k+i) ≠ 0 := by
  exact global_turn_eq_prefix_first_zero (finite_hasFiniteApproximants m) _
    (fun _ _ => List.mem_of_find?_eq_some) (congrArg Prod.snd hstart) hlen hh hw
    (cut_ordinary_prefix_replay H hc hh hlen hstart hw)

end GrowthFragmentationMartingales.T68
