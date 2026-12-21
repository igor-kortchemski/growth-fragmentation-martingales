/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.CutBall
public import GrowthFragmentationMartingales.Proofs.T68.CutTurn

public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles UIPT
open scoped Classical

namespace GrowthFragmentationMartingales.T68

/-- A canonical cut of a finite exploration history inherits finite
approximants from its ambient map. -/
theorem cut_hasFiniteApproximants {u : BMap} (hu : HasFiniteApproximants u)
    (A : EdgePeelingAlgorithm) (n : ℕ) {c : List u.Dart} (hc : c ∈ (A.explore u n).holes)
    (H : CutGeometry (A.explore u n)) : HasFiniteApproximants (H.filling hc) := by
  obtain ⟨m, hm, hs⟩ := exists_finite_explore_same A u hu n
  let : Finite m.Dart := hm
  obtain ⟨s, hsides⟩ := exists_explore_subset_near A m n
  let b := s+1
  have hn (a : u.Dart) (ha : a ∈ c) : a ∈ near u.toRootedMap b := by
    have H := edge_near_succ (hsides hs (H.frontier.valid.right_side c hc a ha))
    simpa only [u.edge_edge] using H
  have hroot : H.incl hc (H.filling hc).root ∈ near u.toRootedMap b := by
    rw [H.incl_root]
    exact hn _ (List.getElem_mem _)
  intro r
  let R := b+r
  obtain ⟨v, hv, hagree⟩ := hu (R+1)
  let : Finite v.Dart := hv
  obtain ⟨F⟩ := BallIso.nonempty_iff.mpr hagree
  have hne : s ≤ R := by dsimp [R,b]; omega
  have he := (explore_ball_image A n hs.choose_spec ((hsides hs).trans (near_mono hne)) F).2
  have hmem : c.map F.darts ∈ (A.explore v n).holes := by
    rw [he]
    exact List.mem_map_of_mem hc
  have hsv : (A.explore m n).Same (A.explore v n) := by
    obtain ⟨f, hf⟩ := hs
    have frontier := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
    have hG := sideEmbedding_ballIso frontier (sideEmbedding_of_isIso hf)
      (fun a ha => near_mono (show s ≤ R+1 by omega) (hsides ⟨f,hf⟩ (hf.bijOn.mapsTo ha))) F
    exact ⟨_, (replay_image A (perimeter_pos m) hG n le_rfl).symm ▸
      hG.image_iso subset_rfl le_rfl frontier⟩
  let G := explore_cutGeometry A n hsv (finite_hasFiniteApproximants v)
  have hfin : Finite (G.filling hmem).Dart :=
    inferInstanceAs (Finite (cutDartSet v.toRootedMap (c.map F.darts)))
  exact ⟨G.filling hmem, hfin, cutBall_agreeUpTo H G hc F hmem
    (fun a ha => near_mono (show b ≤ R+1 by dsimp [R]; omega) (hn a ha)) le_rfl hroot⟩

private theorem cut_face_iff {m : BMap} {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes)
    {a b : (H.filling hc).Dart} (ha : (H.filling hc).leftFace a ≠ (H.filling hc).externalFace) :
    m.leftFace (H.incl hc a) = m.leftFace (H.incl hc b) ↔
      (H.filling hc).leftFace a = (H.filling hc).leftFace b := by
  let u := H.filling hc
  let g := H.incl hc
  have hg := cut_fillingVia H hc
  have hpow (i : ℕ) : g ((u.face ^ i) a) = (m.face ^ i) (g a) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih]
      exact hg.2.2.2.1 _
        (fun h => ha ((Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _))).trans h))
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := exists_face_pow h.symm
    have H' : (u.face ^ i) a = b := H.incl_injective hc ((hpow i).trans hi)
    rw [← H']
    exact Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _))
  · intro h
    obtain ⟨i, _, hi⟩ := exists_face_pow h.symm
    change m.leftFace (g a) = m.leftFace (g b)
    rw [← hi, hpow]
    exact Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _))

/-- The inside of a descendant cycle is unchanged by cutting out its
ancestor. The two explored face sets exclude a crossing back through the
old boundary, which the cut collapses to a single face. -/
theorem cut_inside_image {m : BMap} {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes)
    {s : WithHoles (H.filling hc).toRootedMap} {t : WithHoles m.toRootedMap}
    (F : CutGeometry s) (G : CutGeometry t) (hst : e.faces ⊆ t.faces)
    {b : List (H.filling hc).Dart} (hb : b ∈ s.holes) (hb' : b.map (H.incl hc) ∈ t.holes) :
    ∀ a : m.Dart, m.leftFace a ∈ m.inside (b.map (H.incl hc)) ↔
      ∃ x : (H.filling hc).Dart, H.incl hc x = a ∧
        (H.filling hc).leftFace x ∈ (H.filling hc).inside b := by
  let : SeparatedHoles e := H.separated
  let u := H.filling hc
  let g := H.incl hc
  have hi := H.incl_injective hc
  have hg (a : u.Dart) : g (u.edge a) = m.edge (g a) := H.incl_edge hc a
  have hmem (x : u.Dart) : g x ∈ b.map g ↔ x ∈ b :=
    ⟨fun h => by obtain ⟨y, hy, he⟩ := List.mem_map.mp h; exact hi he ▸ hy,
      fun h => List.mem_map_of_mem h⟩
  have hout (x : u.Dart) (hx : u.leftFace x = u.externalFace) : m.leftFace (g x) ∈ t.faces := by
    have hx' := (cutRootedMap_external_iff H.frontier hc x).mp hx
    have hmem : m.edge (g x) ∈ c := x.property.resolve_left hx'
    have h := H.frontier.valid.right_side c hc _ hmem
    apply hst
    change m.leftFace (m.edge (m.edge (g x))) ∈ e.faces at h
    rwa [m.edge_edge] at h
  have hinner (x : u.Dart) (hx : u.leftFace x ∈ u.inside b) : u.leftFace x ≠ u.externalFace :=
    fun he => disjoint_left.mp (F.separated.disjoint F.frontier hb)
      (he.symm ▸ F.frontier.valid.external) hx
  have hex (a : m.Dart) (ha : m.leftFace a ∈ m.inside c) : ∃ x : u.Dart, g x = a :=
    ⟨⟨a, Or.inl ha⟩, rfl⟩
  have hcut (a : u.Dart) (ha : u.leftFace a ≠ u.externalFace) : m.leftFace (g a) ∈ m.inside c :=
    not_not.mp ((cutRootedMap_external_iff H.frontier hc a).not.mp ha)
  intro z
  constructor
  · rintro ⟨a₀, ha₀, han, hpath⟩
    obtain ⟨a, hau, rfl⟩ := List.mem_map.mp ha₀
    have han' : u.edge a ∉ b := fun h => han ((hg a) ▸ (hmem _).mpr h)
    have hbase : u.leftFace a ∈ u.inside b := leftFace_mem_inside hau han'
    have walk {X : m.Face}
        (p : Relation.ReflTransGen
          (fun I J => ∃ a : m.Dart, m.leftFace a = I ∧ m.leftFace (m.edge a) = J ∧
            a ∉ b.map g ∧ m.edge a ∉ b.map g) (m.leftFace (g a)) X)
        {z : m.Dart} (hz : m.leftFace z = X) :
        ∃ x : u.Dart, g x = z ∧ u.leftFace x ∈ u.inside b := by
      induction p generalizing z with
      | refl =>
        obtain ⟨x, hx⟩ := hex z (hz.symm ▸ hcut a (hinner a hbase))
        exact ⟨x, hx, ((cut_face_iff H hc (b := x) (hinner a hbase)).mp
          (hz.symm.trans (congrArg m.leftFace hx).symm)) ▸ hbase⟩
      | @tail X Y p step ih =>
        obtain ⟨d, hd, he, hdn, hen⟩ := step
        obtain ⟨x, hx, hxin⟩ := ih hd
        have hinside : m.leftFace (m.edge d) ∈ m.inside (b.map g) :=
          he.symm ▸ ⟨g a, List.mem_map_of_mem hau, han, p.tail ⟨d,hd,he,hdn,hen⟩⟩
        have hin : u.leftFace (u.edge x) ≠ u.externalFace := by
          intro h
          have he' : g (u.edge x) = m.edge d := (hg x).trans (congrArg m.edge hx)
          exact disjoint_left.mp (G.separated.disjoint G.frontier hb')
            (he' ▸ hout (u.edge x) h) hinside
        have hxi : u.leftFace (u.edge x) ∈ u.inside b :=
          leftFace_edge_mem_inside hxin
            (fun h => hdn (hx ▸ (hmem _).mpr h))
            (fun h => hen (((hg x).trans (congrArg m.edge hx)) ▸ (hmem _).mpr h))
        have he' : m.leftFace (g (u.edge x)) = m.leftFace z := by rw [hg, hx, he, hz]
        obtain ⟨y, hy⟩ := hex z (he' ▸ hcut (u.edge x) hin)
        exact ⟨y, hy, ((cut_face_iff H hc (b := y) hin).mp
          (he'.trans (congrArg m.leftFace hy).symm)) ▸ hxi⟩
    exact walk hpath rfl
  · rintro ⟨x, rfl, a, ha, han, hpath⟩
    have hab := leftFace_mem_inside ha han
    have walk {X : u.Face}
        (p : Relation.ReflTransGen
          (fun I J => ∃ a : u.Dart, u.leftFace a = I ∧ u.leftFace (u.edge a) = J ∧
            a ∉ b ∧ u.edge a ∉ b) (u.leftFace a) X)
        {z : u.Dart} (hz : u.leftFace z = X) :
        m.leftFace (g z) ∈ m.inside (b.map g) := by
      induction p generalizing z with
      | refl =>
        have he := (cut_face_iff H hc (b := z) (hinner a hab)).mpr hz.symm
        exact he ▸ leftFace_mem_inside (List.mem_map_of_mem ha)
          (fun h => han ((hmem _).mp ((hg a).symm ▸ h)))
      | @tail X Y p step ih =>
        obtain ⟨d, hd, he, hdn, hen⟩ := step
        have hin : u.leftFace (u.edge d) ∈ u.inside b :=
          he.symm ▸ ⟨a, ha, han, p.tail ⟨d,hd,he,hdn,hen⟩⟩
        have h := leftFace_edge_mem_inside (ih hd)
          (fun h => hdn ((hmem _).mp h)) (fun h => hen ((hmem _).mp ((hg d).symm ▸ h)))
        rw [← hg] at h
        exact ((cut_face_iff H hc (b := z) (hinner _ hin)).mpr (he.trans hz.symm)) ▸ h
    exact walk hpath rfl

/-- The pointed mark transports through a canonical cut on descendant
frontiers. Interior darts and boundary darts both retain their origins. -/
theorem cut_pointed_mark_iff {m : BMap} {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes)
    {s : WithHoles (H.filling hc).toRootedMap} {t : WithHoles m.toRootedMap}
    (F : CutGeometry s) (G : CutGeometry t) (hst : e.faces ⊆ t.faces)
    {b : List (H.filling hc).Dart} (hb : b ∈ s.holes) (hb' : b.map (H.incl hc) ∈ t.holes)
    (a : (H.filling hc).Dart) :
    m.origin (H.incl hc a) ∈ fillingVertices (b.map (H.incl hc)) ↔
      (H.filling hc).origin a ∈ fillingVertices b := by
  have hins := cut_inside_image H hc F G hst hb hb'
  constructor
  · rintro ⟨d, hd, h | h⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact ⟨x, (H.incl_isSubmap hc).origin_eq_iff.mpr hd, Or.inl hx⟩
    · obtain ⟨x, rfl, hx⟩ := (hins d).mp h
      exact ⟨x, (H.incl_isSubmap hc).origin_eq_iff.mpr hd, Or.inr hx⟩
  · rintro ⟨x, hx, h | h⟩
    · exact ⟨H.incl hc x, (H.incl_isSubmap hc).origin_eq_iff.mp hx, Or.inl (List.mem_map_of_mem h)⟩
    · exact ⟨H.incl hc x, (H.incl_isSubmap hc).origin_eq_iff.mp hx,
        Or.inr ((hins _).mpr ⟨x, rfl, h⟩)⟩

/-- A point in a slot has a representative in the canonical cut. -/
theorem exists_cut_point {m : BMap} {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes)
    {v : m.Vertex} (hv : v ∈ fillingVertices c) :
    ∃ a : (H.filling hc).Dart, m.origin (H.incl hc a) = v := by
  have hg := cut_fillingVia H hc
  rcases hv with ⟨d, hd, h | h⟩
  · rw [← hg.1] at h
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
    exact ⟨a, hd⟩
  · obtain ⟨a, _, rfl⟩ := hg.2.1.surjOn h
    exact ⟨a, hd⟩

/-- A face region is infinite exactly when its collection of darts is
infinite, since every face has finite degree. -/
private theorem infinite_faces_iff_darts (m : BMap) (S : Set m.Face) :
    S.Infinite ↔ {d : m.Dart | m.leftFace d ∈ S}.Infinite := by
  have hsurj : S ⊆ range m.leftFace := fun x _ => ⟨x.out, Quotient.out_eq x⟩
  constructor
  · intro h hfin
    exact h (Set.finite_of_finite_preimage hfin hsurj)
  · intro h hfin
    apply h
    apply (hfin.biUnion (t := fun x => {d : m.Dart | m.leftFace d = x}) fun x _ =>
      (m.face_finite x.out).subset (fun d hd => by
        exact Quotient.exact ((Quotient.out_eq x).trans hd.symm))).subset
    exact fun d hd => mem_iUnion₂.mpr ⟨m.leftFace d, hd, rfl⟩

/-- The infinite mark selects the same descendants on the two sides of the
cut. The map of darts gives a bijection of the two interior regions. -/
theorem cut_infinite_mark_iff {m : BMap} {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes)
    {s : WithHoles (H.filling hc).toRootedMap} {t : WithHoles m.toRootedMap}
    (F : CutGeometry s) (G : CutGeometry t) (hst : e.faces ⊆ t.faces)
    {b : List (H.filling hc).Dart} (hb : b ∈ s.holes) (hb' : b.map (H.incl hc) ∈ t.holes) :
    (m.inside (b.map (H.incl hc))).Infinite ↔ ((H.filling hc).inside b).Infinite := by
  rw [infinite_faces_iff_darts m, infinite_faces_iff_darts (H.filling hc)]
  have he : {d : m.Dart | m.leftFace d ∈ m.inside (b.map (H.incl hc))} =
      H.incl hc '' {d : (H.filling hc).Dart | (H.filling hc).leftFace d ∈ (H.filling hc).inside b} := by
    ext d
    exact (cut_inside_image H hc F G hst hb hb' d).trans
      ⟨fun ⟨a, ha, h⟩ => ⟨a, h, ha⟩, fun ⟨a, h, ha⟩ => ⟨a, ha, h⟩⟩
  rw [he]
  exact infinite_image_iff (H.incl_injective hc).injOn

private theorem exploredCutGeometry (A : EdgePeelingAlgorithm) (m : BMap)
    (hm : HasFiniteApproximants m) (n : ℕ) : CutGeometry (A.explore m n) := by
  obtain ⟨v, hfin, hs⟩ := exists_finite_explore_same A m hm n
  let : Finite v.Dart := hfin
  exact explore_cutGeometry A n hs hm

/-- At a later uniform-height slot, a localized window transports the
first zero of a marked turn whenever its mark agrees on corresponding
descendant cycles. -/
theorem cut_marked_turn_restart_and_window {m : BMap} (hm : HasFiniteApproximants m)
    {t : ℕ} {c : List m.Dart} (hc : c ∈ (layerAlgorithm.explore m t).holes)
    (H : CutGeometry (layerAlgorithm.explore m t)) {r k p : ℕ}
    (hh : ∀ a ∈ c, boundarySideHeight m a = r) (hlen : c.length = 2*p)
    (mu : List (H.filling hc).Dart → Prop) (mm : List m.Dart → Prop)
    [DecidablePred mu] [DecidablePred mm]
    (hmark : ∀ {s : WithHoles (H.filling hc).toRootedMap} {v : WithHoles m.toRootedMap},
      CutGeometry s → CutGeometry v → (layerAlgorithm.explore m t).faces ⊆ v.faces →
      ∀ a ∈ s.holes, a.map (H.incl hc) ∈ v.holes → (mm (a.map (H.incl hc)) ↔ mu a)) :
    let pu (l : List (List (H.filling hc).Dart)) := l.find? (fun a => decide (mu a))
    let pm (l : List (List m.Dart)) := l.find? (fun a => decide (mm a))
    layerAlgorithm.distSeq m pm k = (t, some c) →
    ∀ {δ : ℝ},
      let w := orientedPrefix largestLayerAlgorithm (H.filling hc) pu (2*p)
      w ∈ turnWindow δ p →
      watchedRemaining m pm r (k+prefixTurnTime w) = 0 ∧
        (∀ i < prefixTurnTime w, watchedRemaining m pm r (k+i) ≠ 0) ∧
        ∀ i ≤ prefixTurnTime w,
          |(layerAlgorithm.distHalfPerim m pm (k+i) : ℝ) / p - 1| ≤ δ := by
  dsimp only
  intro hstart δ hw
  let u := H.filling hc
  let A := largestLayerAlgorithm
  let G := layerAlgorithm
  let pu (l : List (List u.Dart)) := l.find? (fun a => decide (mu a))
  let pm (l : List (List m.Dart)) := l.find? (fun a => decide (mm a))
  let w := orientedPrefix A u pu (2*p)
  have hu := cut_hasFiniteApproximants hm G t hc H
  have hcomm (i j : ℕ) (ht : t ≤ j) (l : List (List u.Dart))
      (hs : ∀ a ∈ l, a ∈ (A.explore u (i+1)).holes ∧
        a.map (H.incl hc) ∈ (G.explore m (j+1)).holes) :
      pm (l.map (List.map (H.incl hc))) = (pu l).map (List.map (H.incl hc)) := by
    change (l.map (List.map (H.incl hc))).find? _ = (l.find? _).map _
    rw [List.find?_map]
    congr 1
    apply List.find?_congr
    intro a ha
    have H := hmark (exploredCutGeometry A u hu (i+1)) (exploredCutGeometry G m hm (j+1))
      (explore_faces_mono G m (ht.trans (Nat.le_succ j))) a (hs a ha).1 (hs a ha).2
    simpa only [Function.comp_apply, decide_eq_decide] using H
  have hobs := cut_watched_prefix_replay H hc hh hm hu hw.1 (prefixPerimeter w) (prefixLetter w)
    ((H.filling_perimeter hc).trans hlen) (prefixPerimeter_zero w) hw.2.2.1
    (fun _ hi => prefixPerimeter_succ hw hi) pu pm
    (fun _ _ => List.mem_of_find?_eq_some) (fun _ _ => List.mem_of_find?_eq_some)
    hcomm hstart (funext (prefixLetter_observed hw))
  have hword (i : Fin (2*p)) : orientedObservation layerAlgorithm m pm (k+i.val) = w i :=
    (hobs i).trans (prefixLetter_observed hw i).symm
  obtain ⟨hz,hpos⟩ := global_turn_eq_prefix_first_zero hm pm (fun _ _ => List.mem_of_find?_eq_some)
    (congrArg Prod.snd hstart) hlen hh hw hword
  have H := watchedPerimeter_eq_of_focused_window hm pm (fun _ _ => List.mem_of_find?_eq_some)
    (congrArg Prod.snd hstart) hlen hw hword
  refine ⟨hz,hpos,fun i hi => ?_⟩
  have hil := hi.trans (turnTime_le _ _ _ _)
  rw [H i hil]
  exact hw.2.2.2 i hil

theorem cut_marked_turn_restart {m : BMap} (hm : HasFiniteApproximants m)
    {t : ℕ} {c : List m.Dart} (hc : c ∈ (layerAlgorithm.explore m t).holes)
    (H : CutGeometry (layerAlgorithm.explore m t)) {r k p : ℕ}
    (hh : ∀ a ∈ c, boundarySideHeight m a = r) (hlen : c.length = 2*p)
    (mu : List (H.filling hc).Dart → Prop) (mm : List m.Dart → Prop)
    [DecidablePred mu] [DecidablePred mm]
    (hmark : ∀ {s : WithHoles (H.filling hc).toRootedMap} {v : WithHoles m.toRootedMap},
      CutGeometry s → CutGeometry v → (layerAlgorithm.explore m t).faces ⊆ v.faces →
      ∀ a ∈ s.holes, a.map (H.incl hc) ∈ v.holes → (mm (a.map (H.incl hc)) ↔ mu a)) :
    let pu (l : List (List (H.filling hc).Dart)) := l.find? (fun a => decide (mu a))
    let pm (l : List (List m.Dart)) := l.find? (fun a => decide (mm a))
    layerAlgorithm.distSeq m pm k = (t, some c) →
    ∀ {δ : ℝ},
      let w := orientedPrefix largestLayerAlgorithm (H.filling hc) pu (2*p)
      w ∈ turnWindow δ p →
      watchedRemaining m pm r (k+prefixTurnTime w) = 0 ∧
        ∀ i < prefixTurnTime w, watchedRemaining m pm r (k+i) ≠ 0 := by
  dsimp only
  intro hstart δ hw
  obtain ⟨hz,hpos,_⟩ := cut_marked_turn_restart_and_window hm hc H hh hlen mu mm hmark hstart hw
  exact ⟨hz,hpos⟩

/-- The infinite watch restarts in the infinite cut at the selected slot. -/
theorem cut_infinite_turn_restart {m : BMap} (hm : HasFiniteApproximants m)
    {t : ℕ} {c : List m.Dart} (hc : c ∈ (layerAlgorithm.explore m t).holes)
    (H : CutGeometry (layerAlgorithm.explore m t)) {r k p : ℕ}
    (hh : ∀ a ∈ c, boundarySideHeight m a = r) (hlen : c.length = 2*p)
    (hstart : layerAlgorithm.distSeq m (EdgePeelingAlgorithm.pickInfinite m.toRootedMap) k = (t, some c))
    {δ : ℝ}
    (hw : orientedPrefix largestLayerAlgorithm (H.filling hc)
      (EdgePeelingAlgorithm.pickInfinite (H.filling hc).toRootedMap) (2*p) ∈ turnWindow δ p) :
    let w := orientedPrefix largestLayerAlgorithm (H.filling hc)
      (EdgePeelingAlgorithm.pickInfinite (H.filling hc).toRootedMap) (2*p)
    watchedRemaining m (EdgePeelingAlgorithm.pickInfinite m.toRootedMap) r (k+prefixTurnTime w) = 0 ∧
      ∀ i < prefixTurnTime w, watchedRemaining m (EdgePeelingAlgorithm.pickInfinite m.toRootedMap) r (k+i) ≠ 0 :=
  cut_marked_turn_restart hm hc H hh hlen (fun a => ((H.filling hc).inside a).Infinite)
    (fun a => (m.inside a).Infinite) (fun F G h _ ha hm => cut_infinite_mark_iff H hc F G h ha hm)
    hstart hw

/-- The pointed watch restarts at the corresponding mark in the cut. -/
theorem cut_pointed_turn_restart {m : BMap} (hm : HasFiniteApproximants m)
    {t : ℕ} {c : List m.Dart} (hc : c ∈ (layerAlgorithm.explore m t).holes)
    (H : CutGeometry (layerAlgorithm.explore m t)) {r k p : ℕ}
    (a : (H.filling hc).Dart)
    (hh : ∀ b ∈ c, boundarySideHeight m b = r) (hlen : c.length = 2*p)
    (hstart : layerAlgorithm.distSeq m (EdgePeelingAlgorithm.pickPointed m.toRootedMap
      (m.origin (H.incl hc a))) k = (t, some c)) {δ : ℝ}
    (hw : orientedPrefix largestLayerAlgorithm (H.filling hc) (EdgePeelingAlgorithm.pickPointed
      (H.filling hc).toRootedMap ((H.filling hc).origin a)) (2*p) ∈ turnWindow δ p) :
    let pick := EdgePeelingAlgorithm.pickPointed m.toRootedMap (m.origin (H.incl hc a))
    let w := orientedPrefix largestLayerAlgorithm (H.filling hc) (EdgePeelingAlgorithm.pickPointed
      (H.filling hc).toRootedMap ((H.filling hc).origin a)) (2*p)
    watchedRemaining m pick r (k+prefixTurnTime w) = 0 ∧
      ∀ i < prefixTurnTime w, watchedRemaining m pick r (k+i) ≠ 0 :=
  cut_marked_turn_restart hm hc H hh hlen (fun b => (H.filling hc).origin a ∈ fillingVertices b)
    (fun b => m.origin (H.incl hc a) ∈ fillingVertices b)
    (fun F G h _ hb hm => cut_pointed_mark_iff H hc F G h hb hm a) hstart hw

end GrowthFragmentationMartingales.T68
