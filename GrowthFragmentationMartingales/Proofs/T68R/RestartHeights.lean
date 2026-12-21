/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.CutTurn
public import GrowthFragmentationMartingales.Proofs.T68.LayerTurn

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68R

open T68

/-- A cut path of length `n` reaches ambient height at most `r+n`.
The ambient heights of all exterior representatives are bounded by `r`. -/
private theorem cut_ambient_height_upper {m : BMap} {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes) {r : ℕ}
    (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) ≤ r)
    {s : WithHoles (H.filling hc).toRootedMap} {n : ℕ} {d : (H.filling hc).Dart}
    (hp : ExploredPath s n d) :
    faceHeight m.toRootedMap (m.leftFace (H.incl hc d)) ≤ r+n := by
  let u := H.filling hc
  let g := H.incl hc
  have hg := cut_fillingVia H hc
  have hout (a : u.Dart) (ha : u.leftFace a = u.externalFace) :
      faceHeight m.toRootedMap (m.leftFace (g a)) ≤ r := by
    let : SeparatedHoles e := H.separated
    obtain ⟨i, hi⟩ := (cutExteriorEquiv H.frontier hc).surjective
      ⟨a, (cutRootedMap_external_iff H.frontier hc a).mp ha⟩
    have he : g a = m.edge (c.get i) :=
      (congrArg (fun x => x.val.val) hi).symm.trans (cutExteriorEquiv_val H.frontier hc i)
    rw [he]
    exact hh _ (List.getElem_mem i.isLt)
  change faceHeight m.toRootedMap (m.leftFace (g d)) ≤ r+n
  induction hp with
  | root =>
    exact (hout (u.edge u.root) rfl).trans (Nat.le_add_right _ _)
  | @face n a _ ih =>
    by_cases ha : u.leftFace a = u.externalFace
    · have hfa : u.leftFace (u.face a) = u.externalFace := (leftFace_face _).trans ha
      exact (hout _ hfa).trans (Nat.le_add_right _ _)
    · have he : g (u.face a) = m.face (g a) := hg.2.2.2.1 a ha
      rwa [he, leftFace_face]
  | @cross n a _ _ ih =>
    have he : g (u.edge a) = m.edge (g a) := H.incl_edge hc a
    rw [he]
    have h := faceHeight_edge_le m.toRootedMap (m.edge (g a))
    rw [m.edge_edge] at h
    omega

/-- An explored path arriving inside the hole has length at least the
lower boundary height plus the height measured in the cut. In the induction the
last entrance into the hole takes place across the original boundary. -/
private theorem cut_height_lower {m : BMap} {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes) {r : ℕ}
    (hh : ∀ a ∈ c, r ≤ faceHeight m.toRootedMap (m.leftFace (m.edge a)))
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
      have hr : r ≤ faceHeight m.toRootedMap (m.leftFace a) := by
        simpa only [m.edge_edge] using hh _ hcy
      have hbound := hr.trans hpath.height_le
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

/-- Cutting a hole whose exterior spans two consecutive heights
changes the height origin by its lower height, with error at most one. -/
theorem cut_height_between {m : BMap} {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes) {r : ℕ}
    (hh : ∀ a ∈ c, r ≤ faceHeight m.toRootedMap (m.leftFace (m.edge a)) ∧
      faceHeight m.toRootedMap (m.leftFace (m.edge a)) ≤ r + 1)
    (d : (H.filling hc).Dart) :
    let a := faceHeight (H.filling hc).toRootedMap ((H.filling hc).leftFace d)
    let b := faceHeight m.toRootedMap (m.leftFace (H.incl hc d))
    r + a ≤ b ∧ b ≤ r + a + 1 := by
  let : SeparatedHoles e := H.separated
  let u := H.filling hc
  change r + faceHeight u.toRootedMap (u.leftFace d) ≤ _ ∧ _ ≤ _
  constructor
  · by_cases hd : u.leftFace d = u.externalFace
    · obtain ⟨i, hi⟩ := (cutExteriorEquiv H.frontier hc).surjective
        ⟨d, (cutRootedMap_external_iff H.frontier hc d).mp hd⟩
      have he : H.incl hc d = m.edge (c.get i) :=
        (congrArg (fun x => x.val.val) hi).symm.trans (cutExteriorEquiv_val H.frontier hc i)
      rw [hd, (faceHeight_eq_zero _ _).mpr rfl, add_zero, he]
      exact (hh _ (List.getElem_mem i.isLt)).1
    · have hin : m.leftFace (H.incl hc d) ∈ m.inside c :=
        not_not.mp ((cutRootedMap_external_iff H.frontier hc d).not.mp hd)
      exact cut_height_lower H hc (fun a ha => (hh a ha).1)
        (full_exploredPath m (H.incl hc d)) hin
  · simpa only [Nat.add_right_comm] using
      cut_ambient_height_upper H hc (fun a ha => (hh a ha).2) (full_exploredPath u d)

/-- The height distortion bound applies at every actual layer restart,
including a newly born daughter with a nonuniform exterior. -/
theorem exists_layer_cut_height_between (m : BMap) (hm : HasFiniteApproximants m)
    (n : ℕ) (H : CutGeometry (layerAlgorithm.explore m n)) :
    ∃ r : ℕ, ∀ {c : List m.Dart} (hc : c ∈ (layerAlgorithm.explore m n).holes)
      (d : (H.filling hc).Dart),
      let a := faceHeight (H.filling hc).toRootedMap ((H.filling hc).leftFace d)
      let b := faceHeight m.toRootedMap (m.leftFace (H.incl hc d))
      r + a ≤ b ∧ b ≤ r + a + 1 := by
  obtain ⟨r, hr⟩ := layerAlgorithm_cycleLayerBlocks_of_approximants m hm n
  refine ⟨r, fun {c} hc => cut_height_between H hc ?_⟩
  intro a ha
  obtain ⟨u, v, huv, hlu, hlv⟩ := hr c hc
  have hmem := huv.mem_iff.mp ha
  rcases List.mem_append.mp hmem with hu | hv
  · simp [hlu a hu]
  · simp [hlv a hv]

end GrowthFragmentationMartingales.T68R
