/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Maps
public import PlanarMapsGrowthFragmentations.Peeling.FillingBasic
public import PlanarMapsGrowthFragmentations.Counting.MapIso

@[expose] public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open PlanarMapsGrowthFragmentations.Counting

namespace GrowthFragmentationMartingales.P63

/-- A filling has the perimeter of its specified boundary cycle. -/
theorem filling_perimeter {m u : RootedMap} {c : List m.Dart} (h : IsFilling c u) :
    u.perimeter = c.length := by
  obtain ⟨_, hb, _⟩ := h
  simpa only [List.length_map, length_boundary] using congrArg List.length hb

private theorem eq_of_same_label {m u v : RootedMap} {c : List m.Dart}
    {g : u.Dart → m.Dart} {g' : v.Dart → m.Dart}
    (h : IsFillingVia c u g) (h' : IsFillingVia c v g')
    {d : u.Dart} {d' : v.Dart} (he : g d = g' d')
    (hd : u.leftFace d ≠ u.externalFace ∨ d ∈ u.boundary)
    (hd' : v.leftFace d' ≠ v.externalFace ∨ d' ∈ v.boundary) :
    (u.leftFace d ≠ u.externalFace ↔ v.leftFace d' ≠ v.externalFace) ∧
      (d ∈ u.boundary ↔ d' ∈ v.boundary) := by
  have membership {w : RootedMap} {f : w.Dart → m.Dart} (hw : IsFillingVia c w f)
      {a : w.Dart} (ha : w.leftFace a ≠ w.externalFace ∨ a ∈ w.boundary) :
      (w.leftFace a ≠ w.externalFace ↔ m.leftFace (f a) ∈ m.inside c) ∧
        (a ∈ w.boundary ↔ f a ∈ c) := by
    obtain ⟨hb, hi, hj, _, _⟩ := hw
    constructor
    · refine ⟨fun hh => hi.mapsTo hh, fun hh => ?_⟩
      obtain ⟨b, hb', heq⟩ := hi.surjOn hh
      have hab := hj (Or.inl hb') ha heq
      exact hab ▸ hb'
    · rw [← hb]
      refine ⟨fun hmem => List.mem_map.mpr ⟨a, hmem, rfl⟩, fun hmem => ?_⟩
      obtain ⟨b, hb', heq⟩ := List.mem_map.mp hmem
      have hab := hj (Or.inr hb') ha heq
      exact hab ▸ hb'
  obtain ⟨hi, hb⟩ := membership h hd
  obtain ⟨hi', hb'⟩ := membership h' hd'
  rw [← he] at hi' hb'
  exact ⟨hi.trans hi'.symm, hb.trans hb'.symm⟩

/-- The isomorphism between two fillings identifies their ambient labels
on every inner or boundary dart. -/
theorem fillingVia_mapIso {m : RootedMap} {u v : BMap} {c : List m.Dart} (hc : c ≠ [])
    {g : u.Dart → m.Dart} {g' : v.Dart → m.Dart}
    (hg : IsFillingVia c u.toRootedMap g) (hg' : IsFillingVia c v.toRootedMap g') :
    ∃ F : MapIso u.toRootedMap v.toRootedMap, ∀ d,
      (u.leftFace d ≠ u.externalFace ∨ d ∈ u.boundary) → g d = g' (F.darts d) := by
  have hup := filling_perimeter ⟨g, hg⟩
  have hvp := filling_perimeter ⟨g', hg'⟩
  have hlen : u.perimeter = v.perimeter := hup.trans hvp.symm
  have hp : 0 < u.perimeter := hup.symm ▸ List.length_pos_iff.mpr hc
  have hp' : 0 < v.perimeter := hlen ▸ hp
  have hcont (k : ℕ) : g (contour u.toRootedMap k) = g' (contour v.toRootedMap k) :=
    contour_map_eq hp hp' (hg.1.trans hg'.1.symm) k
  have hb (k : ℕ) : contour u.toRootedMap k ∈ u.boundary :=
    mem_boundary_iff hp |>.mpr ⟨k, rfl⟩
  have hb' (k : ℕ) : contour v.toRootedMap k ∈ v.boundary :=
    mem_boundary_iff hp' |>.mpr ⟨k, rfl⟩
  let Q : u.Dart → v.Dart → Prop := fun d d' =>
    (u.leftFace d ≠ u.externalFace ∧ v.leftFace d' ≠ v.externalFace ∧ g d = g' d') ∨
    ∃ k, d = u.edge (contour u.toRootedMap k) ∧ d' = v.edge (contour v.toRootedMap k)
  have hext {d : u.Dart} {d' : v.Dart} (hd : d ∈ u.boundary) (hd' : d' ∈ v.boundary)
      (heq : g d = g' d') : Q (u.edge d) (v.edge d') := by
    obtain ⟨k, rfl⟩ := (mem_boundary_iff hp).mp hd
    refine Or.inr ⟨k, rfl, congrArg v.edge ?_⟩
    exact hg'.2.2.1 (Or.inr hd') (Or.inr (hb' k)) (heq.symm.trans (hcont k))
  have hQcont (k : ℕ) : Q (contour u.toRootedMap k) (contour v.toRootedMap k) := by
    have hm := (eq_of_same_label hg hg' (hcont k) (Or.inr (hb k)) (Or.inr (hb' k))).1
    by_cases h : u.leftFace (contour u.toRootedMap k) = u.externalFace
    · have h' := hm.not.mp (not_not_intro h)
      have hd : u.edge (contour u.toRootedMap k) ∈ u.boundary :=
        (boundary_mem hp _).mpr (by simpa only [u.edge_edge] using h)
      have hd' : v.edge (contour v.toRootedMap k) ∈ v.boundary :=
        (boundary_mem hp' _).mpr (by simpa only [v.edge_edge] using not_not.mp h')
      have hlabel :
          g (u.edge (contour u.toRootedMap k)) = g' (v.edge (contour v.toRootedMap k)) := by
        rw [hg.2.2.2.2 (contour u.toRootedMap k) (Or.inr (hb k)) (Or.inr hd),
          hg'.2.2.2.2 (contour v.toRootedMap k) (Or.inr (hb' k)) (Or.inr hd'), hcont]
      simpa only [u.edge_edge, v.edge_edge] using hext hd hd' hlabel
    · exact Or.inl ⟨h, hm.mp h, hcont k⟩
  have hedge {d : u.Dart} {d' : v.Dart} (h : Q d d') : Q (u.edge d) (v.edge d') := by
    rcases h with ⟨hi, hi', heq⟩ | ⟨k, rfl, rfl⟩
    · have hm := (eq_of_same_label hg hg' heq (Or.inl hi) (Or.inl hi')).2
      by_cases hd : d ∈ u.boundary
      · exact hext hd (hm.mp hd) heq
      · have ha : u.leftFace (u.edge d) ≠ u.externalFace := (boundary_mem hp _).not.mp hd
        have ha' : v.leftFace (v.edge d') ≠ v.externalFace :=
          (boundary_mem hp' _).not.mp (hm.not.mp hd)
        refine Or.inl ⟨ha, ha', ?_⟩
        rw [hg.2.2.2.2 _ (Or.inl hi) (Or.inl ha), hg'.2.2.2.2 _ (Or.inl hi') (Or.inl ha'), heq]
    · simpa only [u.edge_edge, v.edge_edge] using hQcont k
  have hface {d : u.Dart} {d' : v.Dart} (h : Q d d') : Q (u.face d) (v.face d') := by
    rcases h with ⟨hi, hi', heq⟩ | ⟨k, rfl, rfl⟩
    · refine Or.inl ⟨?_, ?_, ?_⟩
      · simpa only [leftFace_face] using hi
      · simpa only [leftFace_face] using hi'
      · rw [hg.2.2.2.1 _ hi, hg'.2.2.2.1 _ hi', heq]
    · refine Or.inr ⟨k + u.perimeter - 1, face_edge_contour_eq hp k, ?_⟩
      rw [hlen]
      exact face_edge_contour_eq hp' k
  have hfun {d : u.Dart} {a b : v.Dart} (ha : Q d a) (hb₀ : Q d b) : a = b := by
    rcases ha with ⟨hi, ha, he⟩ | ⟨i, rfl, rfl⟩ <;>
      rcases hb₀ with ⟨hi', hb₀, he'⟩ | ⟨j, hj, rfl⟩
    · exact hg'.2.2.1 (Or.inl ha) (Or.inl hb₀) (he.symm.trans he')
    · exact (hi ((congrArg RootedMap.leftFace hj).trans (external_edge_contour hp j))).elim
    · exact (hi' (external_edge_contour hp i)).elim
    · exact congrArg v.edge ((contour_eq_iff hp').mpr
        (hlen ▸ (contour_eq_iff hp).mp (u.edge.injective hj)))
  have hinj {a b : u.Dart} {d : v.Dart} (ha : Q a d) (hb₀ : Q b d) : a = b := by
    rcases ha with ⟨ha, hi, he⟩ | ⟨i, rfl, rfl⟩ <;>
      rcases hb₀ with ⟨hb₀, hi', he'⟩ | ⟨j, rfl, hj⟩
    · exact hg.2.2.1 (Or.inl ha) (Or.inl hb₀) (he.trans he'.symm)
    · exact (hi ((congrArg RootedMap.leftFace hj).trans (external_edge_contour hp' j))).elim
    · exact (hi' (external_edge_contour hp' i)).elim
    · exact congrArg u.edge ((contour_eq_iff hp).mpr
        (hlen.symm ▸ (contour_eq_iff hp').mp (v.edge.injective hj)))
  have hr : Q u.root v.root := hQcont 0
  have h₁ : ∀ d, ∃ d', Q d d' := dart_induction ⟨_, hr⟩
    (fun _ ⟨_, h⟩ => ⟨_, hedge h⟩) (fun _ ⟨_, h⟩ => ⟨_, hface h⟩)
  have h₂ : ∀ d', ∃ d, Q d d' := dart_induction ⟨_, hr⟩
    (fun _ ⟨_, h⟩ => ⟨_, hedge h⟩) (fun _ ⟨_, h⟩ => ⟨_, hface h⟩)
  choose F hF using h₁
  choose G hG using h₂
  let I : MapIso u.toRootedMap v.toRootedMap :=
    { darts := ⟨F, G, fun d => hinj (hG _) (hF d), fun d => hfun (hF _) (hG d)⟩
      root := hfun (hF _) hr
      edge := fun d => hfun (hF _) (hedge (hF d))
      vertex := fun d => by
        have h := hface (hedge (hF d))
        change Q (u.face (u.edge d)) (v.face (v.edge (F d))) at h
        rw [← vertex_eq_face_edge, ← vertex_eq_face_edge] at h
        exact hfun (hF _) h }
  refine ⟨I, fun d hd => ?_⟩
  change g d = g' (F d)
  rcases hF d with ⟨_, _, h⟩ | ⟨k, hk, hk'⟩
  · exact h
  · have hd' : d ∈ u.boundary := hd.resolve_left (by rw [hk]; exact not_not_intro (external_edge_contour hp k))
    have hdv : F d ∈ v.boundary := by
      apply (boundary_mem hp' _).mpr
      change v.leftFace (v.edge (I.darts d)) = v.externalFace
      rw [← I.edge d]
      apply (I.external_iff _).mp
      exact (boundary_mem hp _).mp hd'
    rw [hk', hk]
    exact (hg.2.2.2.2 _ (Or.inr (hb k)) (Or.inr (hk ▸ hd'))).trans
      ((congrArg m.edge (hcont k)).trans
        ((hg'.2.2.2.2 _ (Or.inr (hb' k)) (Or.inr (hk' ▸ hdv))).symm))

/-- The frozen filling relation determines a unique rooted isomorphism class
for a given nonempty cycle. -/
theorem filling_unique {m : RootedMap} {u v : BMap} {c : List m.Dart} (hc : c ≠ [])
    (hu : IsFilling c u.toRootedMap) (hv : IsFilling c v.toRootedMap) : u.Iso v := by
  obtain ⟨g, hg⟩ := hu
  obtain ⟨g', hg'⟩ := hv
  obtain ⟨F, _⟩ := fillingVia_mapIso hc hg hg'
  exact ⟨F.darts, F.root, fun d => ⟨F.edge d, F.vertex d⟩⟩

/-- Cutting along the starting boundary leaves exactly the nonexternal faces. -/
theorem inside_boundary {m : RootedMap} (hp : 0 < m.perimeter) :
    m.inside m.boundary = {f | f ≠ m.externalFace} := by
  have hne {f : m.Face} (hf : f ∈ m.inside m.boundary) : f ≠ m.externalFace := by
    obtain ⟨d, _, he, hpath⟩ := hf
    have hstart : m.leftFace d ≠ m.externalFace := by
      intro hd
      exact he ((boundary_mem hp _).mpr (by simpa only [m.edge_edge] using hd))
    induction hpath with
    | refl => exact hstart
    | tail _ hstep _ =>
      obtain ⟨a, _, ha, hmem, _⟩ := hstep
      intro h
      exact hmem ((boundary_mem hp _).mpr (ha.trans h))
  have allDarts (d : m.Dart) : m.leftFace d = m.externalFace ∨
      m.leftFace d ∈ m.inside m.boundary := by
    apply dart_induction (a := m.edge m.root) (P := fun a =>
      m.leftFace a = m.externalFace ∨ m.leftFace a ∈ m.inside m.boundary) (Or.inl rfl) _ _ d
    · intro a ha
      by_cases he : m.leftFace (m.edge a) = m.externalFace
      · exact Or.inl he
      · refine Or.inr ?_
        rcases ha with ha | ⟨b, hb, hb', hpath⟩
        · refine ⟨m.edge a, (boundary_mem hp _).mpr ?_, ?_, .refl⟩
          · simpa only [m.edge_edge] using ha
          · rw [m.edge_edge, boundary_mem hp]
            exact he
        · have ha' : m.leftFace a ≠ m.externalFace := hne ⟨b, hb, hb', hpath⟩
          exact ⟨b, hb, hb', hpath.tail ⟨a, rfl, rfl,
            fun h => he ((boundary_mem hp _).mp h),
            fun h => ha' (by simpa only [m.edge_edge] using (boundary_mem hp _).mp h)⟩⟩
    · intro a ha
      simpa only [leftFace_face] using ha
  ext f
  refine ⟨hne, fun hf => ?_⟩
  have h := allDarts f.out
  have hr : m.leftFace f.out = f := Quotient.out_eq f
  rw [hr] at h
  exact h.resolve_left hf

/-- The map itself is the filling of its initial hole. -/
theorem filling_start (m : BMap) (hp : 0 < m.perimeter) :
    IsFilling m.boundary m.toRootedMap := by
  refine ⟨id, List.map_id _, ?_, fun _ _ _ _ h => h, fun _ _ => rfl, fun _ _ _ => rfl⟩
  rw [inside_boundary hp]
  exact bijOn_id _

end GrowthFragmentationMartingales.P63
