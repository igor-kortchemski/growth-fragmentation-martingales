/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Maps
public import PlanarMapsGrowthFragmentations.Uipt.DartLimit

public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.UIPT
open RootedMap

namespace GrowthFragmentationMartingales.InfBoltzmann

/-- A face is visible when its entire orbit and the opposite dart of each
member of that orbit lie in the ball. -/
@[expose] def FaceVisible (T : RootedMap) (r : ℕ) (d : T.Dart) : Prop :=
  ∀ e, T.face.SameCycle d e → e ∈ near T r ∧ T.edge e ∈ near T r

private theorem face_eq_of_visible {T U : RootedMap} {r : ℕ} (f : BallIso r T U)
    {d : T.Dart} (h : FaceVisible T r d) {e : T.Dart} (he : T.face.SameCycle d e) :
    f.darts (T.face e) = U.face (f.darts e) := by
  obtain ⟨hea, heb⟩ := h e he
  change f.darts (T.vertex (T.edge e)) = U.vertex (U.edge (f.darts e))
  rw [f.vertex _ heb, (f.edge e hea _ heb).mp rfl]

private theorem face_pow_eq_of_visible {T U : RootedMap} {r : ℕ} (f : BallIso r T U)
    {d : T.Dart} (h : FaceVisible T r d) (n : ℕ) :
    f.darts ((T.face ^ n) d) = (U.face ^ n) (f.darts d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      face_eq_of_visible f h (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _)), ih]

private theorem face_period_of_visible {T U : RootedMap} {r : ℕ} (f : BallIso r T U)
    {d : T.Dart} (h : FaceVisible T r d) :
    minimalPeriod U.face (f.darts d) = minimalPeriod T.face d := by
  have hp (n : ℕ) : IsPeriodicPt T.face n d ↔ IsPeriodicPt U.face n (f.darts d) := by
    simp only [IsPeriodicPt, IsFixedPt, ← Equiv.Perm.coe_pow, ← face_pow_eq_of_visible f h]
    exact ⟨congrArg f.darts, f.bij.injOn
      (h _ (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _))).1 (h _ (.refl _ _)).1⟩
  apply Nat.dvd_antisymm
  · exact ((hp _).mp (isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd
  · exact ((hp _).mpr (isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd

private theorem face_subset_image_of_visible {T U : RootedMap} {r : ℕ} (f : BallIso r T U)
    {d : T.Dart} (h : FaceVisible T r d) :
    {e | U.face.SameCycle (f.darts d) e} ⊆ f.darts '' {e | T.face.SameCycle d e} := by
  let S := {e | T.face.SameCycle d e}
  have hc : BijOn T.face S S :=
    T.face.bijOn (fun _ => Equiv.Perm.sameCycle_apply_right)
  have hmap : BijOn U.face (f.darts '' S) (f.darts '' S) := by
    refine ⟨?_, U.face.injective.injOn, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨T.face a, hc.mapsTo ha, face_eq_of_visible f h ha⟩
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨b, hb, rfl⟩ := hc.surjOn ha
      exact ⟨f.darts b, ⟨b, hb, rfl⟩, (face_eq_of_visible f h hb).symm⟩
  rintro _ ⟨n, rfl⟩
  exact (hmap.perm_zpow n).mapsTo ⟨d, Equiv.Perm.SameCycle.refl _ _, rfl⟩

/-- Visibility of a completed face cycle is preserved by a ball isomorphism. -/
theorem faceVisible_of_ballIso {T U : RootedMap} {r : ℕ} (f : BallIso r T U)
    {d : T.Dart} (h : FaceVisible T r d) : FaceVisible U r (f.darts d) := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := face_subset_image_of_visible f h he
  obtain ⟨hna, hne⟩ := h a ha
  have hedge := (f.edge a hna _ hne).mp rfl
  exact ⟨f.bij.mapsTo hna, hedge ▸ f.bij.mapsTo hne⟩

/-- For a fixed neighborhood of a bipartite map, a sufficiently large ball
contains all the face cycles that meet that neighborhood. -/
theorem faces_eventually_visible (T : BMap) (s : ℕ) :
    ∃ r ≥ s, ∀ d ∈ near T.toRootedMap s, FaceVisible T.toRootedMap r d := by
  obtain ⟨V, hV, hball⟩ := T.planar s
  obtain ⟨f⟩ := BallIso.nonempty_iff.mpr hball
  let : Finite V.Dart := hV.1
  have hnear : (near T.toRootedMap s).Finite :=
    Set.finite_coe_iff.mp (Finite.of_injective
      (fun d : near T.toRootedMap s => f.darts d.val)
      (fun a b hab => Subtype.ext (f.bij.injOn a.property b.property hab)))
  let S := ⋃ d ∈ near T.toRootedMap s, {e | T.face.SameCycle d e}
  have hS : S.Finite := hnear.biUnion (fun d _ => T.face_finite d)
  let dist (d : T.Dart) := T.graph.dist (origin T.root) (origin d)
  obtain ⟨r, hr⟩ := (hS.image dist).exists_le
  refine ⟨max s (r + 1), le_max_left _ _, fun d hd e he => ?_⟩
  have hmem : e ∈ S := mem_iUnion₂.mpr ⟨d, hd, he⟩
  have hn : e ∈ near T.toRootedMap r := hr _ ⟨e, hmem, rfl⟩
  exact ⟨near_mono (by omega) hn, near_mono (le_max_right _ _) (edge_near_succ hn)⟩

/-- Compatible balls are realized by a bipartite map when, for each fixed
neighborhood, a later ball displays all the face cycles meeting it. -/
theorem exists_bmap_of_agree (T : ℕ → BMap)
    (hcompat : ∀ i, (T i).toRootedMap.AgreeUpTo (i + 1) (T (i + 1)).toRootedMap)
    (hvisible : ∀ s, ∃ r ≥ s, ∀ d ∈ near (T r).toRootedMap s, FaceVisible (T r).toRootedMap r d) :
    ∃ U : BMap, ∀ i, (T i).toRootedMap.AgreeUpTo i U.toRootedMap := by
  classical
  let f (i : ℕ) := Classical.choice (BallIso.nonempty_iff.mpr (hcompat i))
  let R := DartLimit.rootedMap f
  have hball (i : ℕ) : (T i).toRootedMap.AgreeUpTo i R := DartLimit.agree f i
  have hplan : R.IsPlanar := by
    intro r
    obtain ⟨V, hV, hTV⟩ := (T r).planar r
    exact ⟨V, hV, (agreeUpTo_equivalence r).trans ((agreeUpTo_equivalence r).symm (hball r)) hTV⟩
  have hface (d : R.Dart) :
      {e | R.face.SameCycle d e}.Finite ∧ Even (minimalPeriod R.face d) := by
    let s := R.graph.dist (origin R.root) (origin d)
    have hd : d ∈ near R s := (Nat.le_refl s : s ≤ s)
    obtain ⟨r, hr, hvisible⟩ := hvisible s
    obtain ⟨g⟩ := BallIso.nonempty_iff.mpr (hball r)
    have hg := g.symm.mapsTo_near hr hd
    have hv := hvisible _ hg
    have he := g.darts_symm_apply (near_mono hr hd)
    rw [← he]
    exact ⟨(((T r).face_finite _).image g.darts).subset (face_subset_image_of_visible g hv),
      face_period_of_visible g hv ▸ (T r).even_degree _⟩
  exact ⟨⟨R, hplan, fun d => (hface d).1, fun d => (hface d).2⟩, hball⟩

end GrowthFragmentationMartingales.InfBoltzmann
