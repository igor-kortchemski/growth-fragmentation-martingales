/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.InfiniteMeshTurn
public import GrowthFragmentationMartingales.Proofs.ExistsInfiniteBoltzmann

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles PlanarMapsGrowthFragmentations.Counting
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

private theorem leftFace_inside_map {T V : RootedMap} (f : MapIso T V)
    (c : List T.Dart) {X : T.Face} (h : X ∈ T.inside c) :
    f.faces X ∈ V.inside (c.map f.darts) := by
  obtain ⟨d,hd,he,h⟩ := h
  have hm (x : T.Dart) : f.darts x ∈ c.map f.darts ↔ x ∈ c :=
    List.mem_map_of_injective f.darts.injective
  refine ⟨f.darts d,(hm d).mpr hd,by rw [← f.edge]; exact (hm _).not.mpr he,?_⟩
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨b,rfl,rfl,hb,hb'⟩ := hs
    exact ih.tail ⟨f.darts b,(f.faces_leftFace b).symm,
      by rw [← f.edge,f.faces_leftFace],(hm _).not.mpr hb,
      by rw [← f.edge]; exact (hm _).not.mpr hb'⟩

private theorem pointedIso_symm {u v : PMap} (h : u.Iso v) : v.Iso u := by
  obtain ⟨f,hr,hf,hpt⟩ := h
  refine ⟨f.symm,(Equiv.symm_apply_eq f).mpr hr.symm,fun d => ⟨?_,?_⟩,?_⟩
  · apply f.injective
    simp only [Equiv.apply_symm_apply, (hf _).1]
  · apply f.injective
    simp only [Equiv.apply_symm_apply, (hf _).2]
  · intro d hd
    let a : u.map.Dart := Quotient.out u.pt
    have ha : u.map.origin a = u.pt := Quotient.out_eq u.pt
    let F : MapIso u.map.toRootedMap v.map.toRootedMap :=
      ⟨f,hr,fun d => (hf d).1,fun d => (hf d).2⟩
    apply F.vertices.injective
    rw [F.vertices_origin, ← ha, F.vertices_origin]
    change v.map.origin (f (f.symm d)) = v.map.origin (f a)
    simpa only [Equiv.apply_symm_apply] using hd.trans (hpt a ha).symm

private theorem pointedCylinder_iso_forward {A : EdgePeelingAlgorithm} {m : BMap} [Finite m.Dart]
    {n : ℕ} (j : Fin (A.explore m n).holes.length) {u v : PMap} [Finite u.map.Dart]
    (h : u.Iso v) (hu : u ∈ pointedVisibleCylinder A n j) :
    v ∈ pointedVisibleCylinder A n j := by
  obtain ⟨f,hr,hf,hpt⟩ := h
  let F : MapIso u.map.toRootedMap v.map.toRootedMap :=
    ⟨f,hr,fun d => (hf d).1,fun d => (hf d).2⟩
  have hEmbedding : SideEmbedding (A.explore u.map n) f :=
    ⟨f.injective.injOn, ((hf u.map.root).1).trans (congrArg v.map.edge hr),
      fun d _ => F.face d, fun d _ => (hf d).1⟩
  have hp := perimeter_pos u.map
  have hIso : IsIso f (A.explore u.map n) (A.explore v.map n) := by
    rw [replay_image A hp hEmbedding n le_rfl]
    exact hEmbedding.image_iso subset_rfl le_rfl
      (frontier_of_reachable hp (explore_reachable A u.map n))
  have hac : across (T := u.map.toRootedMap) (T' := v.map.toRootedMap) f = f := by
    funext d
    unfold across
    rw [(hf d).1, v.map.edge_edge]
  refine ⟨same_trans (valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m n))
    hu.1 ⟨f,hIso⟩,fun b hb => ?_⟩
  rw [hIso.holes, hac, List.getElem?_map] at hb
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨d,hd,hd'⟩ := hu.2 c hc
  refine ⟨f d,hpt d hd,hd'.imp (fun h => List.mem_map_of_mem h) (fun h => ?_)⟩
  exact (F.faces_leftFace d) ▸ leftFace_inside_map F c h

/-- On finite maps the marked history event is invariant under rooted
pointed isomorphisms. -/
theorem pointedVisibleCylinder_finite_isoInvariant {A : EdgePeelingAlgorithm} {m : BMap}
    [Finite m.Dart] {n : ℕ} (j : Fin (A.explore m n).holes.length) :
    PMap.IsIsoInvariant {u | Finite u.map.Dart ∧ u ∈ pointedVisibleCylinder A n j} := by
  intro u v h
  have forward : ∀ {u v : PMap}, u.Iso v →
      Finite u.map.Dart ∧ u ∈ pointedVisibleCylinder A n j →
      Finite v.map.Dart ∧ v ∈ pointedVisibleCylinder A n j := by
    intro u v h ⟨hu,hm⟩
    let : Finite u.map.Dart := hu
    have hv : Finite v.map.Dart := by obtain ⟨f,_,_,_⟩ := h; exact Finite.of_equiv _ f
    exact ⟨hv,pointedCylinder_iso_forward j h hm⟩
  exact ⟨forward h,forward (pointedIso_symm h)⟩

/-- A localized focused word on a finite pointed map is read from a
finite history and its terminal marked slot. -/
theorem exists_pointedVisibleCylinder_of_window {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ) {p : ℕ} {δ : ℝ}
    {w : TurnPrefix p} (hw : w ∈ turnWindow δ p) :
    ∃ (m : BMap), Finite m.Dart ∧ ∃ j : Fin (largestLayerAlgorithm.explore m (2*p)).holes.length,
      ∀ (u : PMap) [Finite u.map.Dart], u.map.perimeter = 2*p →
        (orientedPrefix largestLayerAlgorithm u.map
          (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt) (2*p) = w ↔
          u ∈ pointedVisibleCylinder largestLayerAlgorithm (2*p) j) := by
  let A := largestLayerAlgorithm
  let P := prefixPerimeter w
  let word := prefixLetter w
  have hp0 := hw.1
  have hP := prefixPerimeter_zero w
  have hwin := hw.2.2.1
  have hinc (i : ℕ) (hi : i < 2*p) := prefixPerimeter_succ hw hi
  obtain ⟨j,hslot,_,_⟩ := measure_markedGeometricWordEvent hq hθ hp0 (2*p) P word hP hwin hinc
  obtain ⟨m,hm,hper,hletters,_⟩ := exists_realized_word hp0 (2*p) P word hP hwin hinc
  let : Finite m.Dart := hm
  have hEq := geometricWordEvent_eq_cylinder A P word hper hletters
  have hmE : m ∈ geometricWordEvent A p (2*p) P word := by rw [hEq]; exact same_refl _
  obtain ⟨z,hz,_,_⟩ := hslot m hmE
  let i : Fin (A.explore m (2*p)).holes.length := ⟨j,(List.getElem?_eq_some_iff.mp hz).1⟩
  refine ⟨m,hm,i,fun u _ hu => ?_⟩
  have HH := watched_iff_marked_geometric (finite_hasFiniteApproximants u.map) hp0 (by omega)
    P word hu hP hwin hinc (fun d => u.pt ∈ fillingVertices d) j (hslot u.map)
    (fun _ hb hm _ hi => exists_pointed_hole_of_terminal A u hi hb hm)
    (fun _ b hb hmb d hd hmd => pointed_hole_unique A u (2*p) hd hb hmd hmb)
  have he : w = fun i => some (word i.val) := funext (prefixLetter_observed hw)
  dsimp only at HH
  rw [← he,hEq] at HH
  exact HH

private theorem pointed_goodPrefix_isoInvariant {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ) (p : ℕ) (δ : ℝ) (ε : ℝ≥0∞) :
    PMap.IsIsoInvariant {u | Finite u.map.Dart ∧ u.map.perimeter = 2*p ∧
      let w := orientedPrefix largestLayerAlgorithm u.map
        (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt) (2*p)
      w ∈ turnWindow δ p ∧ edist ((prefixTurnTime w : ℝ) / p) (2 / aq q γ) < ε} := by
  have forward : ∀ {u v : PMap}, u.Iso v → Finite u.map.Dart → u.map.perimeter = 2*p →
      ∀ {w : TurnPrefix p}, w ∈ turnWindow δ p →
        orientedPrefix largestLayerAlgorithm u.map
          (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt) (2*p) = w →
        Finite v.map.Dart ∧ v.map.perimeter = 2*p ∧
        orientedPrefix largestLayerAlgorithm v.map
          (EdgePeelingAlgorithm.pickPointed v.map.toRootedMap v.pt) (2*p) = w := by
    intro u v huv hu hp w hwin hw
    let : Finite u.map.Dart := hu
    obtain ⟨m,hm,j,H⟩ := exists_pointedVisibleCylinder_of_window hq hθ hwin
    let : Finite m.Dart := hm
    obtain ⟨hv,hv'⟩ := (pointedVisibleCylinder_finite_isoInvariant j u v huv).mp ⟨hu,(H u hp).mp hw⟩
    let : Finite v.map.Dart := hv
    obtain ⟨f,hr,hf,_⟩ := huv
    let F : MapIso u.map.toRootedMap v.map.toRootedMap :=
      ⟨f,hr,fun d => (hf d).1,fun d => (hf d).2⟩
    have Hper := F.perimeter.symm.trans hp
    exact ⟨hv,Hper,(H v Hper).mpr hv'⟩
  intro u v h
  constructor
  · intro ⟨hu,hp,hwin,ht⟩
    obtain ⟨hv,hp',he⟩ := forward h hu hp hwin rfl
    exact ⟨hv,hp',he.symm ▸ hwin,he.symm ▸ ht⟩
  · intro ⟨hv,hp,hwin,ht⟩
    obtain ⟨hu,hp',he⟩ := forward (pointedIso_symm h) hv hp hwin rfl
    exact ⟨hu,hp',he.symm ▸ hwin,he.symm ▸ ht⟩

/-- An isomorphism-invariant good filling test for the pointed turn.
On its complement the pointed Boltzmann mass tends to zero. -/
theorem exists_pointed_localized_turn_test {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (B : ℕ → Set PMap) (δ : ℕ → ℝ), (∀ p, PMap.IsIsoInvariant (B p)) ∧
      Tendsto (fun p => pointedBoltzmannLaw q p (B p)ᶜ) atTop (𝓝 0) ∧
      Tendsto δ atTop (𝓝 0) ∧
      ∀ p u, u ∈ B p →
        let w := orientedPrefix largestLayerAlgorithm u.map
          (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt) (2*p)
        w ∈ turnWindow (δ p) p ∧ edist ((prefixTurnTime w : ℝ) / p) (2 / aq q γ) < ε := by
  let U (p : ℕ) := if hp : 1 ≤ p then
    (existsInfiniteBoltzmann_proof q c γ θ hq p hp).choose else 0
  have hU (p : ℕ) (hp : 1 ≤ p) : IsInfiniteBoltzmann q p (U p) := by
    simpa only [U,dite_eq_left hp] using (existsInfiniteBoltzmann_proof q c γ θ hq p hp).choose_spec
  obtain ⟨δ,hδ,_,ht,_,hw⟩ := tendsto_distinguished_prefix_turn_and_window hq hθ U hU hε
  let W (p : ℕ) (u : PMap) := orientedPrefix largestLayerAlgorithm u.map
    (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt) (2*p)
  let B (p : ℕ) := {u | Finite u.map.Dart ∧ u.map.perimeter = 2*p ∧
    W p u ∈ turnWindow (δ p) p ∧ edist ((prefixTurnTime (W p u) : ℝ) / p) (2 / aq q γ) < ε}
  refine ⟨B,δ,fun p => pointed_goodPrefix_isoInvariant hq hθ p (δ p) ε,?_,hδ,fun _ _ h => h.2.2⟩
  have H := ht.add hw
  rw [add_zero] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => bot_le) ?_
  intro p
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [ae_pointedBoltzmann_finiteDart q p,ae_pointedBoltzmann_perimeter q p] with u hu hp hb
  by_cases h : W p u ∈ turnWindow (δ p) p
  · exact Or.inl (le_of_not_gt fun he => hb ⟨hu,hp,h,he⟩)
  · exact Or.inr h

end GrowthFragmentationMartingales.T68
