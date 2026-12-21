/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.CutBirthReadout
public import GrowthFragmentationMartingales.Proofs.T68W.MarkedDaughterStop

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical ENNReal NNReal

namespace GrowthFragmentationMartingales.T68R

open T68 T68W

/-- On a tagged daughter's uniform continuation cylinder, the joint
binary coordinates and post-cut birth marks have the pushed-forward
pointed filling law. The geometric inputs concern the unpointed
frontier at that cylinder. -/
theorem measure_pointed_markedDaughter_retained_readout
    {q : ℕ → NNReal} {c₀ γ θ : ℝ} (hq : IsWeightClass q c₀ γ θ)
    {m : BMap} [Finite m.Dart] {ℓ start birth slot cutoff r r₀ : ℕ} (hp : m.perimeter = 2 * ℓ)
    {a : List Bool} (j : Fin (layerAlgorithm.explore m start).holes.length)
    {v : PMap} (hv : (layerAlgorithm.explore m start).Same (layerAlgorithm.explore v.map start))
    (hmark : Finite v.map.Dart ∧ pointedSlot layerAlgorithm v start j.val)
    (hstop : MarkedDaughterStop (fun d => v.pt ∈ fillingVertices d) birth slot r₀ start j.val)
    (hlabel : retainedSlotAddress layerAlgorithm m cutoff start j.val = some a)
    (hr : ∀ d ∈ (layerAlgorithm.explore m start).holes[j.val], boundarySideHeight m d = r)
    (hbefore : ∀ n < start, ¬ LayerSettled r (layerAlgorithm.explore m n))
    {B : Set RetainedMarkedReadout} (hB : MeasurableSet B) :
    let E := {u : PMap | (layerAlgorithm.explore m start).Same (layerAlgorithm.explore u.map start) ∧
      PointedInHole layerAlgorithm start j.val univ u ∧
      MarkedDaughterStop (fun d => u.pt ∈ fillingVertices d) birth slot r₀ start j.val}
    pointedBoltzmannLaw q ℓ {u | u ∈ E ∧ retainedMarkedReadout ℓ cutoff start r a u.map ∈ B} =
      pointedBoltzmannLaw q ℓ E *
        ((pointedBoltzmannLaw q ((layerAlgorithm.explore m start).holes[j.val].length / 2)).map
          (fun p => finiteRetainedMarkedReadout ℓ cutoff p.map)) B := by
  intro E
  let F (u : PMap) := finiteRetainedMarkedReadout ℓ cutoff u.map
  let C := F ⁻¹' B
  have hC : PMap.IsIsoInvariant C := by
    rintro u w ⟨f, hf, he, _⟩
    exact measurable_isoInvariant (measurable_finiteRetainedMarkedReadout ℓ cutoff hB) ⟨f, hf, he⟩
  have hF : Measurable F := fun _ _ => trivial
  rw [Measure.map_apply hF hB]
  refine Eq.trans ?_ (measure_pointed_markedDaughter_restart hq hp j hv hmark hstop hC)
  apply measure_congr
  filter_upwards [ae_pointedBoltzmann_finiteDart q ℓ] with u hu
  let : Finite u.map.Dart := hu
  have obs (hs : (layerAlgorithm.explore m start).Same (layerAlgorithm.explore u.map start))
      {d : List u.map.Dart} (hd : (layerAlgorithm.explore u.map start).holes[j.val]? = some d)
      {w : PMap} (hw : IsPointedFilling d w.map.toRootedMap w.pt u.pt) :
      retainedMarkedReadout ℓ cutoff start r a u.map ∈ B ↔ w ∈ C := by
    obtain ⟨c, hc, haddr, hh, hb⟩ := cutReadout_conditions_of_same j hlabel hr hbefore hs
    have Hc := Option.some.inj (hd.symm.trans hc)
    subst c
    let H := explore_cutGeometry layerAlgorithm start hs (finite_hasFiniteApproximants u.map)
    let hm := List.mem_of_getElem? hd
    let : Finite (H.filling hm).Dart := inferInstanceAs (Finite (cutDartSet u.map.toRootedMap d))
    have hiso := filling_unique (H.frontier.valid.nonempty _ hm) (H.isFilling hm) ⟨hw.choose, hw.choose_spec.1⟩
    rw [retainedMarkedReadout_eq_cut H hm haddr hh hb]
    exact measurable_isoInvariant (measurable_finiteRetainedMarkedReadout ℓ cutoff hB) hiso
  apply propext
  constructor
  · rintro ⟨⟨hs, hall, ht⟩, hobs⟩
    refine ⟨hs, fun d hd => ?_, ht⟩
    obtain ⟨hm, w, _, hw⟩ := hall d hd
    exact ⟨hm, w, (obs hs hd hw).mp hobs, hw⟩
  · rintro ⟨hs, hall, ht⟩
    have hj : j.val < (layerAlgorithm.explore u.map start).holes.length := by
      obtain ⟨f, hf⟩ := hs
      simpa only [hf.holes, List.length_map] using j.isLt
    have hd := List.getElem?_eq_getElem hj
    obtain ⟨_, w, hwB, hw⟩ := hall _ hd
    exact ⟨⟨hs, fun d hd => by
      obtain ⟨hm, v, _, hf⟩ := hall d hd
      exact ⟨hm, v, mem_univ _, hf⟩, ht⟩, (obs hs hd hw).mpr hwB⟩

end GrowthFragmentationMartingales.T68R
