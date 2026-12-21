/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.MarkedDaughterStop

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical ENNReal NNReal

namespace GrowthFragmentationMartingales.T68R

open T68 T68W

/-- Push the stopped infinite filling law to a measurable readout. The
readout identification is required only on the continued infinite
slot of the stopped history. -/
theorem measure_infinite_markedDaughter_observation
    {q : ℕ → NNReal} {c₀ γ θ : ℝ} (hq : IsWeightClass q c₀ γ θ)
    (U : ℕ → Measure BMap) (hU : ∀ k ≥ 1, IsInfiniteBoltzmann q k (U k))
    {ℓ birth slot r n : ℕ} (hℓ : 1 ≤ ℓ)
    {m : BMap} [Finite m.Dart] (hp : m.perimeter = 2 * ℓ)
    (j : Fin (layerAlgorithm.explore m n).holes.length)
    {v : BMap} (hv : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore v n))
    (hmark : InfiniteLayerSupport v ∧ infiniteSlot layerAlgorithm v n j.val)
    (hstop : MarkedDaughterStop (fun d => (v.inside d).Infinite) birth slot r n j.val)
    {E : Type*} [MeasurableSpace E] {G : BMap → E} (hG : Measurable G) (O : BMap → E)
    (hO : ∀ {u : BMap}, InfiniteLayerSupport u →
      (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n) →
      MarkedDaughterStop (fun d => (u.inside d).Infinite) birth slot r n j.val →
      ∀ {c : List u.Dart}, (layerAlgorithm.explore u n).holes[j.val]? = some c →
        (u.inside c).Infinite → ∀ {w : BMap}, IsFilling c w.toRootedMap → O u = G w)
    {B : Set E} (hB : MeasurableSet B) :
    let S := {u | u ∈ IndexedFillingEvent (m := m) layerAlgorithm n j (fun _ => univ) ∧
        MarkedDaughterStop (fun d => (u.inside d).Infinite) birth slot r n j.val}
    U ℓ {u | u ∈ S ∧ O u ∈ B} =
      U ℓ S * ((U ((layerAlgorithm.explore m n).holes[j.val].length / 2)).map G) B := by
  intro S
  let C := G ⁻¹' B
  have H := measure_infinite_markedDaughter_restart hq U hU hℓ hp j hv hmark hstop (B := C) (hG hB)
  simp only [ite_self] at H
  rw [Measure.map_apply hG hB]
  refine Eq.trans ?_ H
  apply measure_congr
  filter_upwards [ae_infiniteLayerSupport hq hℓ (hU ℓ hℓ)] with u hu
  apply propext
  constructor
  · intro ⟨⟨⟨hs, hinf, hfill⟩, ht⟩, ho⟩
    refine ⟨⟨hs, hinf, fun i d hi hd => ?_⟩, ht⟩
    obtain ⟨w, _, hw⟩ := hfill i d hi hd
    by_cases h : i = j.val
    · subst i
      refine ⟨w, ?_, hw⟩
      change w ∈ (if j.val = j.val then C else univ)
      rw [ite_eq_left rfl]
      change G w ∈ B
      rwa [← hO hu hs ht hd (hinf d hd) hw]
    · exact ⟨w, by simp [h], hw⟩
  · intro ⟨⟨hs, hinf, hfill⟩, ht⟩
    have hj : j.val < (layerAlgorithm.explore u n).holes.length := (same_hole_count hs) ▸ j.isLt
    have hd := List.getElem?_eq_getElem hj
    obtain ⟨w, htest, hw⟩ := hfill j.val _ (notMem_empty _) hd
    refine ⟨⟨⟨hs, hinf, fun i d hi hd' => ?_⟩, ht⟩, ?_⟩
    · obtain ⟨w', _, hw'⟩ := hfill i d hi hd'
      exact ⟨w', mem_univ _, hw'⟩
    · change w ∈ (if j.val = j.val then C else univ) at htest
      rw [ite_eq_left rfl] at htest
      change G w ∈ B at htest
      exact (hO hu hs ht hd (hinf _ hd) hw).symm ▸ htest

end GrowthFragmentationMartingales.T68R
