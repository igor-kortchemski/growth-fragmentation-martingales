/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.InfiniteRestartReadout
public import GrowthFragmentationMartingales.Proofs.T68W.PointedRestartReadout

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical GrowthFragmentationMartingales.InfBoltzmann

namespace GrowthFragmentationMartingales.T68W

open T68 T68R

/-- The selected ordinary branches have their exact product law at a
infinite marked stop, including when the marked slot is frozen. -/
theorem map_infinite_ordinary_readout_row_at_marked_stop
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (U : ℕ → Measure BMap) (hU : ∀ l ≥ 1, IsInfiniteBoltzmann q l (U l))
    {ℓ birth slot r₀ n cutoff : ℕ} {m : BMap} [Finite m.Dart] (hℓ : 0 < ℓ) (hp : m.perimeter = 2*ℓ)
    (j : Fin (layerAlgorithm.explore m n).holes.length)
    {v : BMap} (hv : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore v n))
    (hmark : InfiniteLayerSupport v ∧ infiniteSlot layerAlgorithm v n j.val)
    (hstop : MarkedDaughterStop (fun d => (v.inside d).Infinite) birth slot r₀ n j.val)
    {I : Type*} [Fintype I] (k : I ↪ Fin (layerAlgorithm.explore m n).holes.length)
    (hk : ∀ i, k i ≠ j) (a : Fin (layerAlgorithm.explore m n).holes.length → List Bool)
    (r : Fin (layerAlgorithm.explore m n).holes.length → ℕ)
    (hlabel : ∀ i, (i ∈ range k) → retainedSlotAddress layerAlgorithm m cutoff n i.val = some (a i))
    (hr : ∀ i, (i ∈ range k) → ∀ d ∈ (layerAlgorithm.explore m n).holes[i], boundarySideHeight m d = r i)
    (hbefore : ∀ i, (i ∈ range k) → ∀ t < n, ¬ LayerSettled (r i) (layerAlgorithm.explore m t))
    (hmass : U ℓ {u : BMap | u ∈ IndexedFillingEvent (m := m) layerAlgorithm n j (fun _ => univ) ∧
      MarkedDaughterStop (fun d => (u.inside d).Infinite) birth slot r₀ n j.val} ≠ 0) :
    let E := {u : BMap | u ∈ IndexedFillingEvent (m := m) layerAlgorithm n j (fun _ => univ) ∧
      MarkedDaughterStop (fun d => (u.inside d).Infinite) birth slot r₀ n j.val}
    let L (i : Fin (layerAlgorithm.explore m n).holes.length) :=
      (layerAlgorithm.explore m n).holes[i].length / 2
    let F := finiteRetainedMarkedReadout ℓ cutoff
    let O (i) (u : BMap) := retainedMarkedReadout ℓ cutoff n (r i) (a i) u
    let μ := U ℓ
    let G (u) (i : I) := O (k i) u
    let Q (i : I) : Measure RetainedMarkedReadout := (boltzmannLaw q (L (k i))).map F
    (((μ E)⁻¹ • μ.restrict E).map G) = Measure.pi Q := by
  intro E L F O μ G Q
  have hpos (i) : 0 < L i := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m n))
    (List.getElem_mem i.isLt)
  have sup (l) (hl : 0 < l) : ∀ᵐ u ∂U l, HasFiniteApproximants u ∧ u.perimeter = 2*l :=
    (ae_hasFiniteApproximants (hU l hl)).and (P66.ae_perimeter_infiniteBoltzmann hq layerAlgorithm hl (hU l hl))
  let : IsProbabilityMeasure μ := (hU ℓ hℓ).1
  let (i : I) : IsProbabilityMeasure (Q i) := by
    let : IsProbabilityMeasure (boltzmannLaw q (L (k i))) :=
      N12.boltzmannLaw_prob q (hpos _) (partWfull_pos hq (hpos _)) (partWfull_ne_top hq (hpos _)).lt_top
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_finiteRetainedMarkedReadout ℓ cutoff).aemeasurable).2 inferInstance
  have hG : AEMeasurable G μ := aemeasurable_pi_iff.mpr fun i =>
    aemeasurable_retainedMarkedReadout (sup ℓ hℓ) ℓ cutoff n (r (k i)) (a (k i))
  change μ E ≠ 0 at hmass
  symm
  apply Measure.pi_eq
  intro B hB
  have htest := MeasurableSet.pi countable_univ fun i (_ : i ∈ (univ : Set I)) => hB i
  have hGr := hG.mono_measure (Measure.restrict_le_self (s := E))
  rw [Measure.map_apply_of_aemeasurable (hGr.smul_measure (μ E)⁻¹) htest,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply₀ (hGr.nullMeasurableSet_preimage htest)]
  have he : G ⁻¹' univ.pi B ∩ E =
      {u | u ∈ E ∧ O j u ∈ (univ : Set RetainedMarkedReadout) ∧ ∀ i, O (k i) u ∈ B i} := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_univ_pi, G, mem_ofPred_eq, mem_univ, true_and]
    exact and_comm
  change (μ E)⁻¹ * μ (G ⁻¹' univ.pi B ∩ E) = _
  rw [he, measure_infinite_markedDaughter_readout_rectangle_optional_tag hq U hU hℓ hp j hv hmark hstop k hk a r
    MeasurableSet.univ
    (fun i hi => hlabel i (hi.resolve_left fun h => h.2 rfl))
    (fun i hi => hr i (hi.resolve_left fun h => h.2 rfl))
    (fun i hi => hbefore i (hi.resolve_left fun h => h.2 rfl)) B hB,
    ← mul_assoc, ENNReal.inv_mul_cancel hmass (measure_ne_top μ E), one_mul]
  let : IsProbabilityMeasure (U (L j)) := (hU _ (hpos j)).1
  let : IsProbabilityMeasure ((U (L j)).map (retainedMarkedReadout ℓ cutoff 0 0 [])) :=
    (Measure.isProbabilityMeasure_map_iff
      (aemeasurable_retainedMarkedReadout (sup _ (hpos j)) ℓ cutoff 0 0 [])).2 inferInstance
  rw [measure_univ, one_mul]

/-- The selected ordinary branches have their exact product law at a
pointed marked stop, including when the marked slot is frozen. -/
theorem map_pointed_ordinary_readout_row_at_marked_stop
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ birth slot r₀ n cutoff : ℕ} {m : BMap} [Finite m.Dart] (hp : m.perimeter = 2*ℓ)
    (j : Fin (layerAlgorithm.explore m n).holes.length)
    {v : PMap} (hv : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore v.map n))
    (hmark : Finite v.map.Dart ∧ pointedSlot layerAlgorithm v n j.val)
    (hstop : MarkedDaughterStop (fun d => v.pt ∈ fillingVertices d) birth slot r₀ n j.val)
    {I : Type*} [Fintype I] (k : I ↪ Fin (layerAlgorithm.explore m n).holes.length)
    (hk : ∀ i, k i ≠ j) (a : Fin (layerAlgorithm.explore m n).holes.length → List Bool)
    (r : Fin (layerAlgorithm.explore m n).holes.length → ℕ)
    (hlabel : ∀ i, (i ∈ range k) → retainedSlotAddress layerAlgorithm m cutoff n i.val = some (a i))
    (hr : ∀ i, (i ∈ range k) → ∀ d ∈ (layerAlgorithm.explore m n).holes[i], boundarySideHeight m d = r i)
    (hbefore : ∀ i, (i ∈ range k) → ∀ t < n, ¬ LayerSettled (r i) (layerAlgorithm.explore m t))
    (hmass : pointedBoltzmannLaw q ℓ {u : PMap |
      (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u.map n) ∧
        PointedInHole layerAlgorithm n j.val univ u ∧
        MarkedDaughterStop (fun d => u.pt ∈ fillingVertices d) birth slot r₀ n j.val} ≠ 0) :
    let E := {u : PMap | (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u.map n) ∧
      PointedInHole layerAlgorithm n j.val univ u ∧
      MarkedDaughterStop (fun d => u.pt ∈ fillingVertices d) birth slot r₀ n j.val}
    let L (i : Fin (layerAlgorithm.explore m n).holes.length) :=
      (layerAlgorithm.explore m n).holes[i].length / 2
    let F := finiteRetainedMarkedReadout ℓ cutoff
    let O (i) (u : PMap) := finiteRetainedMarkedReadoutAt ℓ cutoff n (r i) (a i) u.map
    let μ := pointedBoltzmannLaw q ℓ
    let G (u) (i : I) := O (k i) u
    let Q (i : I) : Measure RetainedMarkedReadout := (boltzmannLaw q (L (k i))).map F
    (((μ E)⁻¹ • μ.restrict E).map G) = Measure.pi Q := by
  intro E L F O μ G Q
  have hpos (i) : 0 < L i := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m n))
    (List.getElem_mem i.isLt)
  have hℓ : 0 < ℓ := by have := perimeter_pos m; omega
  let : IsProbabilityMeasure μ :=
    N12.pointedBoltzmannLaw_prob q hℓ (partWpt_pos hq hℓ) (partWpt_ne_top hq hℓ).lt_top
  let (i : I) : IsProbabilityMeasure (Q i) := by
    let : IsProbabilityMeasure (boltzmannLaw q (L (k i))) :=
      N12.boltzmannLaw_prob q (hpos _) (partWfull_pos hq (hpos _)) (partWfull_ne_top hq (hpos _)).lt_top
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_finiteRetainedMarkedReadout ℓ cutoff).aemeasurable).2 inferInstance
  have hG : Measurable G := fun _ _ => trivial
  have hE : MeasurableSet E := trivial
  change μ E ≠ 0 at hmass
  symm
  apply Measure.pi_eq
  intro B hB
  have htest := MeasurableSet.pi countable_univ fun i (_ : i ∈ (univ : Set I)) => hB i
  rw [Measure.map_apply hG htest, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' hE]
  have he : μ (G ⁻¹' univ.pi B ∩ E) =
      μ {u | u ∈ E ∧ retainedMarkedReadout ℓ cutoff n (r j) (a j) u.map ∈
          (univ : Set RetainedMarkedReadout) ∧
        ∀ i, retainedMarkedReadout ℓ cutoff n (r (k i)) (a (k i)) u.map ∈ B i} := by
    apply measure_congr
    filter_upwards [ae_pointedBoltzmann_finiteDart q ℓ] with u hu
    apply propext
    simp only [mem_inter_iff, mem_preimage, mem_univ_pi, G, O, finiteRetainedMarkedReadoutAt,
      ite_eq_left hu, mem_univ, true_and]
    exact and_comm
  change (μ E)⁻¹ * μ (G ⁻¹' univ.pi B ∩ E) = _
  rw [he, measure_pointed_markedDaughter_readout_rectangle_optional_tag hq hp j hv hmark hstop k hk a r
    MeasurableSet.univ
    (fun i hi => hlabel i (hi.resolve_left fun h => h.2 rfl))
    (fun i hi => hr i (hi.resolve_left fun h => h.2 rfl))
    (fun i hi => hbefore i (hi.resolve_left fun h => h.2 rfl)) B hB,
    ← mul_assoc, ENNReal.inv_mul_cancel hmass (measure_ne_top μ E), one_mul]
  let : IsProbabilityMeasure (pointedBoltzmannLaw q (L j)) :=
    N12.pointedBoltzmannLaw_prob q (hpos _) (partWpt_pos hq (hpos _)) (partWpt_ne_top hq (hpos _)).lt_top
  let : IsProbabilityMeasure ((pointedBoltzmannLaw q (L j)).map (fun p : PMap => F p.map)) :=
    (Measure.isProbabilityMeasure_map_iff
      (show Measurable (fun p : PMap => F p.map) from fun _ _ => trivial).aemeasurable).2 inferInstance
  rw [measure_univ, one_mul]

end GrowthFragmentationMartingales.T68W
