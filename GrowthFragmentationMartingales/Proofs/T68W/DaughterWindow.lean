/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.DaughterPathLaw
public import GrowthFragmentationMartingales.Proofs.T68.OrdinaryRestartTurn

public section

open Filter MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.T68W

open T68

/-- The first twice-perimeter many own peels of the ordinary root
watch stay within a vanishing relative perimeter window. -/
theorem tendsto_ordinary_root_window_error
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun p : ℕ => boltzmannLaw q p {u | ∃ i ≤ 2*p,
      ε ≤ |(layerAlgorithm.perimLargest u i : ℝ) / p - 1|}) atTop (𝓝 0) := by
  obtain ⟨B,δ,_,hB,hδ,hgood⟩ :=
    exists_ordinary_localized_turn_test hq hθ (show 0 < (1 : ℝ≥0∞) by simp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hδ.eventually_lt_const hε, eventually_gt_atTop (0 : ℕ)] with p hp hp0
  apply measure_mono_ae
  filter_upwards [P64.ae_finiteDart_perimeter_boltzmannLaw q p] with u hu ⟨i,hi,he⟩
  let : Finite u.Dart := hu.1
  intro hmem
  let pick := @EdgePeelingAlgorithm.pickLargest u.Dart
  let w := orientedPrefix largestLayerAlgorithm u pick (2*p)
  have hw : w ∈ turnWindow (δ p) p := (hgood p u hmem (finite_hasFiniteApproximants u)).1
  have H := global_watched_prefix_eq_of_focused (finite_hasFiniteApproximants u)
    hw.1 (prefixPerimeter w) (prefixLetter w) hu.2 (prefixPerimeter_zero w)
    hw.2.2.1 (fun _ hj => prefixPerimeter_succ hw hj) pick
    (fun _ _ => List.mem_of_find?_eq_some) (funext (prefixLetter_observed hw))
  have hobs : ∀ j : Fin (2*p), orientedObservation layerAlgorithm u pick (0+j.val) = w j :=
    fun j => by simpa only [zero_add,orientedPrefix] using (congrFun H j).trans (prefixLetter_observed hw j).symm
  have hh := watchedPerimeter_eq_of_focused_window (finite_hasFiniteApproximants u) pick
    (fun _ _ => List.mem_of_find?_eq_some) (k := 0) (c := u.boundary) rfl
    ((length_boundary u.toRootedMap).trans hu.2) hw hobs i hi
  rw [zero_add] at hh
  change ε ≤ |(layerAlgorithm.distHalfPerim u pick i : ℝ) / p - 1| at he
  rw [hh] at he
  exact (not_lt_of_ge (he.trans (hw.2.2.2 i hi))) hp

/-- The conditional relative window error is bounded uniformly in the
birth history by the fresh root error at the recorded birth perimeter. -/
theorem eventually_ordinary_daughter_relative_window
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {ε : ℝ} (hε : 0 < ε) {ρ : ℝ≥0∞} (hρ : 0 < ρ) :
    ∃ K : ℕ, ∀ {m : BMap} [Finite m.Dart] {ℓ birth slot : ℕ} (_hℓ : 0 < ℓ)
      (_hmass : boltzmannLaw q ℓ {u | (layerAlgorithm.explore m birth).Same
        (layerAlgorithm.explore u birth)} ≠ 0),
      let p := daughterHalfPerim m birth slot 0
      K ≤ p → 0 < p →
      daughterConditionalLaw q ℓ m birth {u | ∃ i ≤ 2*p,
        ε ≤ |(daughterPerim u birth slot i : ℝ) / p - 1|} < ρ := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((tendsto_ordinary_root_window_error hq hθ hε).eventually_lt_const hρ)
  refine ⟨K,?_⟩
  intro m _ ℓ birth slot hℓ hm p hKp hp
  let η := daughterConditionalLaw q ℓ m birth
  let A := layerAlgorithm
  let S : Set (ℕ → ℕ) := {z | ∃ i ≤ 2*p, ε ≤ |(z i : ℝ) / p - 1|}
  have hS : MeasurableSet S := by
    rw [show S = ⋃ i : Fin (2*p+1), {z | ε ≤ |(z i : ℝ) / p - 1|} by
      ext z
      exact ⟨fun ⟨i,hi,h⟩ => mem_iUnion.mpr ⟨⟨i,by omega⟩,h⟩,
        fun h => by
          obtain ⟨i,hi⟩ := mem_iUnion.mp h
          exact ⟨i,by have := i.isLt; omega,hi⟩⟩]
    exact MeasurableSet.iUnion fun i => measurableSet_le measurable_const
      ((measurable_of_countable (fun n : ℕ => |(n : ℝ) / p - 1|)).comp (measurable_pi_apply _))
  have hη : AEMeasurable (fun u i => daughterPerim u birth slot i) η := by
    apply aemeasurable_pi_iff.mpr
    intro i
    dsimp only [η,daughterConditionalLaw]
    let h := aemeasurable_daughterPerim (q := q) ℓ birth slot i
    exact ⟨h.mk _, h.measurable_mk, Measure.ae_smul_measure
      (ae_mono Measure.restrict_le_self h.ae_eq_mk) (_ : ℝ≥0∞)⟩
  have hroot : AEMeasurable (fun u i => A.perimLargest u i) (boltzmannLaw q p) :=
    aemeasurable_pi_iff.mpr (P66.aemeasurable_perimLargest layerAlgorithm_exhaustive p)
  have H := congrArg (fun (μ : Measure (ℕ → ℕ)) => μ S)
    (daughterConditionalLaw_map_perim hq hℓ hm hp)
  rw [Measure.map_apply_of_aemeasurable hη hS,Measure.map_apply_of_aemeasurable hroot hS] at H
  exact H.trans_lt (hK p hKp)

end GrowthFragmentationMartingales.T68W
