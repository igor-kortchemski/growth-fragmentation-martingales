/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
A projected density can depend on the horizon used to bound it. If all those
densities give the same observation law and the increasing lower bounds
exhaust a probability density, Fatou's lemma gives the open-set inequalities
for convergence of the weighted observation laws.
-/

public section

open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace GrowthFragmentationMartingales.T68P

/-- Almost-sure observation convergence and increasing lower bounds on projected
densities yield weak convergence of the weighted laws. -/
theorem tendsto_weightedLaw_of_projected_liminf
    {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} {Y : ℕ → Ω → E} {X : Ω → E}
    {D : ℕ → ℕ → Ω → ℝ≥0∞} {V : ℕ → Ω → ℝ≥0∞}
    {Q : ℕ → ProbabilityMeasure E} {P : ProbabilityMeasure E}
    (hY : ∀ n, AEMeasurable (Y n) μ) (hX : AEMeasurable X μ)
    (hD : ∀ k n, AEMeasurable (D k n) μ) (hV : ∀ k, AEMeasurable (V k) μ)
    (hmono : ∀ᵐ w ∂μ, Monotone fun k => V k w)
    (hlim : ∀ᵐ w ∂μ, Tendsto (fun n => Y n w) atTop (𝓝 (X w)))
    (hle : ∀ k, ∀ᵐ w ∂μ, V k w ≤ liminf (fun n => D k n w) atTop)
    (hQ : ∀ k n, (Q n : Measure E) = (μ.withDensity (D k n)).map (Y n))
    (hP : (P : Measure E) = (μ.withDensity (fun w => ⨆ k, V k w)).map X) :
    Tendsto Q atTop (𝓝 P) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  let S := X ⁻¹' G
  let S' (n : ℕ) := Y n ⁻¹' G
  have hS : NullMeasurableSet S μ := hX.nullMeasurableSet_preimage hG.measurableSet
  have hS' (n : ℕ) : NullMeasurableSet (S' n) μ :=
    (hY n).nullMeasurableSet_preimage hG.measurableSet
  rw [hP, Measure.map_apply_of_aemeasurable
    (hX.mono_ac (withDensity_absolutelyContinuous _ _)) hG.measurableSet, withDensity_apply₀ _ hS,
    ← lintegral_indicator₀ hS]
  have hI : (S.indicator (fun w => ⨆ k, V k w)) = fun w => ⨆ k, S.indicator (V k) w := by
    funext w
    by_cases hw : w ∈ S <;> simp [hw]
  rw [hI, lintegral_iSup' (fun k => (hV k).indicator₀ hS) (hmono.mono fun w hw i j hij =>
    Set.indicator_le_indicator' (fun _ => hw hij))]
  refine iSup_le fun k => ?_
  have hL (n : ℕ) : (Q n : Measure E) G = ∫⁻ w, (S' n).indicator (D k n) w ∂μ := by
    rw [hQ k n, Measure.map_apply_of_aemeasurable
      ((hY n).mono_ac (withDensity_absolutelyContinuous _ _)) hG.measurableSet,
      withDensity_apply₀ _ (hS' n), lintegral_indicator₀ (hS' n)]
  simp_rw [hL]
  refine (lintegral_mono_ae ?_).trans (lintegral_liminf_le' (fun n => (hD k n).indicator₀ (hS' n)))
  filter_upwards [hlim, hle k] with w hw hkw
  by_cases hmem : w ∈ S
  · have he : ∀ᶠ n in atTop, w ∈ S' n := hw.eventually (hG.mem_nhds hmem)
    have hE : (fun n => (S' n).indicator (D k n) w) =ᶠ[atTop] fun n => D k n w :=
      he.mono fun _ hn => indicator_of_mem hn _
    rw [indicator_of_mem hmem, liminf_congr hE]
    exact hkw
  · rw [indicator_of_notMem hmem]
    exact bot_le

end GrowthFragmentationMartingales.T68P
