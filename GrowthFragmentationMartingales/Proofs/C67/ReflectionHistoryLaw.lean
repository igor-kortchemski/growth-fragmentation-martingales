/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.ReflectionCutData

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
open BGW.Skorokhod BGW.Probability

namespace GrowthFragmentationMartingales.C67

open N5 N6 N13 N2Shift

/-- The measured cut history determines the conditional integral over
the centered tail of the marked root. -/
theorem lintegral_cutHistory_restart {r : ℝ} (hr : 0 < r) (M : ProbabilityMeasure ℝ)
    {Q : Measure ZeroDriver} {b : Characteristics}
    (hQ : IsDriver b (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    {F : ReflectionHistory × SpinePoint → ℝ≥0∞} (hF : Measurable F) :
    let P := Q.prod (markedSwitchLaw M)
    (∫⁻ p, F (cutHistory r p, spineTail r p) ∂P) =
      ∫⁻ p, ∫⁻ p', F (cutHistory r p, p') ∂P ∂P := by
  intro P
  let := hQ.isProbabilityMeasure
  let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Q.prod (markedSwitchLaw M)))
  let R (p : ℝ≥0 × DLoc × ℝ × SpinePoint) : ReflectionHistory := (p.1, p.2.1, p.2.2.1)
  have hR : Measurable R := measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)
  let A (p : ReflectionHistory) := ∫⁻ p', F (p, p') ∂P
  have hA : Measurable A := hF.lintegral_prod_right'
  have he := lintegral_spine_first_restart hr M hQ (hF.comp (hR.prodMk measurable_snd.snd.snd))
  have he' := lintegral_spine_first_restart hr M hQ (hA.comp hR)
  change (∫⁻ p, F (cutHistory r p, spineTail r p) ∂P) =
    ∫⁻ s, ∫⁻ f, ∫⁻ y, A (s, driverPrefix s f.1, y)
      ∂(M : Measure ℝ) ∂Q ∂switchTimeLaw (-r) at he
  change (∫⁻ p, A (cutHistory r p) ∂P) =
    ∫⁻ s, ∫⁻ f, ∫⁻ y, ∫⁻ _ : SpinePoint, A (s, driverPrefix s f.1, y) ∂P
      ∂(M : Measure ℝ) ∂Q ∂switchTimeLaw (-r) at he'
  simp only [lintegral_const, measure_univ, mul_one] at he'
  exact he.trans he'.symm

/-- The two mark laws differ by reflection of the history coordinate. -/
theorem lintegral_reflect_cutHistory {r : ℝ} (hr : 0 < r) (M : ProbabilityMeasure ℝ)
    {Q : Measure ZeroDriver} {b : Characteristics}
    (hQ : IsDriver b (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    {F : ReflectionHistory → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (cutHistory r p) ∂Q.prod (markedSwitchLaw (M.map jumpMap))) =
      ∫⁻ p, F (reflectHistory (cutHistory r p)) ∂Q.prod (markedSwitchLaw M) := by
  let := hQ.isProbabilityMeasure
  let R (p : ℝ≥0 × DLoc × ℝ × SpinePoint) : ReflectionHistory := (p.1, p.2.1, p.2.2.1)
  have hR : Measurable R := measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)
  have he := lintegral_spine_first_restart hr (M.map jumpMap) hQ (hF.comp hR)
  have he' := lintegral_spine_first_restart hr M hQ (hF.comp (measurable_reflectHistory.comp hR))
  change (∫⁻ p, F (cutHistory r p) ∂Q.prod (markedSwitchLaw (M.map jumpMap))) =
    ∫⁻ s, ∫⁻ f, ∫⁻ y, ∫⁻ _ : SpinePoint, F (s, driverPrefix s f.1, y)
      ∂Q.prod (markedSwitchLaw (M.map jumpMap)) ∂(M.map jumpMap : Measure ℝ) ∂Q
        ∂switchTimeLaw (-r) at he
  change (∫⁻ p, F (reflectHistory (cutHistory r p)) ∂Q.prod (markedSwitchLaw M)) =
    ∫⁻ s, ∫⁻ f, ∫⁻ y, ∫⁻ _ : SpinePoint, F (s, driverPrefix s f.1, jumpMap y)
      ∂Q.prod (markedSwitchLaw M) ∂(M : Measure ℝ) ∂Q ∂switchTimeLaw (-r) at he'
  simp only [lintegral_const, measure_univ, mul_one, ProbabilityMeasure.toMeasure_map] at he he'
  rw [he, he']
  apply lintegral_congr
  intro s
  apply lintegral_congr
  intro f
  exact lintegral_map (hF.comp (measurable_const.prodMk
    (measurable_const.prodMk measurable_id))) measurable_jumpMap

end GrowthFragmentationMartingales.C67
