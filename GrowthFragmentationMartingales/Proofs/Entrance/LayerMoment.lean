/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.CycleLaw
public import GrowthFragmentationMartingales.Proofs.Entrance.PassageLayer
public import GrowthFragmentationMartingales.Proofs.Entrance.PassageMoments

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

/-- At a deterministic trigger level, the restarted càdlàg driver has the
same law as the initial càdlàg driver. -/
theorem map_fixedPassage_future {Ω : Type*} [MeasurableSpace Ω] {c : Characteristics}
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver c y ζ μ)
    (hdrift : ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Tendsto (y w) atTop atTop) (a : ℝ) :
    μ.map (fun w => DLoc.shift (upperPassage a (y w)).toNNReal (N4.driverPath hy w)) =
      μ.map (N4.driverPath hy) := by
  let _ := hy.isProbabilityMeasure
  let ν := Measure.dirac a
  let T (p : Ω × ℝ) := (upperPassage p.2 (y p.1)).toNNReal
  let H (p : Ω × ℝ) := y p.1 (T p)
  let F (p : Ω × ℝ) := DLoc.shift (T p) (N4.driverPath hy p.1)
  have hT : Measurable T := ENNReal.measurable_toNNReal.comp
    (measurable_upperPassage measurable_snd (fun t => (hy.measurable t).comp measurable_fst)
      fun p => hy.cadlag p.1)
  have hY : Measurable (fun p : Ω × ℝ => N4.driverPath hy p.1) :=
    (N4.measurable_driverPath hy).comp measurable_fst
  have hH : Measurable H := DLoc.measurable_eval₂.comp (hY.prodMk hT)
  have hF : Measurable F := DLoc.measurable_shift.comp (hT.prodMk hY)
  have h := map_cycleHeight_future hy hdrift (Measure.dirac a)
  change (μ.prod ν).map (fun p => (H p, F p)) = ((μ.prod ν).map H).prod
      (μ.map (N4.driverPath hy)) at h
  have he := congrArg (Measure.map (Prod.snd : ℝ × DLoc → DLoc)) h
  have hprob : IsProbabilityMeasure ((μ.prod ν).map H) :=
    (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).2 inferInstance
  rw [Measure.map_map measurable_snd (hH.prodMk hF), Measure.map_snd_prod, measure_univ,
    one_smul] at he
  change (μ.prod (Measure.dirac a)).map F = _ at he
  rwa [Measure.prod_dirac, Measure.map_map hF measurable_prodMk_right] at he

/-- The expected extra driver time through any layer of width at most one is
bounded uniformly by the mean first-passage time of level one. -/
theorem lintegral_passageLayer_duration_le {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (hdrift : ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Tendsto (y w) atTop atTop)
    {a b : ℝ} (hab : b - a ≤ 1) :
    (∫⁻ w, upperPassage b (y w) - upperPassage a (y w) ∂μ) ≤
      ∫⁻ w, upperPassage 1 (y w) ∂μ := by
  let T (w : Ω) := (upperPassage a (y w)).toNNReal
  let F (w : Ω) := DLoc.shift (T w) (N4.driverPath hy w)
  let G (f : DLoc) := upperPassage 1 f.1
  have hG : Measurable G :=
    measurable_upperPassage measurable_const DLoc.measurable_eval fun f => f.2
  have hF : Measurable F := DLoc.measurable_shift.comp
    ((ENNReal.measurable_toNNReal.comp
      (measurable_upperPassage measurable_const hy.measurable hy.cadlag)).prodMk
        (N4.measurable_driverPath hy))
  calc
    _ ≤ ∫⁻ w, G (F w) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hdrift] with w hw
      exact tsub_le_iff_left.mpr
        (upperPassage_layer_le (hy.cadlag w) hab (upperPassage_lt_top hw.2))
    _ = _ := by
      rw [← lintegral_map hG hF, map_fixedPassage_future hy hdrift a,
        lintegral_map hG (N4.measurable_driverPath hy)]
      rfl

end GrowthFragmentationMartingales.N17
