/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.DaughterKernel
public import GrowthFragmentationMartingales.Proofs.Driver.Realization

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N20

local instance : MeasurableSpace Ulam := ⊤
local instance : MeasurableSingletonClass Ulam := ⟨fun _ => trivial⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

/-- The selected coordinate in an independent row of driving samples. -/
theorem measurable_row_eval : Measurable (fun p : Ulam × (Ulam → Ω) => p.2 p.1) :=
  measurable_from_prod_countable_right (fun u => measurable_pi_apply u)

/-- The density of a whole fresh row with a daughter selected from one specified parent. -/
noncomputable def rowSelectionDensity (hξ : IsDriver c ξ ζ μ) (α q : ℝ)
    (a : Ulam × ℝ) (p : (Ulam → Ω) × ℕ) : ℝ≥0∞ :=
  daughterSelectionDensity hξ α q a.2 (p.1 a.1, p.2)

theorem measurable_rowSelectionDensity (hξ : IsDriver c ξ ζ μ) (α q : ℝ) :
    Measurable (Function.uncurry (rowSelectionDensity hξ α q)) :=
  (measurable_daughterSelectionDensity hξ α q).comp <|
    measurable_fst.snd.prodMk
      ((measurable_row_eval.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)

/-- Reveal all drivers in the fresh row, with the driver at the tagged address and its daughter
index drawn jointly under the power bias. -/
noncomputable def rowSelectionKernel (hξ : IsDriver c ξ ζ μ) (α q : ℝ) :
    Kernel (Ulam × ℝ) ((Ulam → Ω) × ℕ) :=
  letI := hξ.isProbabilityMeasure
  (Kernel.const (Ulam × ℝ) ((Measure.infinitePi fun _ : Ulam => μ).prod Measure.count)).withDensity
    (rowSelectionDensity hξ α q)

theorem rowSelectionKernel_apply (hξ : IsDriver c ξ ζ μ) (α q : ℝ) (a : Ulam × ℝ) :
    let _ := hξ.isProbabilityMeasure
    rowSelectionKernel hξ α q a = ((Measure.infinitePi fun _ : Ulam => μ).prod Measure.count).withDensity
      (rowSelectionDensity hξ α q a) := by
  dsimp only
  let := hξ.isProbabilityMeasure
  rw [rowSelectionKernel, Kernel.withDensity_apply _ (measurable_rowSelectionDensity hξ α q)]
  rfl

/-- The other drivers in the row can be included without changing the normalization. -/
theorem isMarkovKernel_rowSelectionKernel (hξ : IsDriver c ξ ζ μ) (α : ℝ)
    {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) :
    IsMarkovKernel (rowSelectionKernel hξ α q) := by
  let := hξ.isProbabilityMeasure
  constructor
  intro a
  constructor
  rw [rowSelectionKernel_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  let π (p : (Ulam → Ω) × ℕ) := (p.1 a.1, p.2)
  have hπ : Measurable π := ((measurable_pi_apply a.1).comp measurable_fst).prodMk measurable_snd
  have hM : ((Measure.infinitePi fun _ : Ulam => μ).prod Measure.count).map π = μ.prod Measure.count := by
    change ((Measure.infinitePi fun _ : Ulam => μ).prod Measure.count).map
      (Prod.map (fun d => d a.1) id) = _
    rw [← Measure.map_prod_map _ _ (measurable_pi_apply a.1) measurable_id,
      (measurePreserving_eval_infinitePi (fun _ : Ulam => μ) a.1).map_eq, Measure.map_id]
  have hm := (measurable_daughterSelectionDensity hξ α q).of_uncurry_left (x := a.2)
  change (∫⁻ p, daughterSelectionDensity hξ α q a.2 (π p)
    ∂((Measure.infinitePi fun _ : Ulam => μ).prod Measure.count)) = 1
  rw [← lintegral_map hm hπ, hM, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← daughterSelectionKernel_apply]
  exact ((isMarkovKernel_daughterSelectionKernel hξ α hq hneg).isProbabilityMeasure a.2).measure_univ

/-- After specifying the selected daughter, the next driver row has its density relative to
ordinary independent drivers. -/
theorem lintegral_rowSelectionKernel_at_index (hξ : IsDriver c ξ ζ μ) (α q : ℝ)
    (a : Ulam × ℝ) (j : ℕ) {F : (Ulam → Ω) → ℝ≥0∞} (hF : Measurable F) :
    let _ := hξ.isProbabilityMeasure
    (∫⁻ p, (if p.2 = j then F p.1 else 0) ∂rowSelectionKernel hξ α q a) =
      ∫⁻ d, rowSelectionDensity hξ α q a (d, j) * F d ∂(Measure.infinitePi fun _ : Ulam => μ) := by
  let := hξ.isProbabilityMeasure
  have hm := (measurable_rowSelectionDensity hξ α q).of_uncurry_left (x := a)
  have hf : Measurable (fun p : (Ulam → Ω) × ℕ => if p.2 = j then F p.1 else 0) :=
    (hF.comp measurable_fst).ite (measurableSet_eq_fun measurable_snd measurable_const) measurable_const
  rw [rowSelectionKernel_apply, lintegral_withDensity_eq_lintegral_mul _ hm hf]
  rw [lintegral_prod _ (hm.mul hf).aemeasurable]
  apply lintegral_congr
  intro d
  rw [lintegral_count, tsum_eq_single j]
  · simp
  · intro j' hj'
    simp [hj']

end GrowthFragmentationMartingales.N20
