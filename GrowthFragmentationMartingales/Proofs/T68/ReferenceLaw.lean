/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.Reference
public import GrowthFragmentationMartingales.Proofs.T68.WalkMoments

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68

/-- Centering and integrability transfer from the reference mass function to
any realization with the specified joint masses and fair orientations. -/
theorem reference_increment_moments {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℤ × Bool} (hZ : Measurable Z)
    (hLaw : ∀ k b, (μ.map Z).real {(k, b)} = stepLaw q γ k / 2) :
    Integrable (fun w => ((Z w).1 : ℝ)) μ ∧ ∫ w, ((Z w).1 : ℝ) ∂μ = 0 := by
  let η := μ.map Z
  let f : ℤ × Bool → ℝ := fun z => z.1
  let g : ℤ × Bool → ℝ := fun z => (stepLaw q γ z.1 / 2) * |(z.1 : ℝ)|
  have hη : IsProbabilityMeasure η := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  obtain ⟨hν, _, hc, hi⟩ := stepLaw_normalized_centered hq hθ
  have hg : Summable g := by
    refine (summable_prod_of_nonneg
      (fun z => mul_nonneg (div_nonneg (hν z.1) (by norm_num)) (abs_nonneg _))).mpr
      ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    have H (k : ℤ) : (∑' b : Bool, g (k, b)) = |(k : ℝ)| * stepLaw q γ k := by
      rw [tsum_fintype, Fintype.sum_bool]
      dsimp [g]
      ring
    exact hi.congr (fun k => (H k).symm)
  have hsum : Summable (fun z : ℤ × Bool => η.real {z} * ‖f z‖) := by
    convert hg using 1
    funext z
    obtain ⟨k, b⟩ := z
    rw [show η.real {(k, b)} = stepLaw q γ k / 2 from hLaw k b]
    change (stepLaw q γ k / 2) * ‖(k : ℝ)‖ = (stepLaw q γ k / 2) * |(k : ℝ)|
    rw [Real.norm_eq_abs]
  have hI : Integrable f η := by
    rw [← Measure.sum_smul_dirac η]
    exact integrable_sum_dirac (fun z => measure_ne_top η {z}) hsum
  refine ⟨hI.comp_measurable hZ, ?_⟩
  rw [← integral_map hZ.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    integral_countable hI]
  let g' : ℤ × Bool → ℝ := fun z => (stepLaw q γ z.1 / 2) * (z.1 : ℝ)
  have hg' : Summable g' := by
    apply hg.of_norm_bounded
    intro z
    have hp : 0 ≤ stepLaw q γ z.1 / 2 := div_nonneg (hν z.1) (by norm_num)
    simp only [g', g, norm_mul, Real.norm_of_nonneg hp, Real.norm_eq_abs, le_refl]
  have hval (z : ℤ × Bool) : η.real {z} • f z = g' z := by
    obtain ⟨k, b⟩ := z
    rw [show η.real {(k, b)} = stepLaw q γ k / 2 from hLaw k b]
    rfl
  simp_rw [hval]
  rw [hg'.tsum_prod]
  have H (k : ℤ) : (∑' b : Bool, g' (k, b)) = (k : ℝ) * stepLaw q γ k := by
    rw [tsum_fintype, Fintype.sum_bool]
    dsimp [g']
    ring
  simp_rw [H]
  exact hc.tsum_eq

/-- The fair-orientation clock estimate with the increment moments discharged
from the dilute weight class. -/
theorem tendstoInMeasure_referenceTurn_of_weightClass {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → ℤ × Bool) (hm : ∀ i, Measurable (Z i))
    (hind : Pairwise fun i j => IndepFun (Z i) (Z j) μ)
    (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (hLaw : ∀ k b, (μ.map (Z 0)).real {(k, b)} = stepLaw q γ k / 2) :
    TendstoInMeasure μ (fun p : ℕ => fun w =>
      (turnTime p (partialSum fun i => ((Z i w).1 : ℝ))
        (fun i => orientedConsumption (Z i w).1 (Z i w).2)
        (fun _i => one_le_orientedConsumption _ _) : ℝ) / p)
      atTop (fun _ => 2 / aq q γ) := by
  obtain ⟨hi, hm₀⟩ := reference_increment_moments hq hθ (hm 0) hLaw
  exact tendstoInMeasure_referenceTurn hq hθ Z hm hind hid hLaw hi hm₀

end GrowthFragmentationMartingales.T68
