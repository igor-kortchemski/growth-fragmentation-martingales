/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Prod

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.N13

/-- If the coordinates under each section of a product are independent, and each
section probability depends only on the corresponding independent parameter,
the coordinates are independent under the product law. -/
theorem iIndepFun_of_conditional_sections {I A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : I → A → C} {Y : I → A × B → D}
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ) (hY : ∀ i, Measurable (Y i))
    (hYind : ∀ a, iIndepFun (fun i b => Y i (a, b)) ν)
    (hsection : ∀ (i : I) (S : Set D), MeasurableSet S →
      ∃ g : C → ℝ≥0∞, Measurable g ∧ ∀ a, ν ((fun b => Y i (a, b)) ⁻¹' S) = g (X i a)) :
    iIndepFun Y (μ.prod ν) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro J V hV
  let V' (i : I) := if i ∈ J then V i else univ
  have hV' (i : I) : MeasurableSet (V' i) := by
    by_cases hi : i ∈ J <;> simp [V', hi, hV]
  choose g hg he using fun i => hsection i (V' i) (hV' i)
  have he' (i : I) (hi : i ∈ J) (a : A) :
      ν ((fun b => Y i (a, b)) ⁻¹' V i) = g i (X i a) := by
    simpa [V', hi] using he i a
  have hmeas : MeasurableSet (⋂ i ∈ J, Y i ⁻¹' V i) :=
    MeasurableSet.biInter J.countable_toSet fun i hi => hY i (hV i hi)
  rw [Measure.prod_apply hmeas]
  have hproduct (a : A) :
      ν (Prod.mk a ⁻¹' (⋂ i ∈ J, Y i ⁻¹' V i)) = ∏ i ∈ J, g i (X i a) := by
    simp only [preimage_iInter, ← preimage_comp]
    change ν (⋂ i ∈ J, (fun b => Y i (a, b)) ⁻¹' V i) = _
    rw [(hYind a).measure_inter_preimage_eq_mul J hV]
    exact Finset.prod_congr rfl fun i hi => he' i hi a
  simp_rw [hproduct]
  have hm (i : I) : Measurable (fun a => g i (X i a)) := (hg i).comp (hXm i)
  have hi : iIndepFun (fun i a => g i (X i a)) μ := hX.comp g hg
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun J _ hi hm]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Measure.prod_apply (hY i (hV i hi))]
  exact lintegral_congr fun a => (he' i hi a).symm

end GrowthFragmentationMartingales.N13
