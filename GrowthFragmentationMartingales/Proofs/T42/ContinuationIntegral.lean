/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.TaggedDataLaw

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N6

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
variable {c : Characteristics} (hξ : IsDriver c ξ ζ μ) (α : ℝ)
variable {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)

local notation "M" => (Measure.infinitePi fun _ : Ulam => μ)
local notation "Y" => (fun (W : Ulam → E) u => ξ (W u))
local notation "L" => (fun (W : Ulam → E) u => ζ (W u))
local notation "T" => (tiltedTreeKernel hξ α hq hneg (Subtype.mk 1 one_pos))

/-- Integrate a test of the first segment and the future observations under
the tilted law starting at the selected daughter's mass. -/
@[expose] noncomputable def continuationIntegral
    (F : TagSegment × TaggedData → ℝ≥0∞) (s : TagSegment) : ℝ≥0∞ :=
  ∫⁻ p, F (s, taggedData α (continuationMass s).1 Y L p) ∂T

theorem continuationIntegral_aemeasurable (s : TagSegment)
    {F : TagSegment × TaggedData → ℝ≥0∞} (hF : Measurable F) :
    AEMeasurable (fun p => F (s, taggedData α (continuationMass s).1 Y L p)) T := by
  let h := isCellDriving_iidTree hξ
  obtain ⟨A, hA, hAe⟩ := exists_taggedSegmentSide_param h α
  have hp := isTiltedLaw_of_unit h (continuationMass s).2
    (isTiltedLaw_tiltedTreeKernel hξ α ⟨1, one_pos⟩ hq hneg)
  have he := ae_taggedData_eq h hp (A := A) hAe
  have hm : Measurable (fun p => F (s, A ((continuationMass s).1, p))) :=
    hF.comp (measurable_const.prodMk (hA.comp (measurable_const.prodMk measurable_id)))
  exact hm.aemeasurable.congr (he.mono fun _ hh => congrArg (fun a => F (s, a)) hh)

theorem measurable_continuationIntegral
    {F : TagSegment × TaggedData → ℝ≥0∞} (hF : Measurable F) :
    Measurable (continuationIntegral hξ α hq hneg F) := by
  let h := isCellDriving_iidTree hξ
  let := (isMarkovKernel_tiltedTreeKernel hξ α hq hneg).isProbabilityMeasure ⟨1, one_pos⟩
  obtain ⟨A, hA, hAe⟩ := exists_taggedSegmentSide_param h α
  let G (p : TagSegment × TaggedTree E) := F (p.1, A ((continuationMass p.1).1, p.2))
  have hm : Measurable G :=
    hF.comp (measurable_fst.prodMk (hA.comp
      ((measurable_subtype_coe.comp (measurable_continuationMass.comp measurable_fst)).prodMk
        measurable_snd)))
  have he (s : TagSegment) : continuationIntegral hξ α hq hneg F s = ∫⁻ p, G (s, p) ∂T := by
    have hp := isTiltedLaw_of_unit h (continuationMass s).2
      (isTiltedLaw_tiltedTreeKernel hξ α ⟨1, one_pos⟩ hq hneg)
    apply lintegral_congr_ae
    filter_upwards [ae_taggedData_eq h hp (A := A) hAe] with p hh
    exact congrArg (fun a => F (s, a)) hh.symm
  rw [funext he]
  exact hm.lintegral_prod_right'

end GrowthFragmentationMartingales.N21
