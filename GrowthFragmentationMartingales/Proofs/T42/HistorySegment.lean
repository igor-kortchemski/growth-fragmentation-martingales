/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SwitchKernel
public import GrowthFragmentationMartingales.Proofs.T42.SegmentTransition

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N6

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

/-- Forgetting the post-jump mother value in the history transition gives the
same tagged segment kernel as the ranked daughter transition. -/
theorem lintegral_switchHistorySegment (hξ : IsDriver c ξ ζ μ)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    (α : ℝ) (x : PositiveMass) {q : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    {F : TagSegment → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ H, F (switchBirthSegment α x.2 H) ∂switchHistoryKernel hξ e α q x) =
      ∫⁻ s, F s ∂segmentTransition hξ α hq hneg x.1 := by
  let := hξ.isProbabilityMeasure
  let d (w : Ω) : KilledDriver := (N4.driverPath hξ w, ζ w)
  let H (n : ℕ) (w : Ω) := jumpCutHistory (e n) (d w).1
  let U (n : ℕ) := {w | firstLiveJump e n (d w)}
  let z := (ENNReal.ofReal (x.1 ^ q))⁻¹
  let W := switchBirthWeight α q x.2
  let T (H : SwitchHistory) := F (switchBirthSegment α x.2 H)
  let G (w : Ω) (j : ℕ) := F (birthSegment α x.1 (d w) j)
  have hd : Measurable d := (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
  have hT : Measurable T := hF.comp (measurable_switchBirthSegment α x.2)
  have hW : Measurable W := measurable_switchBirthWeight α q x.2
  let input (p : Ω × ℕ) := ((x.1, d p.1), p.2)
  have hi : Measurable input :=
    (measurable_const.prodMk (hd.comp measurable_fst)).prodMk measurable_snd
  let read (p : (ℝ × KilledDriver) × ℕ) := birthSegment α p.1.1 p.1.2 p.2
  have hr : Measurable read := measurable_birthSegment α
  have hG : Measurable (fun p : Ω × ℕ => G p.1 p.2) := by
    change Measurable (F ∘ read ∘ input)
    exact hF.comp (hr.comp hi)
  have hGj (j : ℕ) : Measurable (fun w => G w j) := by
    let toProd (w : Ω) : Ω × ℕ := (w, j)
    have hTo : Measurable toProd := measurable_id.prodMk measurable_const
    change Measurable ((fun p : Ω × ℕ => G p.1 p.2) ∘ toProd)
    exact hG.comp hTo
  have hdens := (N20.measurable_daughterSelectionDensity hξ α q).of_uncurry_left (x := x.1)
  have hpos : 0 < x.1 := x.2
  have hfin := ae_driver_motherJumpPowerSum_ne_top (α := α) hξ hpos hq hneg
  have hsum : (∫⁻ w, ∑' j, N20.daughterBirthWeight α q x.1 (d w) j * G w j ∂μ) =
      ∑' n, ∫⁻ w in U n, W (H n w) * T (H n w) ∂μ := by
    refine (lintegral_daughterBirthWeight_eq_switchCuts hpos hq.1 e he hd hfin
      hGj).trans ?_
    apply tsum_congr
    intro n
    apply lintegral_congr_ae
    have hU : MeasurableSet (U n) := hd (measurableSet_firstLiveJump e n)
    filter_upwards [ae_restrict_mem hU, ae_restrict_of_ae hfin (s := U n)] with w hw hf
    by_cases h : 0 < switchBirthSize α x.2 (H n w)
    · have ht := negJumpTime_switchOriginalRank hpos hq.1 (e n) (d w) hw.2 hf h
      have hh := switchBirthSegment_eq_birthSegment hpos (e n) (d w) hw.2 ht
      exact congrArg (fun s => W (H n w) * F s) hh.symm
    · have hzero : W (H n w) = 0 := by
        unfold W switchBirthWeight N20.birthWeight
        rw [ite_eq_right h]
      change W (H n w) * G w (switchOriginalRank α x.1 (e n) (d w)) = _
      rw [hzero, zero_mul, zero_mul]
  change (∫⁻ H, T H ∂switchHistoryKernel hξ e α q x) = _
  rw [lintegral_segmentTransition hξ α x.1 hq hneg hF, N20.daughterSelectionKernel_apply,
    lintegral_withDensity_eq_lintegral_mul _ hdens hG,
    lintegral_prod _ (hdens.mul hG).aemeasurable, switchHistoryKernel_apply]
  have hZW : Measurable (fun H => z * W H) := measurable_const.mul hW
  change (∫⁻ H, T H ∂(cutHistoryMeasure hξ e).withDensity (fun H => z * W H)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hZW hT]
  have hR : (∫⁻ w, ∫⁻ j, N20.daughterSelectionDensity hξ α q x.1 (w, j) * G w j
      ∂Measure.count ∂μ) =
      z * ∫⁻ w, ∑' j, N20.daughterBirthWeight α q x.1 (d w) j * G w j ∂μ := by
    simp_rw [lintegral_count, N20.daughterSelectionDensity, hpos, ite_true, mul_assoc,
      ENNReal.tsum_mul_left]
    have hm : Measurable (fun w => ∑' j, N20.daughterBirthWeight α q x.1 (d w) j * G w j) :=
      Measurable.tsum fun j =>
        ((N20.measurable_daughterBirthWeight α q).comp
          (measurable_const.prodMk (hd.prodMk measurable_const))).mul
          (hGj j)
    exact lintegral_const_mul z hm
  change (∫⁻ H, (z * W H) * T H ∂cutHistoryMeasure hξ e) =
    ∫⁻ w, ∫⁻ j, N20.daughterSelectionDensity hξ α q x.1 (w, j) * G w j ∂Measure.count ∂μ
  rw [hR, hsum]
  simp only [mul_assoc]
  have hm : Measurable (fun H => W H * T H) := hW.mul hT
  rw [lintegral_const_mul z hm, cutHistoryMeasure, lintegral_sum_measure]
  congr 1
  apply tsum_congr
  intro n
  exact lintegral_map (μ := μ.restrict (U n)) hm ((measurable_jumpCutHistory (e n)).comp hd.fst)

/-- The history transition projects to the established tagged-segment kernel. -/
theorem map_switchHistorySegment (hξ : IsDriver c ξ ζ μ)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    (α : ℝ) (x : PositiveMass) {q : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) :
    (switchHistoryKernel hξ e α q x).map (switchBirthSegment α x.2) =
      segmentTransition hξ α hq hneg x.1 := by
  ext A hA
  have hm := measurable_switchBirthSegment α x.2
  have hF : Measurable (A.indicator (1 : TagSegment → ℝ≥0∞)) :=
    measurable_const.indicator hA
  have h := lintegral_switchHistorySegment hξ e he α x hq hneg hF
  rw [← lintegral_map hF hm, lintegral_indicator_one hA, lintegral_indicator_one hA] at h
  exact h

end GrowthFragmentationMartingales.N21
