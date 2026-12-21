/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L23.PowerDefect
public import GrowthFragmentationMartingales.Proofs.L23.TailEquation
public import GrowthFragmentationMartingales.Proofs.L23.PowerTailIntegral

public section

open MeasureTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.N19

open N22 (expWeight)

/-- Each integral of the log-tail excess over the largest contribution can be
evaluated by integrating powers over the original probability space. -/
theorem lintegral_logTail_defects_of_family {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {r : ℝ} (hr : 0 < r)
    {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ j, Measurable (X j))
    (hfin : ∀ᵐ w ∂μ, (∑' j, X j w) ≠ ⊤) :
    let T (w : Ω) := ∑' j, X j w
    let M (w : Ω) := ⨆ j, X j w
    let L (t : ℝ) := ∫⁻ w, logTailIndicator r t (M w) ∂μ
    ((∫⁻ t : ℝ, ((∫⁻ w, logTailIndicator r t (T w) ∂μ) - L t)) =
      ∫⁻ w, (T w ^ r / ENNReal.ofReal r - M w ^ r / ENNReal.ofReal r) ∂μ) ∧
    ((∫⁻ t : ℝ, ((∫⁻ w, ∑' j, logTailIndicator r t (X j w) ∂μ) - L t)) =
      ∫⁻ w, ((∑' j, X j w ^ r / ENNReal.ofReal r) - M w ^ r / ENNReal.ofReal r) ∂μ) := by
  dsimp only
  let T (w : Ω) := ∑' j, X j w
  let M (w : Ω) := ⨆ j, X j w
  have hMT (w : Ω) : M w ≤ T w := iSup_le fun j => ENNReal.le_tsum (f := fun i => X i w) j
  have hM : Measurable M := Measurable.iSup hX
  have hT : Measurable T := Measurable.tsum hX
  have hMfin : ∀ᵐ w ∂μ, M w ≠ ⊤ := hfin.mono (fun w hw => ne_top_of_le_ne_top hw (hMT w))
  have hg (V : Ω → ℝ≥0∞) (hV : Measurable V) :
      Measurable (fun x : ℝ × Ω => logTailIndicator r x.1 (V x.2)) :=
    (measurable_logTailIndicator r).comp (measurable_fst.prodMk (hV.comp measurable_snd))
  have hb (t : ℝ) : (∫⁻ w, logTailIndicator r t (M w) ∂μ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono (g := fun _ => expWeight (r * t)) fun w => ?_)
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)
    · unfold logTailIndicator
      split_ifs <;> simp
  constructor
  · have hh := lintegral_logTail_defect hr hM hMfin (hg T hT)
        (fun t w => logTailIndicator_mono r t (hMT w)) hb
    rw [hh]
    exact lintegral_congr_ae (hfin.mono fun w hw => by
      change (∫⁻ t : ℝ, logTailIndicator r t (T w)) - _ = _
      rw [lintegral_logTailIndicator hr (show T w ≠ ⊤ from hw)])
  · have hJ : Measurable (fun x : ℝ × Ω => ∑' j, logTailIndicator r x.1 (X j x.2)) :=
      Measurable.tsum fun j => hg (X j) (hX j)
    have hle (t : ℝ) (w : Ω) : logTailIndicator r t (M w) ≤ ∑' j, logTailIndicator r t (X j w) := by
      by_cases ht : expWeight t < M w
      · obtain ⟨j, hj⟩ := lt_iSup_iff.mp ht
        rw [logTailIndicator, ite_eq_left ht]
        exact (show expWeight (r * t) = logTailIndicator r t (X j w) by simp [logTailIndicator, hj]).le.trans
          (ENNReal.le_tsum (f := fun j => logTailIndicator r t (X j w)) j)
      · simp [logTailIndicator, ht]
    have hh := lintegral_logTail_defect hr hM hMfin hJ hle hb
    rw [hh]
    refine lintegral_congr_ae (hfin.mono fun w hw => ?_)
    change ((∫⁻ t : ℝ, ∑' j, logTailIndicator r t (X j w)) - _) = _
    have hj (j : ℕ) : Measurable (fun t => logTailIndicator r t (X j w)) :=
      (hg (X j) (hX j)).comp (measurable_id.prodMk measurable_const)
    rw [lintegral_tsum (fun j => (hj j).aemeasurable)]
    congr 1
    exact tsum_congr fun j => lintegral_logTailIndicator hr
      (ne_top_of_le_ne_top hw (ENNReal.le_tsum (f := fun i => X i w) j))

/-- The expected threshold indicator is the exponentially weighted tail measure. -/
theorem lintegral_logTailIndicator_eq_mul_measure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r t : ℝ} {Y : Ω → ℝ≥0∞} (hY : AEMeasurable Y μ) :
    (∫⁻ w, logTailIndicator r t (Y w) ∂μ) = expWeight (r * t) * μ {w | expWeight t < Y w} := by
  have hs : NullMeasurableSet {w | expWeight t < Y w} μ := hY.nullMeasurable measurableSet_Ioi
  calc
    _ = ∫⁻ w, {w | expWeight t < Y w}.indicator (fun _ => expWeight (r * t)) w ∂μ := by
      apply lintegral_congr
      intro w
      by_cases hw : expWeight t < Y w <;> simp [logTailIndicator, hw]
    _ = _ := by rw [lintegral_indicator₀ hs, lintegral_const, Measure.restrict_apply_univ, mul_comm]

open N22 (weightedLogTail)

/-- The plus and minus excess terms in the intrinsic martingale renewal equation
are differences of expected logarithmic threshold indicators. -/
theorem logTailIndicator_daughter_excesses {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {q p : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p)
    (α t : ℝ) :
    let r := p / q
    let X := daughterContribution ξ ζ α q
    let T (w : Ω) := ∑' j, X j w
    let M (w : Ω) := ⨆ j, X j w
    ((∫⁻ w, logTailIndicator r t (T w) ∂μ) = weightedLogTail (unitLimitLaw μ ξ ζ α q) r t) ∧
    ((∫⁻ w, logTailIndicator r t (M w) ∂μ) = largestContributionTail μ ξ ζ α q r t) ∧
    ((∫⁻ w, ∑' j, logTailIndicator r t (X j w) ∂μ) = sumContributionTails μ ξ ζ α q r t) := by
  dsimp only
  constructor
  · have he := ae_genLimit_eq_weighted_subtree_limits h hm had α
    have hc : (fun w => genLimit α 1 (ξ w) (ζ w) q) =ᵐ[μ]
        fun w => ∑' j, daughterContribution ξ ζ α q j w := he
    have H : (fun w => logTailIndicator (p / q) t (∑' j, daughterContribution ξ ζ α q j w)) =ᵐ[μ]
        fun w => logTailIndicator (p / q) t (genLimit α 1 (ξ w) (ζ w) q) :=
      hc.mono fun w hw => congrArg (logTailIndicator (p / q) t) hw.symm
    rw [lintegral_congr_ae H,
      lintegral_logTailIndicator_eq_mul_measure (aemeasurable_genLimit h α 1 q)]
    unfold weightedLogTail unitLimitLaw
    rw [Measure.map_apply_of_aemeasurable (aemeasurable_genLimit h α 1 q) measurableSet_Ioi]
    rfl
  · constructor
    · exact lintegral_logTailIndicator_eq_mul_measure
        (AEMeasurable.iSup fun j => aemeasurable_daughterContribution h α q j)
    · have hJ (j : ℕ) : AEMeasurable (fun w => logTailIndicator (p / q) t
          (daughterContribution ξ ζ α q j w)) μ :=
        (measurable_logTailIndicator (p / q)).comp_aemeasurable
          (aemeasurable_const.prodMk (aemeasurable_daughterContribution h α q j))
      rw [lintegral_tsum hJ]
      simp_rw [lintegral_logTailIndicator_eq_mul_measure (aemeasurable_daughterContribution h α q _)]
      rw [sumContributionTails, ENNReal.tsum_mul_left]

end GrowthFragmentationMartingales.N19
