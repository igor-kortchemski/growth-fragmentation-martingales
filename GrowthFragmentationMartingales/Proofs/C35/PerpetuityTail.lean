/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C35.Defect
public import GrowthFragmentationMartingales.Proofs.C35.Unsmoothing

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N22

open BGW.Probability

/-- A lower power moment bounds the growth of the weighted log-tail. -/
theorem weightedLogTail_le_of_moment (D : Measure ℝ≥0∞) {β p : ℝ} (hp : 0 < p) (t : ℝ) :
    weightedLogTail D β t ≤ (∫⁻ y, y ^ p ∂D) * expWeight ((β - p) * t) := by
  let A := Ioi (expWeight t)
  have hc : expWeight (p * t) * D A ≤ ∫⁻ y, y ^ p ∂D := by
    calc
      _ = ∫⁻ y in A, expWeight (p * t) ∂D := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ y in A, y ^ p ∂D := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro y hy
        have he : expWeight (p * t) = expWeight t ^ p := by
          unfold expWeight
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hp.le,
            Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
        rw [he]
        exact ENNReal.rpow_le_rpow hy.le hp.le
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  calc
    weightedLogTail D β t =
        expWeight ((β - p) * t) * (expWeight (p * t) * D A) := by
      rw [weightedLogTail, ← mul_assoc]
      have he : (β - p) * t + p * t = β * t := by ring
      rw [← show expWeight ((β - p) * t + p * t) =
        expWeight ((β - p) * t) * expWeight (p * t) by
          unfold expWeight; rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)], he]
    _ ≤ _ := by rw [mul_comm (∫⁻ y, y ^ p ∂D)]; exact mul_le_mul_right hc _

private theorem perpDefect_ne_top (M : Measure (ℝ × ℝ≥0∞)) (D : Measure ℝ≥0∞)
    [IsProbabilityMeasure M] [IsProbabilityMeasure D] (β t : ℝ) :
    perpetuityDefect M D β t ≠ ⊤ := by
  have hp : perpetuityTail M D t ≤ 1 := by
    unfold perpetuityTail
    exact (lintegral_mono fun p => prob_le_one).trans_eq (by simp)
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (tsub_le_self.trans hp))

/-- The probability and moment estimates for the perpetuity imply a strictly positive
power-law tail constant. -/
theorem tendsto_perpetuity_tail (M : Measure (ℝ × ℝ≥0∞)) (D : Measure ℝ≥0∞)
    [IsProbabilityMeasure M] [IsProbabilityMeasure D] {β b : ℝ}
    (hβ : 0 < β) (hb : 0 < b) (hbβ : b < β)
    (hlaw : ∀ t, D (Ioi (expWeight t)) = perpetuityTail M D t)
    (hprob : IsProbabilityMeasure (tiltedLogMultiplier M β))
    (hstep : (∫⁻ y, lowerTailWeight b y ∂tiltedLogMultiplier M β) < 1)
    (hmean : (∫⁻ y, ENNReal.ofReal y ∂tiltedLogMultiplier M β) < ⊤)
    (hnon : ∀ a : ℝ, 0 < a → 0 < tiltedLogMultiplier M β (range fun k : ℤ => (k : ℝ) * a)ᶜ)
    (hsmall : (∫⁻ y, y ^ (β - b) ∂D) < ⊤)
    (hdefect : 0 < ∫⁻ t, perpetuityDefect M D β t)
    (hdefectFin : (∫⁻ t, perpetuityDefect M D β t) < ⊤) :
    ∃ C : ℝ, 0 < C ∧ Tendsto
      (fun t : ℝ≥0 => (D (Ioi (t : ℝ≥0∞))).toReal / (t : ℝ) ^ (-β)) atTop (𝓝 C) := by
  let ν : ProbabilityMeasure ℝ := ⟨tiltedLogMultiplier M β, hprob⟩
  let g (t : ℝ) := (perpetuityDefect M D β t).toReal
  have hgm : Measurable g := (measurable_perpetuityDefect M D β).ennreal_toReal
  have hg0 (t : ℝ) : 0 ≤ g t := ENNReal.toReal_nonneg
  have hgt (t : ℝ) : ENNReal.ofReal (g t) = perpetuityDefect M D β t :=
    ENNReal.ofReal_toReal (perpDefect_ne_top M D β t)
  have hg : Integrable g := by
    refine ⟨hgm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hg0)).mpr ?_⟩
    simp_rw [hgt]
    exact hdefectFin
  have hgpos : 0 < ∫ t, g t := by
    rw [show (∫ t, g t) = (∫⁻ t, perpetuityDefect M D β t).toReal from
      integral_toReal (measurable_perpetuityDefect M D β).aemeasurable
        (ae_of_all _ fun t => (perpDefect_ne_top M D β t).lt_top)]
    exact ENNReal.toReal_pos hdefect.ne' hdefectFin.ne
  have hbnd (t : ℝ) : weightedLogTail D β t ≤
      (∫⁻ y, y ^ (β - b) ∂D) * expWeight (b * t) := by
    simpa only [sub_sub_cancel] using
      weightedLogTail_le_of_moment D (β := β) (p := β - b) (sub_pos.mpr hbβ) t
  have heq (t : ℝ) : weightedLogTail D β t =
      ENNReal.ofReal (g t) + ∫⁻ y, weightedLogTail D β (t - y) ∂(ν : Measure ℝ) := by
    rw [hgt]
    exact weightedLogTail_renewal_equation M D β hlaw t
  have hlim := tendsto_smoothed_renewal_solution ν hb hstep hmean hnon
    (measurable_weightedLogTail D β) hgm hg hg0 hsmall.ne hbnd heq
  let H := firstLadderLaw ν
  let O := beforeAscentOccupation ν
  let _ : IsProbabilityMeasure H :=
    isProbabilityMeasure_firstLadderLaw ν (ae_exists_firstAscent ν hb.le hstep)
  let _ : IsFiniteMeasure O := isFiniteMeasure_beforeAscentOccupation ν hb.le hstep
  have hH : 0 < ∫ y, y ∂H := by
    have hae : ∀ᵐ y ∂H, 0 < y := ae_iff.mpr (firstLadderLaw_Ioi_compl ν)
    have hh := integrable_firstLadderLaw ν hb.le hstep hmean
    rw [integral_pos_iff_support_of_nonneg_ae (hae.mono fun _ hy => hy.le) hh]
    have he : Function.support (fun x : ℝ => x) =ᵐ[H] univ :=
      hae.mono fun y hy => by simp [Function.support, hy.ne']
    rw [measure_congr he, measure_univ]
    simp
  have hO : 0 < O.real univ := by
    have hmass : 1 ≤ O univ := by
      dsimp only [O]
      rw [beforeAscentOccupation, Measure.sum_apply _ MeasurableSet.univ]
      have hzero : (belowThrough 0 : Set (ℕ → ℝ)) = univ := by
        ext z
        simp [belowThrough, RealWalk.partialSum]
      refine le_trans ?_ (ENNReal.le_tsum (a := 0))
      simp [Measure.map_apply (RealWalk.measurable_partialSum 0) MeasurableSet.univ, hzero]
    exact ENNReal.toReal_pos (zero_lt_one.trans_le hmass).ne' (measure_ne_top O _)
  exact ⟨_, mul_pos (mul_pos hgpos hO) (inv_pos.mpr hH),
    tendsto_survival_ratio_of_weightedLogTail D (tendsto_weightedLogTail_of_smoothed D hβ hlim)⟩

end GrowthFragmentationMartingales.N22
