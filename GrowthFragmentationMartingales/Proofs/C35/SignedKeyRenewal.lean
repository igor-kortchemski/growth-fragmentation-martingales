/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C35.Renewal
public import GrowthFragmentationMartingales.Proofs.C35.LadderNonLattice
public import Mathlib.MeasureTheory.Group.IntegralConvolution

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

namespace GrowthFragmentationMartingales.N22

open BGW.Probability

private theorem measure_Ioi_pos_of_contraction (ν : ProbabilityMeasure ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hstep : (∫⁻ y, lowerTailWeight b y ∂(ν : Measure ℝ)) < 1) :
    0 < (ν : Measure ℝ) (Ioi 0) := by
  by_contra! h
  have ha : ∀ᵐ y ∂(ν : Measure ℝ), y ≤ 0 := by
    rw [ae_iff]
    simp only [not_le]
    change (ν : Measure ℝ) (Ioi 0) = 0
    exact nonpos_iff_eq_zero.mp h
  have he : (∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂(ν : Measure ℝ)) ≤
      ∫⁻ y, lowerTailWeight b y ∂(ν : Measure ℝ) :=
    lintegral_mono_ae (ha.mono fun _ hy => ENNReal.one_le_ofReal.mpr
      (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hb) hy)))
  exact (not_le_of_gt hstep) (by simpa using he)

private theorem tendsto_integral_translate_of_nonpos {D : Measure ℝ} [IsFiniteMeasure D]
    (hD : ∀ᵐ y ∂D, y ≤ 0) {G : ℝ → ℝ} (hG : Measurable G) {l : ℝ}
    (ht : Tendsto G atTop (𝓝 l)) :
    Tendsto (fun t => ∫ y, G (t - y) ∂D) atTop (𝓝 (D.real univ * l)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let m := D.real univ
  let δ := ε / (m + 1)
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hm1 : 0 < m + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hm1
  obtain ⟨T, hT⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht δ hδ)
  filter_upwards [eventually_ge_atTop T] with t htT
  have hb : ∀ᵐ y ∂D, ‖G (t - y) - l‖ ≤ δ :=
    hD.mono fun y hy => (by
      simpa only [Real.dist_eq, Real.norm_eq_abs] using (hT (t - y) (by linarith)).le)
  have hmeas : AEStronglyMeasurable (fun y => G (t - y) - l) D :=
    ((hG.comp (measurable_const.sub measurable_id)).sub_const l).aestronglyMeasurable
  have hInt : Integrable (fun y => G (t - y) - l) D :=
    (integrable_const δ).mono' hmeas hb
  have hsmall : δ * m < ε := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hm1]
    nlinarith
  have he := (norm_integral_le_of_norm_le_const hb).trans_lt hsmall
  have hi : Integrable (fun y => G (t - y)) D := by
    have heq : (fun y => G (t - y)) = (fun y => G (t - y) - l) + fun _ => l := by
      funext y
      change G (t - y) = (G (t - y) - l) + l
      rw [sub_add_cancel]
    rw [heq]
    exact hInt.add (integrable_const l)
  rw [integral_sub hi (integrable_const l), integral_const, smul_eq_mul] at he
  simpa only [Real.dist_eq, Real.norm_eq_abs] using he

/-- Apply the positive-step key renewal theorem to a signed walk via its strict
ascending ladder heights. The normalization is the pre-ascent occupation mass divided
by the mean ladder height. -/
theorem signedKeyRenewal_nonneg_support (ν : ProbabilityMeasure ℝ)
    {b : ℝ} (hb : 0 < b)
    (hstep : (∫⁻ y, lowerTailWeight b y ∂(ν : Measure ℝ)) < 1)
    (hmean : (∫⁻ y, ENNReal.ofReal y ∂(ν : Measure ℝ)) < ⊤)
    (hnon : ∀ a : ℝ, 0 < a → 0 < (ν : Measure ℝ) (range fun k : ℤ => (k : ℝ) * a)ᶜ)
    {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfneg : ∀ x < 0, f x = 0) (hfDRI : DirectlyRiemannIntegrable f)
    {M : ℝ} (hM : ∀ x, f x ≤ M) :
    Tendsto (fun t : ℝ => ∫ u, f (t - u) ∂renewalMeasure (ν : Measure ℝ)) atTop
      (𝓝 ((beforeAscentOccupation ν).real univ *
        ((∫ u, u ∂firstLadderLaw ν)⁻¹ * ∫ x in Ioi 0, f x))) := by
  let H := firstLadderLaw ν
  let D := beforeAscentOccupation ν
  let U := renewalMeasure (ν : Measure ℝ)
  let V := renewalMeasure H
  let G (t : ℝ) := ∫ u, f (t - u) ∂V
  let _ : IsProbabilityMeasure H :=
    isProbabilityMeasure_firstLadderLaw ν (ae_exists_firstAscent ν hb.le hstep)
  let _ : IsFiniteMeasure D := isFiniteMeasure_beforeAscentOccupation ν hb.le hstep
  have hH := firstLadderLaw_Ioi_compl ν
  have hh := integrable_firstLadderLaw ν hb.le hstep hmean
  have hae : ∀ᵐ y ∂H, 0 < y := ae_iff.mpr hH
  have hpos : 0 < ∫ y, y ∂H := by
    rw [integral_pos_iff_support_of_nonneg_ae (hae.mono fun _ hy => hy.le) hh]
    have he : Function.support (fun x : ℝ => x) =ᵐ[H] univ :=
      hae.mono fun y hy => by simp [Function.support, hy.ne']
    rw [measure_congr he, measure_univ]
    simp
  have hlaw : IsNonLattice H :=
    firstLadderLaw_nonLattice ν (measure_Ioi_pos_of_contraction ν hb.le hstep) hnon
  let _ : SFinite V := by
    unfold V renewalMeasure
    let _ (n : ℕ) : IsProbabilityMeasure (convPow H n) := by
      induction n with
      | zero => rw [convPow_zero]; infer_instance
      | succ n ih => rw [convPow_succ]; infer_instance
    infer_instance
  have hG : Measurable G :=
    (show Measurable (fun p : ℝ × ℝ => f (p.1 - p.2)) by fun_prop).stronglyMeasurable.integral_prod_right'.measurable
  have ht := keyRenewal H hH hlaw hh hpos f hf hf0 hfneg hfDRI
  have hD : ∀ᵐ y ∂D, y ≤ 0 := by
    rw [ae_iff]
    simp only [not_le]
    change D (Ioi 0) = 0
    exact beforeAscentOccupation_Ioi ν
  have ht' := tendsto_integral_translate_of_nonpos hD hG ht
  have hfact : U = D ∗ V := (signedRenewal_eq_ladder_convolution ν hb hstep).trans
    (Measure.conv_comm V D)
  refine ht'.congr fun t => ?_
  have hIt : Integrable (fun y => f (t - y)) U := by
    have Hm : Measurable (fun y => f (t - y)) := by fun_prop
    refine ⟨Hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun y =>
      hf0 (t - y)))).mpr ?_⟩
    let C := ENNReal.ofReal M * ENNReal.ofReal (Real.exp (b * t))
    have hbnd (y : ℝ) : ENNReal.ofReal (f (t - y)) ≤ C * lowerTailWeight b y := by
      by_cases hy : y ≤ t
      · have hw : 1 ≤ ENNReal.ofReal (Real.exp (b * t)) * lowerTailWeight b y := by
          rw [lowerTailWeight, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by
            linarith [mul_le_mul_of_nonneg_left hy hb.le]))
        exact (ENNReal.ofReal_mono (hM _)).trans (by rw [mul_assoc]; exact le_mul_of_one_le_right' hw)
      · rw [hfneg _ (sub_neg.mpr (lt_of_not_ge hy)), ENNReal.ofReal_zero]
        exact zero_le
    refine lt_of_le_of_lt (lintegral_mono hbnd) ?_
    rw [lintegral_const_mul _ (measurable_lowerTailWeight b)]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      (lintegral_lowerTailWeight_renewal_ne_top _ b hstep).lt_top
  rw [hfact] at hIt
  rw [← show (∫ y, f (t - y) ∂U) = _ from rfl, hfact, MeasureTheory.integral_conv hIt]
  apply integral_congr_ae
  filter_upwards with y
  dsimp only [G]
  congr 1
  funext z
  rw [sub_sub]

end GrowthFragmentationMartingales.N22
