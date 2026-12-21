/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.HeightClock
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PlanarMapsGrowthFragmentations.Paths.LawBorel

public section

open MeasureTheory Set Filter Topology PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68

open LampertiPath BGW.Probability.TimeChange K4InverseSampling

private theorem integral_substitution_right {A f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA : StrictMono A) (hAc : ContinuousOn A (Icc a b))
    (hAd : ∀ t ∈ Ioo a b, HasDerivWithinAt A (f t) (Ioi t) t)
    (hg : StronglyMeasurable g) (hgi : IntervalIntegrable g volume (A a) (A b))
    (hgr : ∀ r ∈ Ioo (A a) (A b), ContinuousWithinAt g (Ioi r) r)
    (hfg : IntervalIntegrable (fun t => f t * g (A t)) volume a b) :
    (∫ s in A a..A b, g s) = ∫ t in a..b, f t * g (A t) := by
  let G (s : ℝ) := ∫ u in A a..s, g u
  have hc : ContinuousOn G (Icc (A a) (A b)) := by
    simpa only [uIcc_of_le (hA.monotone hab)] using
      intervalIntegral.continuousOn_primitive_interval' hgi (left_mem_uIcc : A a ∈ uIcc (A a) (A b))
  have hm : MapsTo A (Icc a b) (Icc (A a) (A b)) := fun x hx =>
    ⟨hA.monotone hx.1, hA.monotone hx.2⟩
  have hd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivWithinAt (G ∘ A) (f t * g (A t)) (Ioi t) t := by
    have hgsub : IntervalIntegrable g volume (A a) (A t) :=
      hgi.mono_set <| by
        rw [uIcc_of_le (hA.monotone ht.1.le), uIcc_of_le (hA.monotone hab)]
        exact Icc_subset_Icc_right (hA.monotone ht.2.le)
    have hGd : HasDerivWithinAt G (g (A t)) (Ioi (A t)) (A t) :=
      (intervalIntegral.integral_hasDerivWithinAt_right (s := Ici (A t)) hgsub
        hg.stronglyMeasurableAtFilter (hgr _ ⟨hA ht.1, hA ht.2⟩)).mono Ioi_subset_Ici_self
    simpa only [mul_comm] using hGd.comp t (hAd t ht) (fun u hu => hA hu)
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (hc.comp hAc hm) hd hfg
  simpa [G, Function.comp_def] using he.symm


private theorem measurable_of_cadlag {y : ℝ≥0 → ℝ} (hy : IsCadlag y) : Measurable y := by
  let f : BGW.Skorokhod.DLoc := ⟨y, hy⟩
  exact BGW.Skorokhod.DLoc.measurable_eval₂.comp (measurable_const (a := f) |>.prodMk measurable_id)

private theorem exp_density_integrable {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (γ a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => Real.exp (γ * y s.toNNReal)) volume a b :=
  ((exponentialClockLocallyIntegrable_of_isCadlag hy).integrableOn_isCompact
    isCompact_uIcc).intervalIntegrable

private theorem toReal_clock_eq_integral {y : ℝ≥0 → ℝ} (hy : IsCadlag y)
    (γ : ℝ) (v : ℝ≥0) :
    (clock γ y v).toReal = ∫ s in (0 : ℝ)..(v : ℝ), Real.exp (γ * y s.toNNReal) := by
  rw [clock_eq_exponentialClock hy, ENNReal.toReal_ofReal (exponentialClock_nonneg _ _ _),
    exponentialClock]
  exact (intervalIntegral.integral_of_le (f := fun s => Real.exp (γ * y s.toNNReal)) v.2).symm

/-- The reciprocal perimeter integral changes the Lamperti exponent from
`θ` to `θ - 1` up to each live driving time. -/
theorem integral_inv_cellProcess_clock {y : Path} (hy : IsCadlag y)
    {θ : ℝ} {ζ : ℝ≥0∞} (hx : IsCadlag (cellProcess (-θ) 1 y ζ)) {v : ℝ≥0}
    (hv : (v : ℝ≥0∞) < ζ) :
    (∫ s in (0 : ℝ)..(clock θ y v).toReal, 1 / cellProcess (-θ) 1 y ζ s.toNNReal) =
      (clock (θ - 1) y v).toReal := by
  let f (s : ℝ) := Real.exp (θ * y s.toNNReal)
  let A (t : ℝ) := ∫ s in (0 : ℝ)..t, f s
  let g (s : ℝ) := 1 / cellProcess (-θ) 1 y ζ s.toNNReal
  let x (s : ℝ≥0) := cellProcess (-θ) 1 y ζ s
  have hAi : ∀ a b, IntervalIntegrable f volume a b := exp_density_integrable hy _
  have hAc : Continuous A := intervalIntegral.continuous_primitive hAi 0
  have hA0 : A 0 = 0 := intervalIntegral.integral_same
  have hAeq (u : ℝ≥0) : A u = (clock θ y u).toReal :=
    (toReal_clock_eq_integral hy _ u).symm
  have hAmono : StrictMono A := by
    intro a b hab
    apply sub_pos.mp
    dsimp only [A]
    rw [intervalIntegral.integral_interval_sub_left (hAi 0 b) (hAi 0 a)]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hAi _ _)
      (fun _ _ => Real.exp_pos _) hab
  have hyR : IsCadlag (fun t : ℝ => y t.toNNReal) :=
    isCadlag_comp_monotone hy continuous_real_toNNReal Real.toNNReal_monotone
  have hfR : IsCadlag f := hyR.continuous_comp (Real.continuous_exp.comp (continuous_const.mul
    continuous_id))
  have hAd (t : ℝ) : HasDerivWithinAt A (f t) (Ioi t) t := by
    have hm : StronglyMeasurable f :=
      (Real.measurable_exp.comp (measurable_const.mul
        ((measurable_of_cadlag hy).comp continuous_real_toNNReal.measurable))).stronglyMeasurable
    exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Ici t) (hAi 0 t)
      hm.stronglyMeasurableAtFilter (hfR.isRightContinuous t)).mono Ioi_subset_Ici_self
  have live_eq {t : ℝ≥0} (ht : (t : ℝ≥0∞) < lampertiTotal (-θ) y ζ) :
      x t = Real.exp (y (inverseClock θ y t)) := by
    have H := N5.cellProcess_eq_inverse (α := -θ) (x := 1) (ζ := ζ) hy zero_lt_one t
    have hscale : N5.clockScale (-θ) 1 = 1 := by simp [N5.clockScale]
    simpa [x, hscale, ht] using H
  have live_pos {t : ℝ≥0} (ht : (t : ℝ≥0∞) < lampertiTotal (-θ) y ζ) : 0 < x t := by
    rw [live_eq ht]
    exact Real.exp_pos _
  have hclockv : clock θ y v < lampertiTotal (-θ) y ζ := by
    simpa only [neg_neg] using (N5.clock_lt_lampertiTotal_iff (α := -θ) hy v).mpr hv
  have hgv (s : ℝ) (hs : s ∈ Icc 0 (A v)) :
      ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < lampertiTotal (-θ) y ζ := by
    have hc : s.toNNReal ≤ (clock θ y v).toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1, ENNReal.coe_toNNReal_eq_toReal, ← hAeq]
      exact hs.2
    exact (ENNReal.coe_le_coe.mpr hc).trans_lt
      (by rw [ENNReal.coe_toNNReal (clock_ne_top hy _)]; exact hclockv)
  have hgR (s : ℝ) (hs : s ∈ Ioo (A 0) (A v)) : ContinuousWithinAt g (Ioi s) s := by
    rw [hA0] at hs
    have hr := (isCadlag_comp_monotone hx continuous_real_toNNReal
      Real.toNNReal_monotone).isRightContinuous s
    exact continuousWithinAt_const.div hr
      (live_pos (hgv s ⟨hs.1.le, hs.2.le⟩)).ne'
  have hg : StronglyMeasurable g :=
    (measurable_const.div ((measurable_of_cadlag hx).comp
      continuous_real_toNNReal.measurable)).stronglyMeasurable
  have hgi : IntervalIntegrable g volume (A 0) (A v) := by
    rw [hA0]
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le (hA0 ▸ hAmono.monotone v.2)]
    obtain ⟨L, hL⟩ := (isBounded_iff_bddBelow_bddAbove.mp
      (isBounded_image_of_isCadlag_of_isCompact hy (isCompact_Icc (a := 0) (b := v)))).1
    apply IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      hg.aestronglyMeasurable (Real.exp (-L))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    let u := inverseClock θ y s.toNNReal
    have huv : u ≤ v := by
      apply (strictMono_clock (γ := θ) hy).le_iff_le.mp
      have hlt : (s.toNNReal : ℝ≥0∞) < lifetime θ y := by
        simpa only [neg_neg] using N5.inverseClock_lt_lifetime hy (hgv s hs)
      rw [show clock θ y u = s.toNNReal from clock_inverseClock hy hlt]
      rw [← ENNReal.coe_toNNReal (clock_ne_top hy v), ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
        Real.coe_toNNReal _ hs.1, ENNReal.coe_toNNReal_eq_toReal, ← hAeq]
      exact hs.2
    have hL' := hL (mem_image_of_mem y (show u ∈ Icc 0 v from ⟨zero_le, huv⟩))
    change ‖1 / x s.toNNReal‖ ≤ _
    rw [live_eq (hgv s hs), Real.norm_of_nonneg (by positivity),
      one_div, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg hL')
  have he (t : ℝ) (ht : t ∈ Icc 0 (v : ℝ)) :
      f t * g (A t) = Real.exp ((θ - 1) * y t.toNNReal) := by
    let u : ℝ≥0 := ⟨t, ht.1⟩
    have hu : (A t).toNNReal = (clock θ y u).toNNReal := by
      rw [← ENNReal.toNNReal_toReal_eq]
      exact congrArg Real.toNNReal (hAeq u)
    have hlt : (((A t).toNNReal : ℝ≥0) : ℝ≥0∞) < lampertiTotal (-θ) y ζ := by
      rw [hu, ENNReal.coe_toNNReal (clock_ne_top hy _)]
      exact ((strictMono_clock (γ := θ) hy).monotone (show u ≤ v from ht.2)).trans_lt hclockv
    have htu : t.toNNReal = u := Real.toNNReal_of_nonneg ht.1
    change Real.exp (_ * y t.toNNReal) * (1 / x (A t).toNNReal) = _
    rw [live_eq hlt, hu, inverseClock_clock hy, htu, one_div,
      ← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  have hfg : IntervalIntegrable (fun t => f t * g (A t)) volume 0 (v : ℝ) := by
    apply (exp_density_integrable hy (θ - 1) 0 v).congr
    intro t ht
    exact (he t (Ioc_subset_Icc_self (uIoc_of_le v.2 ▸ ht))).symm
  change (∫ s in (0 : ℝ)..(clock θ y v).toReal, g s) = _
  rw [← hAeq, toReal_clock_eq_integral hy (θ - 1)]
  have hsub := integral_substitution_right v.2 hAmono hAc.continuousOn
    (fun t _ => hAd t) hg hgi hgR hfg
  rw [hA0] at hsub
  refine hsub.trans ?_
  exact intervalIntegral.integral_congr fun t ht => he t (uIcc_of_le v.2 ▸ ht)


/-- Height clock in rescaled peeling time with the given two time multipliers. -/
@[expose] noncomputable def calibratedHeight (θ : ℝ) (y : Path)
    (qtime speed t : ℝ≥0) : ℝ≥0 :=
  N5.eventTime (1 - θ) 1 y (inverseClock θ y (qtime * t)) / speed

theorem before_div_iff {a : ℝ≥0∞} {q t : ℝ≥0} (hq : 0 < q) :
    t ∈ beforeAbsorption (a / q) ↔ ((q*t : ℝ≥0) : ℝ≥0∞) < a := by
  change (t : ℝ≥0∞) < a / q ↔ _
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by exact_mod_cast hq.ne'))
    (Or.inl ENNReal.coe_ne_top), mul_comm (↑t : ℝ≥0∞), ← ENNReal.coe_mul]

private theorem coe_eventTime_one {α : ℝ} {y : Path} (hy : IsCadlag y) (s : ℝ≥0) :
    (N5.eventTime α 1 y s : ℝ≥0∞) = clock (-α) y s := by
  have H := N5.clockScale_eventTime (α := α) hy zero_lt_one s
  simpa [N5.clockScale] using H

/-- At every live event, the calibrated height clock reads the corresponding
event of index `1 - θ`. -/
theorem calibratedHeight_at_event {θ : ℝ} {y : Path} (hy : IsCadlag y) {ζ : ℝ≥0∞}
    {qtime speed : ℝ≥0} (hq : 0 < qtime) (hspeed : 0 < speed) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < ζ) :
    let t := N5.eventTime (-θ) 1 y s / qtime
    t ∈ beforeAbsorption (lampertiTotal (-θ) y ζ / qtime) ∧
      speed * calibratedHeight θ y qtime speed t = N5.eventTime (1 - θ) 1 y s := by
  dsimp only
  have H : qtime * (N5.eventTime (-θ) 1 y s / qtime) = N5.eventTime (-θ) 1 y s :=
    mul_div_cancel₀ _ hq.ne'
  constructor
  · rw [before_div_iff hq, H, coe_eventTime_one hy]
    exact (N5.clock_lt_lampertiTotal_iff hy s).mpr hs
  · have H' : N5.eventTime (-θ) 1 y s = (clock θ y s).toNNReal := by
      simp [N5.eventTime, N5.clockScale]
    rw [calibratedHeight, H, H', inverseClock_clock hy, mul_div_cancel₀ _ hspeed.ne']

/-- The height reading is the reciprocal perimeter integral with coefficient
`qtime / speed`, which is `aq / 2` at the speeds of Theorem 6.8. -/
theorem calibratedHeight_eq_integral {θ : ℝ} {y : Path} (hy : IsCadlag y) {ζ : ℝ≥0∞}
    (hx : IsCadlag (cellProcess (-θ) 1 y ζ))
    {qtime speed t : ℝ≥0} (hq : 0 < qtime) (hspeed : 0 < speed)
    (ht : t ∈ beforeAbsorption (lampertiTotal (-θ) y ζ / qtime)) :
    (calibratedHeight θ y qtime speed t : ℝ) = (qtime : ℝ) / (speed : ℝ) *
      ∫ s in (0 : ℝ)..(t : ℝ), 1 / cellProcess (-θ) 1 y ζ (qtime * s.toNNReal) := by
  let v := inverseClock θ y (qtime*t)
  have ht' := (before_div_iff hq).mp ht
  have hv : clock θ y v = ((qtime*t : ℝ≥0) : ℝ≥0∞) := by
    apply clock_inverseClock hy
    simpa only [neg_neg] using N5.inverseClock_lt_lifetime hy ht'
  have hv' : (v : ℝ≥0∞) < ζ := by
    apply (N5.clock_lt_lampertiTotal_iff (α := -θ) hy v).mp
    rwa [neg_neg, hv]
  have hres (s : ℝ) : ((qtime : ℝ) * s).toNNReal = qtime * s.toNNReal := by
    simpa only [Real.toNNReal_coe] using (Real.toNNReal_mul (p := (qtime : ℝ)) (q := s) qtime.2)
  have hq' : (qtime : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have H := intervalIntegral.integral_comp_mul_left (a := 0) (b := (t : ℝ))
    (fun s => 1 / cellProcess (-θ) 1 y ζ s.toNNReal) hq'
  simp only [mul_zero, smul_eq_mul, hres, ← NNReal.coe_mul] at H
  have hInt := integral_inv_cellProcess_clock hy hx hv'
  rw [hv, ENNReal.coe_toReal] at hInt
  rw [H, hInt, calibratedHeight, NNReal.coe_div, N5.eventTime,
    show N5.clockScale (1 - θ) 1 = 1 by simp [N5.clockScale], div_one,
    ENNReal.coe_toNNReal_eq_toReal, show -(1 - θ) = θ - 1 by ring]
  field_simp [show (qtime : ℝ) ≠ 0 by exact_mod_cast hq.ne',
    show (speed : ℝ) ≠ 0 by exact_mod_cast hspeed.ne']
  rfl

end GrowthFragmentationMartingales.T68
