/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C35.PerpetuityRenewal
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.N22

private noncomputable def smoothedTail (β : ℝ) (S : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-t) * ∫ x in Iic t, Real.exp ((β + 1) * x) * S x

private theorem smoothedTail_increment {β : ℝ} (hβ : 0 < β + 1)
    {S : ℝ → ℝ} (hS : Measurable S) (h0 : ∀ x, 0 ≤ S x) (h1 : ∀ x, S x ≤ 1)
    {s t : ℝ} (hst : s ≤ t) :
    Real.exp (t - s) * smoothedTail β S t - smoothedTail β S s =
      ∫ x in Ioc s t, Real.exp ((β + 1) * x - s) * S x := by
  let f x := Real.exp ((β + 1) * x) * S x
  have hf : IntegrableOn f (Iic t) := by
    refine (integrableOn_exp_mul_Iic hβ t).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (h0 x))]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (h1 x)
  have he : Iic s ∪ Ioc s t = Iic t := by
    ext x
    simp only [mem_union, mem_Iic, mem_Ioc]
    exact ⟨fun h => h.elim (fun h => h.trans hst) And.right,
      fun h => (le_or_gt x s).elim Or.inl (fun h' => Or.inr ⟨h', h⟩)⟩
  have hdis : Disjoint (Iic s) (Ioc s t) := by
    rw [Set.disjoint_left]
    exact fun _ h h' => (not_lt_of_ge h) h'.1
  have hsplit : (∫ x in Iic t, f x) = (∫ x in Iic s, f x) + ∫ x in Ioc s t, f x := by
    rw [← he, setIntegral_union hdis measurableSet_Ioc
      (hf.mono_set (Iic_subset_Iic.mpr hst)) (hf.mono_set Ioc_subset_Iic_self)]
  change Real.exp (t - s) * (Real.exp (-t) * ∫ x in Iic t, f x) -
    Real.exp (-s) * (∫ x in Iic s, f x) = _
  rw [← mul_assoc, ← Real.exp_add, show t - s + -t = -s by ring, hsplit, mul_add, add_sub_cancel_left]
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  dsimp only [f]
  rw [← mul_assoc, ← Real.exp_add, sub_eq_add_neg, add_comm ((β + 1) * x)]

private theorem smoothedTail_upper_lower {β : ℝ} (hβ : 0 < β + 1)
    {S : ℝ → ℝ} (hS : Antitone S) (h0 : ∀ x, 0 ≤ S x) (h1 : ∀ x, S x ≤ 1)
    (t : ℝ) {a : ℝ} (ha : 0 < a) :
    Real.exp a * smoothedTail β S (t + a) - smoothedTail β S t ≤
      (a * Real.exp ((β + 1) * a)) * (Real.exp (β * t) * S t) ∧
    a * Real.exp (-(β + 1) * a) * (Real.exp (β * t) * S t) ≤
      smoothedTail β S t - Real.exp (-a) * smoothedTail β S (t - a) := by
  have hSm := hS.measurable
  have hpoint {l u : ℝ} (c : ℝ) :
      IntegrableOn (fun x => Real.exp ((β + 1) * x - c) * S x) (Ioc l u) := by
    have hc : Continuous (fun x : ℝ => Real.exp ((β + 1) * x - c)) := by fun_prop
    have hm : Measurable (fun x => Real.exp ((β + 1) * x - c) * S x) := hc.measurable.mul hSm
    refine (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (h0 x))]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (h1 x)
  have hcalc {l u c : ℝ} (h : l ≤ u) :
      (∫ _ : ℝ in Ioc l u, c) = (u - l) * c := by
    rw [setIntegral_const, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr h), smul_eq_mul]
  have hincr := smoothedTail_increment hβ hS.measurable h0 h1
    (show t ≤ t + a by linarith)
  rw [add_sub_cancel_left] at hincr
  constructor
  · rw [hincr]
    calc
      _ ≤ ∫ _ : ℝ in Ioc t (t + a), Real.exp (β * t + (β + 1) * a) * S t := by
        apply setIntegral_mono_on (hpoint t) (integrableOn_const (by simp))
          measurableSet_Ioc
        intro x hx
        refine mul_le_mul ?_ (hS hx.1.le) (h0 x) (Real.exp_nonneg _)
        apply Real.exp_le_exp.mpr
        linarith [mul_le_mul_of_nonneg_left hx.2 hβ.le]
      _ = _ := by
        rw [hcalc (by linarith), add_sub_cancel_left, Real.exp_add]
        ring
  · have hback := smoothedTail_increment hβ hS.measurable h0 h1
      (show t - a ≤ t by linarith)
    rw [show t - (t - a) = a by ring] at hback
    have hh := congrArg (fun x => Real.exp (-a) * x) hback
    simp only [mul_sub, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hh
    rw [hh, ← integral_const_mul]
    calc
      _ = ∫ _ : ℝ in Ioc (t - a) t, Real.exp (β * t - (β + 1) * a) * S t := by
        rw [hcalc (by linarith), show t - (t - a) = a by ring, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, neg_mul]
        ring
      _ ≤ _ := by
        have hi := (hpoint (l := t - a) (u := t) (t - a)).const_mul (Real.exp (-a))
        apply setIntegral_mono_on (integrableOn_const (by simp)) hi measurableSet_Ioc
        intro x hx
        rw [← mul_assoc, ← Real.exp_add]
        refine mul_le_mul ?_ (hS hx.2) (h0 t) (Real.exp_nonneg _)
        apply Real.exp_le_exp.mpr
        linarith [mul_le_mul_of_nonneg_left hx.1.le hβ.le]

private theorem exp_diff_ratio_right :
    Tendsto (fun a : ℝ => (Real.exp a - 1) / a) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
  have hm : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono _ fun _ h => ne_of_gt h
  simpa [sub_zero, Real.exp_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using
    hd.tendsto_slope_zero.mono_left hm

private theorem one_sub_exp_neg_ratio_right :
    Tendsto (fun a : ℝ => (1 - Real.exp (-a)) / a) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun a : ℝ => 1 - Real.exp (-a)) 1 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1)
  have hm : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono _ fun _ h => ne_of_gt h
  simpa [sub_zero, Real.exp_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using
    hd.tendsto_slope_zero.mono_left hm

private theorem tendsto_weightedTail_of_smoothedTail {β C : ℝ} (hβ : 0 < β + 1)
    {S : ℝ → ℝ} (hS : Antitone S) (h0 : ∀ x, 0 ≤ S x) (h1 : ∀ x, S x ≤ 1)
    (ht : Tendsto (smoothedTail β S) atTop (𝓝 C)) :
    Tendsto (fun t => Real.exp (β * t) * S t) atTop (𝓝 C) := by
  let L a := C * ((Real.exp a - 1) / a) * Real.exp (-(β + 1) * a)
  let U a := C * ((1 - Real.exp (-a)) / a) * Real.exp ((β + 1) * a)
  have he (c : ℝ) : Tendsto (fun a : ℝ => Real.exp (c * a)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun a : ℝ => Real.exp (c * a)) := by fun_prop
    have h : ContinuousWithinAt (fun a : ℝ => Real.exp (c * a)) (Ioi 0) 0 :=
      hc.continuousAt.continuousWithinAt
    simpa [ContinuousWithinAt] using h
  have hL : Tendsto L (𝓝[>] 0) (𝓝 C) := by
    simpa only [L, mul_one] using (exp_diff_ratio_right.const_mul C).mul (he (-(β + 1)))
  have hU : Tendsto U (𝓝[>] 0) (𝓝 C) := by
    simpa only [U, mul_one] using (one_sub_exp_neg_ratio_right.const_mul C).mul (he (β + 1))
  have hAt a : Tendsto (fun t : ℝ => t + a) atTop atTop := by
    simpa only [id_eq] using tendsto_atTop_add_const_right atTop a tendsto_id
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · obtain ⟨a, ha, hal⟩ := (hpos.and (hL.eventually (Ioi_mem_nhds hl))).exists
    let d := a * Real.exp ((β + 1) * a)
    have hd : 0 < d := mul_pos ha (Real.exp_pos _)
    have hlim0 := ((ht.comp (hAt a)).const_mul (Real.exp a)).sub ht |>.div_const d
    have hlim : Tendsto (fun t => (Real.exp a * smoothedTail β S (t + a) -
        smoothedTail β S t) / d) atTop (𝓝 (L a)) := by
      convert hlim0 using 1
      congr 1
      dsimp [L, d]
      rw [show -(β + 1) * a = -((β + 1) * a) by ring, Real.exp_neg]
      field_simp [ha.ne', (Real.exp_pos _).ne']
    filter_upwards [hlim.eventually (Ioi_mem_nhds hal)] with t hlt
    exact hlt.trans_le ((div_le_iff₀ hd).mpr (by
      simpa only [d, mul_comm (a * Real.exp ((β + 1) * a))] using
        (smoothedTail_upper_lower hβ hS h0 h1 t ha).1))
  · obtain ⟨a, ha, hau⟩ := (hpos.and (hU.eventually (Iio_mem_nhds hu))).exists
    let d := a * Real.exp (-(β + 1) * a)
    have hd : 0 < d := mul_pos ha (Real.exp_pos _)
    have hlim0 := (ht.sub ((ht.comp (hAt (-a))).const_mul (Real.exp (-a)))).div_const d
    have hlim : Tendsto (fun t => (smoothedTail β S t -
        Real.exp (-a) * smoothedTail β S (t - a)) / d) atTop (𝓝 (U a)) := by
      have hc : (C - Real.exp (-a) * C) / d = U a := by
        change (C - Real.exp (-a) * C) / (a * Real.exp (-(β + 1) * a)) =
          C * ((1 - Real.exp (-a)) / a) * Real.exp ((β + 1) * a)
        rw [show -(β + 1) * a = -((β + 1) * a) by ring, Real.exp_neg (x := (β + 1) * a)]
        field_simp [ha.ne', (Real.exp_pos ((β + 1) * a)).ne']
      rw [← hc]
      simpa only [Function.comp_apply, ← sub_eq_add_neg] using hlim0
    filter_upwards [hlim.eventually (Iio_mem_nhds hau)] with t hlt
    exact ((le_div_iff₀ hd).mpr (by
      simpa only [d, mul_comm (a * Real.exp (-(β + 1) * a))] using
        (smoothedTail_upper_lower hβ hS h0 h1 t ha).2)).trans_lt hlt

/-- Recover the weighted survival tail from its exponential smoothing, using monotonicity
of the survival probability. -/
theorem tendsto_weightedLogTail_of_smoothed (D : Measure ℝ≥0∞) [IsProbabilityMeasure D]
    {β C : ℝ} (hβ : 0 < β)
    (hlim : Tendsto (fun t : ℝ =>
      (∫⁻ x, ENNReal.ofReal (smoothingKernel (t - x)) * weightedLogTail D β x).toReal)
      atTop (𝓝 C)) :
    Tendsto (fun t : ℝ => (weightedLogTail D β t).toReal) atTop (𝓝 C) := by
  let S (x : ℝ) := (D (Ioi (expWeight x))).toReal
  have hS : Antitone S := fun x y hxy =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono
      (Ioi_subset_Ioi (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hxy))))
  have h0 (x : ℝ) : 0 ≤ S x := ENNReal.toReal_nonneg
  have h1 (x : ℝ) : S x ≤ 1 := by
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one : D (Ioi (expWeight x)) ≤ 1))
  have hEq (t : ℝ) :
      (∫⁻ x, ENNReal.ofReal (smoothingKernel (t - x)) * weightedLogTail D β x).toReal =
        smoothedTail β S t := by
    let f (x : ℝ) := Real.exp ((β + 1) * x) * S x
    have hm : Measurable f :=
      ((measurable_id.const_mul (β + 1)).exp).mul hS.measurable
    have hf : IntegrableOn f (Iic t) := by
      refine (integrableOn_exp_mul_Iic (by linarith : 0 < β + 1) t).mono'
        hm.aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (h0 x))]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (h1 x)
    have hL : (∫⁻ x, ENNReal.ofReal (smoothingKernel (t - x)) * weightedLogTail D β x) =
        ENNReal.ofReal (Real.exp (-t)) * ∫⁻ x in Iic t, ENNReal.ofReal (f x) := by
      rw [← lintegral_indicator measurableSet_Iic, ← lintegral_const_mul _
        (hm.ennreal_ofReal.indicator measurableSet_Iic)]
      apply lintegral_congr
      intro x
      by_cases hx : x ≤ t
      · rw [indicator_of_mem (show x ∈ Iic t from hx)]
        rw [smoothingKernel, ite_eq_left (sub_nonneg.mpr hx)]
        dsimp only [weightedLogTail, f, S, expWeight]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_toReal (measure_ne_top D (Ioi _)),
          ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
          ← mul_assoc, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]
        rw [ENNReal.ofReal_toReal (measure_ne_top D (Ioi _))]
        congr 2
        ring_nf
      · rw [indicator_of_notMem (show x ∉ Iic t from hx), mul_zero, smoothingKernel,
          ite_eq_right (not_le.mpr (sub_neg.mpr (lt_of_not_ge hx))), ENNReal.ofReal_zero, zero_mul]
    rw [hL, ← ofReal_integral_eq_lintegral_ofReal hf
      (ae_of_all _ fun x => mul_nonneg (Real.exp_nonneg _) (h0 x)), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _)
        (integral_nonneg (fun x => mul_nonneg (Real.exp_nonneg _) (h0 x))))]
    rfl
  have ht := hlim.congr hEq
  have h := tendsto_weightedTail_of_smoothedTail (by linarith : 0 < β + 1) hS h0 h1 ht
  simpa only [weightedLogTail, expWeight, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    S] using h

/-- Express the recovered logarithmic tail limit as a power-law ratio in physical time. -/
theorem tendsto_survival_ratio_of_weightedLogTail (D : Measure ℝ≥0∞) {β C : ℝ}
    (h : Tendsto (fun t : ℝ => (weightedLogTail D β t).toReal) atTop (𝓝 C)) :
    Tendsto (fun t : ℝ≥0 => (D (Ioi (t : ℝ≥0∞))).toReal / (t : ℝ) ^ (-β)) atTop (𝓝 C) := by
  have ht : Tendsto (fun t : ℝ≥0 => Real.log (t : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  refine (h.comp ht).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht0
  have htr : (0 : ℝ) < t := by exact_mod_cast ht0
  change (weightedLogTail D β (Real.log (t : ℝ))).toReal = _
  rw [weightedLogTail, ENNReal.toReal_mul, expWeight, expWeight, Real.exp_log htr,
    ENNReal.ofReal_coe_nnreal, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    mul_comm β (Real.log (t : ℝ)), ← Real.rpow_def_of_pos htr, Real.rpow_neg htr.le,
    div_inv_eq_mul, mul_comm]


end GrowthFragmentationMartingales.N22
