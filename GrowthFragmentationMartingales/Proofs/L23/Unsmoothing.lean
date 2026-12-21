/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L23.SignedDefect
public import GrowthFragmentationMartingales.Proofs.C35.PerpetuityRenewal
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Topology

namespace GrowthFragmentationMartingales.N19

open N22 (smoothingKernel expWeight)

private theorem smoothTail_eq_restrict (F : ℝ → ℝ≥0∞) (t : ℝ) :
    smoothTail F t = ∫⁻ x in Iic t, expWeight (x - t) * F x := by
  rw [← lintegral_indicator measurableSet_Iic]
  apply lintegral_congr
  intro x
  by_cases hx : x ≤ t
  · simp [smoothingKernel, sub_nonneg.mpr hx, expWeight, neg_sub, hx]
  · have hn := sub_neg.mpr (lt_of_not_ge hx)
    simp [smoothingKernel, not_le.mpr hn, hx]

private theorem smoothTail_add_interval (F : ℝ → ℝ≥0∞) {s t : ℝ} (hst : s ≤ t) :
    smoothTail F t = expWeight (s - t) * smoothTail F s +
      ∫⁻ x in Ioc s t, expWeight (x - t) * F x := by
  rw [smoothTail_eq_restrict, smoothTail_eq_restrict,
    ← Iic_union_Ioc_eq_Iic hst, Measure.restrict_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
    lintegral_add_measure]
  congr 1
  rw [← lintegral_const_mul' _ _ (show expWeight (s - t) ≠ ⊤ from ENNReal.ofReal_ne_top)]
  apply lintegral_congr
  intro x
  rw [← mul_assoc, expWeight, expWeight, expWeight,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact congrArg (fun u => ENNReal.ofReal (Real.exp u) * F x) (by ring)

private theorem lintegral_expWeight_interval {s t : ℝ} (hst : s ≤ t) :
    (∫⁻ x in Ioc s t, expWeight (x - t)) = ENNReal.ofReal (1 - Real.exp (s - t)) := by
  have hi : IntervalIntegrable (fun x => Real.exp (x - t)) volume s t :=
    (Real.continuous_exp.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  simp only [expWeight]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.1) (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ← intervalIntegral.integral_of_le hst]
  have hw (x : ℝ) : Real.exp (x - t) = Real.exp x * Real.exp (-t) := by
    rw [sub_eq_add_neg, Real.exp_add]
  simp_rw [hw]
  rw [intervalIntegral.integral_mul_const, integral_exp]
  congr 1
  rw [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ← Real.exp_add, sub_eq_add_neg]

private theorem smoothTail_toReal_add_interval {F : ℝ → ℝ≥0∞} {s t : ℝ} (hst : s ≤ t)
    (hs : smoothTail F s ≠ ⊤) (ht : smoothTail F t ≠ ⊤) :
    (smoothTail F t).toReal - Real.exp (s - t) * (smoothTail F s).toReal =
      (∫⁻ x in Ioc s t, expWeight (x - t) * F x).toReal := by
  have he := smoothTail_add_interval F hst
  have hi : (∫⁻ x in Ioc s t, expWeight (x - t) * F x) ≠ ⊤ :=
    ne_top_of_le_ne_top ht (he.symm ▸ le_add_self)
  have hprod : expWeight (s - t) * smoothTail F s ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs
  rw [he, ENNReal.toReal_add hprod hi, ENNReal.toReal_mul]
  simp [expWeight, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- Recover a weighted tail from its exponentially smoothed limit by comparing increments
over short logarithmic intervals. -/
theorem tendsto_weightedTail_of_smoothTail {P : ℝ → ℝ≥0∞} (hP : Antitone P)
    {r : ℝ} (hr : 0 ≤ r) {C : ℝ}
    (hfin : ∀ t, smoothTail (fun x => expWeight (r * x) * P x) t ≠ ⊤)
    (hPfin : ∀ t, P t ≠ ⊤)
    (hlim : Tendsto (fun t => (smoothTail (fun x => expWeight (r * x) * P x) t).toReal)
      atTop (𝓝 C)) :
    Tendsto (fun t => (expWeight (r * t) * P t).toReal) atTop (𝓝 C) := by
  let F (t : ℝ) := expWeight (r * t) * P t
  let S (t : ℝ) := (smoothTail F t).toReal
  have hF (t : ℝ) : F t ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hPfin t)
  have he (x t : ℝ) : expWeight (r * x) = expWeight (r * (x - t)) * expWeight (r * t) := by
    rw [expWeight, expWeight, expWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have hupper (t d : ℝ) (hd : 0 < d) :
      S (t + d) - Real.exp (-d) * S t ≤
        (F t).toReal * (Real.exp (r * d) * (1 - Real.exp (-d))) := by
    have hst : t ≤ t + d := le_add_of_nonneg_right hd.le
    have hI : (∫⁻ x in Ioc t (t + d), expWeight (x - (t + d)) * F x) ≤
        (expWeight (r * d) * F t) * ENNReal.ofReal (1 - Real.exp (-d)) := by
      have hk : Measurable (fun x => expWeight (x - (t + d))) := by unfold expWeight; fun_prop
      rw [← show (∫⁻ x in Ioc t (t + d), expWeight (x - (t + d))) =
          ENNReal.ofReal (1 - Real.exp (-d)) by
        rw [lintegral_expWeight_interval hst, sub_add_cancel_left]]
      rw [← lintegral_const_mul _ hk]
      apply setLIntegral_mono' measurableSet_Ioc
      intro x hx
      rw [mul_comm (expWeight (x - (t + d)))]
      apply mul_le_mul_left
      unfold F
      rw [he x t, mul_assoc]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hr))) (mul_le_mul_right (hP hx.1.le) _)
    have hL := smoothTail_toReal_add_interval hst (hfin t) (hfin (t + d))
    change S (t + d) - Real.exp (t - (t + d)) * S t = _ at hL
    rw [sub_add_cancel_left] at hL
    rw [hL]
    have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hF t))
      ENNReal.ofReal_ne_top) hI
    simp only [expWeight] at hR
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd.le)))] at hR
    change (∫⁻ x in Ioc t (t + d), ENNReal.ofReal (Real.exp (x - (t + d))) * F x).toReal ≤ _
    linarith only [hR, show Real.exp (r * d) * (F t).toReal * (1 - Real.exp (-d)) =
      (F t).toReal * (Real.exp (r * d) * (1 - Real.exp (-d))) by ring]
  have hlower (t d : ℝ) (hd : 0 < d) :
      (F t).toReal * (Real.exp (-r * d) * (1 - Real.exp (-d))) ≤
        S t - Real.exp (-d) * S (t - d) := by
    have hst : t - d ≤ t := sub_le_self _ hd.le
    have hI : (expWeight (-r * d) * F t) * ENNReal.ofReal (1 - Real.exp (-d)) ≤
        ∫⁻ x in Ioc (t - d) t, expWeight (x - t) * F x := by
      have hk : Measurable (fun x => expWeight (x - t)) := by unfold expWeight; fun_prop
      rw [← show (∫⁻ x in Ioc (t - d) t, expWeight (x - t)) =
          ENNReal.ofReal (1 - Real.exp (-d)) by
        rw [lintegral_expWeight_interval hst, sub_sub_cancel_left]]
      rw [← lintegral_const_mul _ hk]
      apply setLIntegral_mono' measurableSet_Ioc
      intro x hx
      rw [mul_comm (expWeight (x - t))]
      apply mul_le_mul_left
      unfold F
      rw [he x t, mul_assoc]
      have hxd : -d ≤ x - t := by linarith [show t - d < x from hx.1]
      have hrd : -r * d ≤ r * (x - t) := by
        rw [neg_mul, ← mul_neg]
        exact mul_le_mul_of_nonneg_left hxd hr
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hrd))
        (mul_le_mul_right (hP hx.2) _)
    have hL := smoothTail_toReal_add_interval hst (hfin (t - d)) (hfin t)
    change S t - Real.exp (t - d - t) * S (t - d) = _ at hL
    rw [sub_sub_cancel_left] at hL
    rw [hL]
    have hfin' : (∫⁻ x in Ioc (t - d) t, expWeight (x - t) * F x) ≠ ⊤ :=
      ne_top_of_le_ne_top (hfin t) ((smoothTail_add_interval F hst).symm ▸ le_add_self)
    have hR := ENNReal.toReal_mono hfin' hI
    simp only [expWeight] at hR
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd.le)))] at hR
    change _ ≤ (∫⁻ x in Ioc (t - d) t, ENNReal.ofReal (Real.exp (x - t)) * F x).toReal
    linarith only [hR, show Real.exp (-r * d) * (F t).toReal * (1 - Real.exp (-d)) =
      (F t).toReal * (Real.exp (-r * d) * (1 - Real.exp (-d))) by ring]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hnear (a : ℝ) : ∀ᶠ d : ℝ in 𝓝[>] 0, C - ε < C * Real.exp (a * d) ∧
      C * Real.exp (a * d) < C + ε := by
    have hc : Continuous (fun d : ℝ => C * Real.exp (a * d)) := by fun_prop
    have he : C * Real.exp (a * 0) ∈ Ioo (C - ε) (C + ε) := by simpa using And.intro (sub_lt_self C hε) (lt_add_of_pos_right C hε)
    exact nhdsWithin_le_nhds (hc.continuousAt.eventually (Ioo_mem_nhds he.1 he.2))
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d, hd, hlow, hhigh⟩ := (hpos.and ((hnear (-r)).and (hnear r))).exists
  have h1 : 0 < 1 - Real.exp (-d) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))
  have hplus : Tendsto (fun t => S (t + d)) atTop (𝓝 C) :=
    hlim.comp (tendsto_atTop_add_const_right atTop _ tendsto_id)
  have hminus : Tendsto (fun t => S (t - d)) atTop (𝓝 C) :=
    hlim.comp (by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-d) tendsto_id)
  let a := Real.exp (r * d) * (1 - Real.exp (-d))
  let b := Real.exp (-r * d) * (1 - Real.exp (-d))
  have ha : 0 < a := mul_pos (Real.exp_pos _) h1
  have hb : 0 < b := mul_pos (Real.exp_pos _) h1
  have hA : (C - Real.exp (-d) * C) / a = C * Real.exp (-r * d) := by
    dsimp [a]
    rw [show C - Real.exp (-d) * C = C * (1 - Real.exp (-d)) by ring,
      mul_div_mul_right _ _ h1.ne', div_eq_mul_inv, ← Real.exp_neg, neg_mul]
  have hB : (C - Real.exp (-d) * C) / b = C * Real.exp (r * d) := by
    dsimp [b]
    rw [show C - Real.exp (-d) * C = C * (1 - Real.exp (-d)) by ring,
      mul_div_mul_right _ _ h1.ne', div_eq_mul_inv, ← Real.exp_neg, neg_mul, neg_neg]
  have hLa := (hplus.sub (hlim.const_mul (Real.exp (-d)))).div_const a
  have hLb := (hlim.sub (hminus.const_mul (Real.exp (-d)))).div_const b
  rw [hA] at hLa
  rw [hB] at hLb
  filter_upwards [hLa.eventually (Ioi_mem_nhds hlow.1), hLb.eventually (Iio_mem_nhds hhigh.2)] with t ht ht'
  change dist (F t).toReal C < ε
  rw [Real.dist_eq, abs_lt]
  have h₁ := ht.trans_le ((div_le_iff₀ ha).mpr (hupper t d hd))
  have h₂ := ((le_div_iff₀ hb).mpr (hlower t d hd)).trans_lt ht'
  constructor <;> linarith

end GrowthFragmentationMartingales.N19
