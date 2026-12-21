/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P22.KilledCompensation
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Probability BGW.Skorokhod
open PlanarMapsGrowthFragmentations.Xi (jumpTimes signedJump)

namespace GrowthFragmentationMartingales.N5

/-- Weight of a signed mark. Only strictly negative marks contribute, also at exponent zero. -/
noncomputable def negativeMarkPower (q z : ℝ) : ℝ≥0∞ :=
  if z < 0 then ENNReal.ofReal ((1 - Real.exp z) ^ q) else 0

theorem measurable_negativeMarkPower (q : ℝ) : Measurable (negativeMarkPower q) := by
  refine Measurable.ite measurableSet_Iio ?_ measurable_const
  fun_prop

theorem lintegral_negativeMarkPower (c : Characteristics) (q : ℝ) :
    (∫⁻ z, negativeMarkPower q z ∂c.levy) = N2Shift.negativeMoment c q := by
  change (∫⁻ z, (Iio (0 : ℝ)).indicator (fun z => ENNReal.ofReal ((1 - Real.exp z) ^ q)) z
    ∂c.levy) = _
  rw [lintegral_indicator measurableSet_Iio]
  rfl

/-- Accumulated negative jump powers of a unit cell, indexed by Lévy time. -/
noncomputable def driverJumpPowerSum (q : ℝ) (y : Path) (ζ u : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' s : jumpTimes y, if (s.1 : ℝ≥0∞) < ζ ∧ (s.1 : ℝ≥0∞) ≤ u then
    ENNReal.ofReal (Real.exp (q * Function.leftLim y s.1)) *
      negativeMarkPower q (signedJump y s.1) else 0

theorem measurable_driverJumpPowerSum (q : ℝ) (u : ℝ≥0∞) :
    Measurable (fun p : ℝ≥0∞ × DLoc => driverJumpPowerSum q p.2.1 p.1 u) := by
  let H (p : ℝ≥0 × ℝ × ℝ) := if (p.1 : ℝ≥0∞) ≤ u then
    ENNReal.ofReal (Real.exp (q * p.2.1)) * negativeMarkPower q p.2.2 else 0
  have hexp : Measurable (fun p : ℝ≥0 × ℝ × ℝ => ENNReal.ofReal (Real.exp (q * p.2.1))) := by
    fun_prop
  have hH : Measurable H := (hexp.mul ((measurable_negativeMarkPower q).comp measurable_snd.snd)).ite
    (measurableSet_le (measurable_coe_nnreal_ennreal.comp measurable_fst) measurable_const)
    measurable_const
  convert measurable_killed_jumpSum hH using 1
  funext p
  unfold driverJumpPowerSum
  apply tsum_congr
  intro s
  by_cases hs : (s.1 : ℝ≥0∞) < p.1 <;> simp [H, hs]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
  {c : Characteristics}

/-- The expectation of the accumulated jump powers is the integrated killed Laplace moment
times the Lévy measure's negative mark moment. -/
theorem lintegral_driverJumpPowerSum (hξ : IsDriver c ξ ζ μ) {q : ℝ} (hq : 0 ≤ q)
    (hψ : c.Psi q ≠ ⊤) (u : ℝ≥0∞) :
    (∫⁻ w, driverJumpPowerSum q (ξ w) (ζ w) u ∂μ) =
      (∫⁻ s in Ioi (0 : ℝ≥0), if (s : ℝ≥0∞) ≤ u then
        ENNReal.ofReal (Real.exp (s * (c.Psi q).toReal)) else 0 ∂lebNN) *
      N2Shift.negativeMoment c q := by
  let H (p : ℝ≥0 × ℝ × ℝ) := if (p.1 : ℝ≥0∞) ≤ u then
    ENNReal.ofReal (Real.exp (q * p.2.1)) * negativeMarkPower q p.2.2 else 0
  have hexp : Measurable (fun p : ℝ≥0 × ℝ × ℝ => ENNReal.ofReal (Real.exp (q * p.2.1))) := by
    fun_prop
  have hH : Measurable H := (hexp.mul ((measurable_negativeMarkPower q).comp measurable_snd.snd)).ite
    (measurableSet_le (measurable_coe_nnreal_ennreal.comp measurable_fst) measurable_const)
    measurable_const
  have hleft : (fun w => driverJumpPowerSum q (ξ w) (ζ w) u) = fun w =>
      ∑' s : jumpTimes (ξ w), if (s.1 : ℝ≥0∞) < ζ w then
        H (s.1, Function.leftLim (ξ w) s.1, signedJump (ξ w) s.1) else 0 := by
    funext w
    unfold driverJumpPowerSum
    apply tsum_congr
    intro s
    by_cases hs : (s.1 : ℝ≥0∞) < ζ w <;> simp [H, hs]
  have htime : Measurable (fun s : ℝ≥0 => if (s : ℝ≥0∞) ≤ u then
      ENNReal.ofReal (Real.exp (s * (c.Psi q).toReal)) else 0) := by
    refine Measurable.ite (measurableSet_le measurable_coe_nnreal_ennreal measurable_const)
      ?_ measurable_const
    fun_prop
  rw [hleft, compensation_killed hξ hH, ← lintegral_mul_const _ htime]
  apply lintegral_congr
  intro s
  by_cases hs : (s : ℝ≥0∞) ≤ u
  · have hme : Measurable (fun w => if (s : ℝ≥0∞) < ζ w then
        ENNReal.ofReal (Real.exp (q * ξ w s)) else 0) :=
      ((measurable_const.mul (hξ.measurable s)).exp.ennreal_ofReal).ite
        (measurableSet_lt measurable_const hξ.measurable_lifetime) measurable_const
    have hmark (w : Ω) : (∫⁻ z, (if (s : ℝ≥0∞) < ζ w then H (s, ξ w s, z) else 0) ∂c.levy) =
        (if (s : ℝ≥0∞) < ζ w then ENNReal.ofReal (Real.exp (q * ξ w s)) else 0) *
          N2Shift.negativeMoment c q := by
      by_cases hw : (s : ℝ≥0∞) < ζ w
      · simp only [hw, hs, H, ite_true]
        rw [lintegral_const_mul _ (measurable_negativeMarkPower q), lintegral_negativeMarkPower]
      · simp [hw]
    simp_rw [hmark]
    rw [lintegral_mul_const _ hme, lintegral_killed_exp hξ hq hψ, ite_eq_left hs]
  · simp [H, hs]

theorem lintegral_lebNN_exp {a : ℝ} (ha : a < 0) :
    (∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal (Real.exp (s * a)) ∂lebNN) =
      ENNReal.ofReal (-1 / a) := by
  rw [show (∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal (Real.exp (s * a)) ∂lebNN) =
      ∫⁻ s in ((↑) : ℝ≥0 → ℝ) '' Ioi (0 : ℝ≥0), ENNReal.ofReal (Real.exp (s * a)) from
    setLIntegral_subtype measurableSet_Ici (Ioi (0 : ℝ≥0))
      (fun s : ℝ => ENNReal.ofReal (Real.exp (s * a)))]
  have he : ((↑) : ℝ≥0 → ℝ) '' Ioi (0 : ℝ≥0) = Ioi (0 : ℝ) := by
    ext s
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact NNReal.coe_pos.mpr hr
    · intro hs
      exact ⟨⟨s, hs.le⟩, NNReal.coe_pos.mp hs, rfl⟩
  rw [he, ← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  · simp [mul_comm _ a, integral_exp_mul_Ioi ha, neg_div]
  · simpa only [IntegrableOn, mul_comm _ a] using integrableOn_exp_mul_Ioi ha 0

/-- The expected terminal jump sum in Lévy time equals one at any root of the cumulant. -/
theorem lintegral_driverJumpPowerSum_top (hξ : IsDriver c ξ ζ μ) {q : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Iio 0) ≠ 0) :
    (∫⁻ w, driverJumpPowerSum q (ξ w) (ζ w) ⊤ ∂μ) = 1 := by
  obtain ⟨hψ, hm, he⟩ := root_negativeMoment hq
  have hn := root_psi_toReal_neg hq hneg
  rw [lintegral_driverJumpPowerSum hξ hq.1 hψ]
  simp only [le_top, ite_true]
  have hnonneg : 0 ≤ (-1 : ℝ) / (c.Psi q).toReal := div_nonneg_of_nonpos (by norm_num) hn.le
  rw [lintegral_lebNN_exp hn, ← ENNReal.ofReal_toReal hm, ← ENNReal.ofReal_mul hnonneg]
  have hdiv : (-1 : ℝ) / (c.Psi q).toReal * (-(c.Psi q).toReal) = 1 := by
    field_simp [hn.ne]
  -- Cancel the nonzero exponent against the negative mark moment.
  rw [show (N2Shift.negativeMoment c q).toReal = -(c.Psi q).toReal by linarith [he],
    hdiv, ENNReal.ofReal_one]

private theorem lintegral_jumpRate_Ioc {a : ℝ} (ha : a ≤ 0) (r : ℝ≥0) :
    (∫⁻ s in Ioi (0 : ℝ≥0), if (s : ℝ≥0∞) ≤ (r : ℝ≥0∞) then
      ENNReal.ofReal (Real.exp (s * a)) else 0 ∂lebNN) * ENNReal.ofReal (-a) =
      ENNReal.ofReal (1 - Real.exp (r * a)) := by
  let f (s : ℝ) := -a * Real.exp (s * a)
  have hf (s : ℝ) : 0 ≤ f s := mul_nonneg (neg_nonneg.mpr ha) (Real.exp_pos _).le
  have hc : Continuous f := by fun_prop
  have htime : Measurable (fun s : ℝ≥0 => ENNReal.ofReal (Real.exp (s * a))) := by fun_prop
  have hrestrict :
      (∫⁻ s in Ioi (0 : ℝ≥0), if (s : ℝ≥0∞) ≤ (r : ℝ≥0∞) then
        ENNReal.ofReal (Real.exp (s * a)) else 0 ∂lebNN) =
      ∫⁻ s in Ioc (0 : ℝ≥0) r, ENNReal.ofReal (Real.exp (s * a)) ∂lebNN := by
    simp only [ENNReal.coe_le_coe]
    change (∫⁻ s in Ioi (0 : ℝ≥0), (Iic r).indicator
      (fun s : ℝ≥0 => ENNReal.ofReal (Real.exp (s * a))) s ∂lebNN) = _
    rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, Ioi_inter_Iic]
  rw [hrestrict, ← lintegral_mul_const _ htime]
  simp_rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (Real.exp _) (-a)]
  have he : ((↑) : ℝ≥0 → ℝ) '' Ioc (0 : ℝ≥0) r = Ioc 0 (r : ℝ) := by
    ext s
    constructor
    · rintro ⟨t, ⟨ht0, htr⟩, rfl⟩
      exact ⟨NNReal.coe_pos.mpr ht0, NNReal.coe_le_coe.mpr htr⟩
    · rintro ⟨hs, hsr⟩
      exact ⟨⟨s, hs.le⟩, ⟨NNReal.coe_pos.mp hs, NNReal.coe_le_coe.mp hsr⟩, rfl⟩
  have hr : (0 : ℝ) ≤ r := r.2
  have hi : IntervalIntegrable f volume 0 (r : ℝ) := hc.intervalIntegrable _ _
  have hderiv (s : ℝ) : HasDerivAt (fun z : ℝ => -Real.exp (z * a)) (f s) s := by
    have hd := (((hasDerivAt_id s).mul_const a).exp.neg)
    change HasDerivAt (fun z : ℝ => -Real.exp (z * a)) (-(Real.exp (s * a) * (1 * a))) s at hd
    simpa [f, mul_comm] using hd
  change (∫⁻ s in Ioc (0 : ℝ≥0) r, ENNReal.ofReal (f s) ∂lebNN) = _
  rw [show (∫⁻ s in Ioc (0 : ℝ≥0) r, ENNReal.ofReal (f s) ∂lebNN) =
      ∫⁻ s in ((↑) : ℝ≥0 → ℝ) '' Ioc (0 : ℝ≥0) r, ENNReal.ofReal (f s) from
    setLIntegral_subtype measurableSet_Ici (Ioc (0 : ℝ≥0) r)
      (fun s : ℝ => ENNReal.ofReal (f s))]
  rw [he, ← ofReal_integral_eq_lintegral_ofReal hi.1 (ae_of_all _ hf),
    ← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s) hi]
  simp [sub_eq_add_neg, add_comm]

/-- At deterministic Lévy time, the expected live mass plus accumulated jump powers is one. -/
theorem lintegral_driver_mass_add_jumps (hξ : IsDriver c ξ ζ μ) {q : ℝ} (hq : c.IsRoot q)
    (r : ℝ≥0) :
    (∫⁻ w, (if (r : ℝ≥0∞) < ζ w then ENNReal.ofReal (Real.exp (q * ξ w r)) else 0) +
      driverJumpPowerSum q (ξ w) (ζ w) r ∂μ) = 1 := by
  obtain ⟨hψ, hm, he⟩ := root_negativeMoment hq
  have hn : (c.Psi q).toReal ≤ 0 := by rw [he]; exact neg_nonpos.mpr ENNReal.toReal_nonneg
  have hme : Measurable (fun w => if (r : ℝ≥0∞) < ζ w then
      ENNReal.ofReal (Real.exp (q * ξ w r)) else 0) :=
    ((measurable_const.mul (hξ.measurable r)).exp.ennreal_ofReal).ite
      (measurableSet_lt measurable_const hξ.measurable_lifetime) measurable_const
  rw [lintegral_add_left hme, lintegral_killed_exp hξ hq.1 hψ,
    lintegral_driverJumpPowerSum hξ hq.1 hψ]
  have hrate : N2Shift.negativeMoment c q = ENNReal.ofReal (-(c.Psi q).toReal) := by
    rw [he, neg_neg, ENNReal.ofReal_toReal hm]
  rw [hrate, lintegral_jumpRate_Ioc hn r]
  let e := Real.exp ((r : ℝ) * (c.Psi q).toReal)
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos r.2 hn)
  change ENNReal.ofReal e + ENNReal.ofReal (1 - e) = 1
  rw [← ENNReal.ofReal_add he0 (sub_nonneg.mpr he1)]
  simp

end GrowthFragmentationMartingales.N5
