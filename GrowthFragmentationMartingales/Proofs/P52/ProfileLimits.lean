/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.HyperBeta

@[expose] public section

open MeasureTheory Set Filter Topology

namespace GrowthFragmentationMartingales.P52

/-- The Beta kernel obtained by integrating the negative-side convolution in ratio coordinates.
Increasing the first and third parameters together gives the kernels in its derivatives. -/
noncomputable def betaProfile (a b d x : ℝ) : ℝ :=
  ∫ u in Ioo (0 : ℝ) 1, u ^ (a - 1) * (1 - u) ^ (b - 1) * (1 - x * u) ^ (-d)

/-- Local continuity of the Beta profile at the left endpoint. -/
theorem tendsto_betaProfile_zero {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) :
    Tendsto (betaProfile a b d) (𝓝[>] 0)
      (𝓝 (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))) := by
  rw [← KappaTheta.integral_beta_rpow ha hb]
  unfold betaProfile
  apply tendsto_integral_filter_of_dominated_convergence
    (fun u => (1 / 2 : ℝ) ^ (-d) * (u ^ (a - 1) * (1 - u) ^ (b - 1)))
  · exact Eventually.of_forall fun x => (by fun_prop :
      Measurable (fun u : ℝ => u ^ (a - 1) * (1 - u) ^ (b - 1) * (1 - x * u) ^ (-d))).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
    have hu₀ : 0 ≤ u ^ (a - 1) * (1 - u) ^ (b - 1) :=
      mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
    have hxu : (1 / 2 : ℝ) ≤ 1 - x * u := by linarith [mul_le_of_le_one_right hx.1.le hu.2.le, hx.2]
    rw [Real.norm_of_nonneg (mul_nonneg hu₀ (Real.rpow_nonneg (by linarith) _)), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hxu (neg_nonpos.mpr hd)) hu₀
  · exact (integrableOn_beta_rpow ha hb).const_mul _
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u _
    have hc : ContinuousAt (fun x : ℝ => 1 - x * u) 0 := by fun_prop
    have hp : ContinuousAt (fun x : ℝ => (1 - x * u) ^ (-d)) 0 :=
      (Real.continuousAt_rpow_const (1 - (0 : ℝ) * u) (-d) (Or.inl (by simp))).comp
        (f := fun x : ℝ => 1 - x * u) hc
    have hc' : ContinuousAt (fun _ : ℝ => u ^ (a - 1) * (1 - u) ^ (b - 1)) 0 := continuousAt_const
    have ht := (hc'.mul hp).tendsto
    have ht' := ht.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    change Tendsto (fun n => u ^ (a - 1) * (1 - u) ^ (b - 1) * (1 - n * u) ^ (-d)) _
      (𝓝 (u ^ (a - 1) * (1 - u) ^ (b - 1) * (1 - (0 : ℝ) * u) ^ (-d))) at ht'
    simpa only [zero_mul, sub_zero, Real.one_rpow, mul_one] using ht'

/-- The Beta profile has an ordinary finite limit at one when the combined
power of 1-u stays integrable. The argument is written as 1-x with x decreasing to zero. -/
theorem tendsto_betaProfile_one {a b d : ℝ} (ha : 0 < a) (hb : d < b) (hd : 0 ≤ d) :
    Tendsto (fun x => betaProfile a b d (1 - x)) (𝓝[>] 0)
      (𝓝 (Real.Gamma a * Real.Gamma (b - d) / Real.Gamma (a + (b - d)))) := by
  rw [← KappaTheta.integral_beta_rpow ha (sub_pos.mpr hb)]
  unfold betaProfile
  apply tendsto_integral_filter_of_dominated_convergence
    (fun u => u ^ (a - 1) * (1 - u) ^ (b - d - 1))
  · exact Eventually.of_forall fun x => (by fun_prop :
      Measurable (fun u : ℝ =>
        u ^ (a - 1) * (1 - u) ^ (b - 1) * (1 - (1 - x) * u) ^ (-d))).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
    have hu₀ : 0 ≤ u ^ (a - 1) * (1 - u) ^ (b - 1) :=
      mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
    have hxu : 1 - u ≤ 1 - (1 - x) * u := by linarith [mul_nonneg hx.1.le hu.1.le]
    rw [Real.norm_of_nonneg (mul_nonneg hu₀ (Real.rpow_nonneg (by linarith [hu.2]) _)),
      show b - d - 1 = (b - 1) + -d by ring, Real.rpow_add (sub_pos.mpr hu.2), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hu.2) hxu (neg_nonpos.mpr hd)) hu₀
  · exact integrableOn_beta_rpow ha (sub_pos.mpr hb)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
    let A := u ^ (a - 1) * (1 - u) ^ (b - 1)
    have hc : ContinuousAt (fun x : ℝ => 1 - (1 - x) * u) 0 := by fun_prop
    have hp : ContinuousAt (fun x : ℝ => (1 - (1 - x) * u) ^ (-d)) 0 :=
      (Real.continuousAt_rpow_const (1 - (1 - (0 : ℝ)) * u) (-d)
        (Or.inl (by simpa only [sub_zero, one_mul] using (sub_pos.mpr hu.2).ne'))).comp (f := fun x : ℝ => 1 - (1 - x) * u) hc
    have hc' : ContinuousAt (fun _ : ℝ => A) 0 := continuousAt_const
    have ht := (hc'.mul hp).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    change Tendsto (fun n => A * (1 - (1 - n) * u) ^ (-d)) _
      (𝓝 (A * (1 - (1 - (0 : ℝ)) * u) ^ (-d))) at ht
    simpa only [A, sub_zero, one_mul, mul_assoc, ← Real.rpow_add (sub_pos.mpr hu.2),
      show b - 1 + -d = b - d - 1 by ring] using ht

/-- The subleading terms at the singular endpoint vanish after multiplication
by an extra positive power. -/
theorem tendsto_scaled_betaProfile_one_zero {a b d m r : ℝ} (ha : 0 < a) (hb : d - m < b)
    (hm : 0 ≤ m) (hmd : m ≤ d) (hmr : m < r) :
    Tendsto (fun x => x ^ r * betaProfile a b d (1 - x)) (𝓝[>] 0) (𝓝 0) := by
  have hgoal : Tendsto (fun x => ∫ u in Ioo (0 : ℝ) 1,
      x ^ r * (u ^ (a - 1) * (1 - u) ^ (b - 1) * (1 - (1 - x) * u) ^ (-d)))
      (𝓝[>] 0) (𝓝 (∫ _ in Ioo (0 : ℝ) 1, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun u => u ^ (a - 1) * (1 - u) ^ (b - (d - m) - 1))
    · exact Eventually.of_forall fun x => (by fun_prop :
        Measurable (fun u : ℝ => x ^ r *
          (u ^ (a - 1) * (1 - u) ^ (b - 1) * (1 - (1 - x) * u) ^ (-d)))).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
      let z := 1 - (1 - x) * u
      have hz : x ≤ z := by dsimp [z]; nlinarith [mul_nonneg (sub_nonneg.mpr hx.2.le) (sub_nonneg.mpr hu.2.le)]
      have hz' : 1 - u ≤ z := by dsimp [z]; nlinarith [mul_nonneg hx.1.le hu.1.le]
      have hz₀ : 0 < z := hx.1.trans_le hz
      have hA : 0 ≤ u ^ (a - 1) * (1 - u) ^ (b - 1) :=
        mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
      change ‖x ^ r * (u ^ (a - 1) * (1 - u) ^ (b - 1) * z ^ (-d))‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _)
        (mul_nonneg hA (Real.rpow_nonneg hz₀.le _))),
        show b - (d - m) - 1 = (b - 1) + (m - d) by ring,
        Real.rpow_add (sub_pos.mpr hu.2), ← mul_assoc]
      calc
        _ = (u ^ (a - 1) * (1 - u) ^ (b - 1)) * (x ^ r * z ^ (-d)) := by ring
        _ ≤ (u ^ (a - 1) * (1 - u) ^ (b - 1)) * z ^ (m - d) := by
          rw [show m - d = m + -d by ring, Real.rpow_add hz₀]
          apply mul_le_mul_of_nonneg_left _ hA
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hz₀.le _)
          exact (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hmr.le).trans
            (Real.rpow_le_rpow hx.1.le hz hm)
        _ ≤ _ := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hu.2) hz' (sub_nonpos.mpr hmd)) hA
    · exact integrableOn_beta_rpow ha (sub_pos.mpr hb)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
      have hx : Tendsto (fun x : ℝ => x ^ r) (𝓝[>] 0) (𝓝 0) := by
        have ht : Tendsto (fun x : ℝ => x ^ r) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ r)) :=
          (Real.continuousAt_rpow_const 0 r (Or.inr (hm.trans hmr.le))).continuousWithinAt
        simpa only [Real.zero_rpow (lt_of_le_of_lt hm hmr).ne'] using ht
      have hc : ContinuousAt (fun x : ℝ => 1 - (1 - x) * u) 0 := by fun_prop
      have hp : ContinuousAt (fun x : ℝ => (1 - (1 - x) * u) ^ (-d)) 0 :=
        (Real.continuousAt_rpow_const (1 - (1 - (0 : ℝ)) * u) (-d)
          (Or.inl (by simpa only [sub_zero, one_mul] using (sub_pos.mpr hu.2).ne'))).comp
          (f := fun x : ℝ => 1 - (1 - x) * u) hc
      have hconst : ContinuousAt (fun _ : ℝ => u ^ (a - 1) * (1 - u) ^ (b - 1)) 0 := continuousAt_const
      have ht := hx.mul ((hconst.mul hp).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
      change Tendsto (fun x => x ^ r * (u ^ (a - 1) * (1 - u) ^ (b - 1) *
        (1 - (1 - x) * u) ^ (-d))) _ (𝓝 (0 * _)) at ht
      simpa only [zero_mul] using ht
  simpa only [integral_zero, integral_const_mul, betaProfile] using hgoal

private noncomputable def fractionalReflect (x u : ℝ) := (1 - u) / (1 - x * u)

private theorem denominator_pos {x u : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < 1 - x * u :=
  sub_pos.mpr ((mul_le_of_le_one_right hx.1.le hu.2.le).trans_lt hx.2)

private theorem fractionalReflect_sub {x u : ℝ} (hd : 1 - x * u ≠ 0) :
    1 - fractionalReflect x u = ((1 - x) * u) / (1 - x * u) := by
  unfold fractionalReflect
  calc
    _ = ((1 - x * u) - (1 - u)) / (1 - x * u) := by rw [sub_div' hd, one_mul]
    _ = _ := by congr 1; ring

private theorem fractionalReflect_denominator {x u : ℝ} (hd : 1 - x * u ≠ 0) :
    1 - x * fractionalReflect x u = (1 - x) / (1 - x * u) := by
  unfold fractionalReflect
  field_simp [hd]
  ring

private theorem fractionalReflect_mem {x u : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) : fractionalReflect x u ∈ Ioo (0 : ℝ) 1 := by
  have hd : 0 < 1 - x * u := denominator_pos hx hu
  exact ⟨div_pos (sub_pos.mpr hu.2) hd,
    (div_lt_one hd).mpr (by nlinarith [mul_pos (sub_pos.mpr hx.2) hu.1])⟩

private theorem fractionalReflect_twice {x u : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) : fractionalReflect x (fractionalReflect x u) = u := by
  have hd : 0 < 1 - x * u := denominator_pos hx hu
  change (1 - fractionalReflect x u) / (1 - x * fractionalReflect x u) = u
  rw [fractionalReflect_sub hd.ne', fractionalReflect_denominator hd.ne']
  field_simp [(sub_pos.mpr hx.2).ne', hd.ne']

/-- The fractional substitution localizing the right endpoint writes the profile as a
power of 1-x times a Beta profile whose endpoint kernel may be integrable. -/
theorem betaProfile_fractional {a b d x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    betaProfile a b d x = (1 - x) ^ (b - d) * betaProfile b a (a + b - d) x := by
  let s := Ioo (0 : ℝ) 1
  have himg : fractionalReflect x '' s = s := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact fractionalReflect_mem hx hu
    · intro u hu
      exact ⟨fractionalReflect x u, fractionalReflect_mem hx hu, fractionalReflect_twice hx hu⟩
  have hinj : InjOn (fractionalReflect x) s := by
    intro u hu v hv he
    simpa only [fractionalReflect_twice hx hu, fractionalReflect_twice hx hv] using
      congrArg (fractionalReflect x) he
  have hderiv : ∀ u ∈ s, HasDerivWithinAt (fractionalReflect x)
      (-(1 - x) / (1 - x * u) ^ 2) s u := by
    intro u hu
    have hden : 0 < 1 - x * u := denominator_pos hx hu
    have h := ((hasDerivAt_id u).const_sub 1).div
      (((hasDerivAt_id u).const_mul x).const_sub 1) hden.ne'
    apply HasDerivAt.hasDerivWithinAt
    convert h using 1
    · rfl
    · simp only [id_eq]; ring
  unfold betaProfile
  rw [← integral_const_mul]
  nth_rw 1 [← (show fractionalReflect x '' Ioo (0 : ℝ) 1 = Ioo 0 1 from himg)]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have hden : 0 < 1 - x * u := denominator_pos hx hu
  have he : 0 < 1 - x := sub_pos.mpr hx.2
  simp only [smul_eq_mul, abs_div, abs_neg, abs_of_nonneg he.le, abs_of_nonneg (sq_nonneg (1 - x * u))]
  rw [fractionalReflect_sub hden.ne', fractionalReflect_denominator hden.ne', fractionalReflect,
    Real.div_rpow (sub_nonneg.mpr hu.2.le) hden.le,
    Real.div_rpow (mul_nonneg he.le hu.1.le) hden.le,
    Real.div_rpow he.le hden.le, Real.mul_rpow he.le hu.1.le,
    ← Real.rpow_two (1 - x * u)]
  have hex : (1 - x) ^ (b - d) = (1 - x) * (1 - x) ^ (b - 1) * (1 - x) ^ (-d) := by
    nth_rw 2 [← Real.rpow_one (1 - x)]
    rw [← Real.rpow_add he, ← Real.rpow_add he]
    congr 1
    ring
  have hdenpow : (1 - x * u) ^ (-(a + b - d)) =
      ((1 - x * u) ^ (2 : ℝ) * (1 - x * u) ^ (a - 1) *
        (1 - x * u) ^ (b - 1) * (1 - x * u) ^ (-d))⁻¹ := by
    rw [← Real.rpow_add hden, ← Real.rpow_add hden, ← Real.rpow_add hden,
      ← Real.rpow_neg hden.le]
    congr 1
    ring
  rw [hex, hdenpow]
  ring

end GrowthFragmentationMartingales.P52
