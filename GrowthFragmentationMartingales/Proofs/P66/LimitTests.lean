/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.GridDominance

@[expose] public section

open Filter MeasureTheory Set SelfSimilarMarkovChains
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P66

/-- The measure obtained by taking the logarithm of the limiting ratio. -/
noncomputable def perimeterJumpMeasure (rule : PerimeterRule) (c θ : ℝ) : Measure ℝ :=
  ((volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun x => ENNReal.ofReal (ratioJumpDensity rule c θ x))).map Real.log

/-- The logarithmic jump measures have no atoms, including at the
truncation endpoints. -/
theorem perimeterJumpMeasure_singleton (rule : PerimeterRule) (c θ y : ℝ) :
    perimeterJumpMeasure rule c θ {y} = 0 := by
  have hs : MeasurableSet (Real.log ⁻¹' ({y} : Set ℝ)) :=
    Real.measurable_log (measurableSet_singleton y)
  have he : Real.log ⁻¹' ({y} : Set ℝ) ∩ Ioi 0 = {Real.exp y} := by
    ext x
    constructor
    · rintro ⟨hl, hx⟩
      change Real.log x = y at hl
      rw [mem_singleton_iff, ← hl, Real.exp_log hx]
    · rintro (rfl : x = Real.exp y)
      exact ⟨by simp, Real.exp_pos y⟩
  rw [perimeterJumpMeasure, Measure.map_apply Real.measurable_log (measurableSet_singleton y),
    withDensity_apply _ hs, Measure.restrict_restrict hs, he,
    Measure.restrict_eq_zero.mpr (measure_singleton (Real.exp y)), lintegral_zero_measure]

theorem measurable_ratioJumpDensity (rule : PerimeterRule) (c θ : ℝ) :
    Measurable (ratioJumpDensity rule c θ) := by
  have hs : Measurable (limitSplitFactor rule) := by
    cases rule with
    | infinite => exact measurable_const
    | pointed => exact measurable_const
    | largest => exact measurable_const.ite measurableSet_Ioi measurable_const
  unfold ratioJumpDensity
  exact (by fun_prop : Measurable (fun x : ℝ =>
    c * (x - 1) ^ (-θ - 1) * x ^ perimeterWeightExponent θ rule)).ite measurableSet_Ioi
    (hs.mul (by fun_prop))

theorem ratioJumpDensity_nonneg {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) {x : ℝ} (hx : 0 < x) :
    0 ≤ ratioJumpDensity rule c θ x := by
  have hc := hq.2.1
  have hcos : 0 < Real.cos ((1 + θ) * Real.pi) := by
    have hh := cq_pos hq
    unfold cq at hh
    exact pos_of_mul_pos_right ((div_pos_iff_of_pos_left (mul_pos Real.pi_pos hc)).mp hh)
      (Real.Gamma_pos_of_pos (by linarith [hq.2.2.2.1])).le
  have hs : 0 ≤ limitSplitFactor rule x := by
    cases rule <;> unfold limitSplitFactor <;> split_ifs <;> norm_num
  unfold ratioJumpDensity
  split_ifs with h
  · have hh : 0 ≤ x - 1 := sub_nonneg.mpr h.le
    positivity
  · have hh : 0 ≤ 1 - x := sub_nonneg.mpr (le_of_not_gt h)
    positivity

theorem integral_perimeterJumpMeasure {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂perimeterJumpMeasure rule c θ) =
      ∫ x in Ioi (0 : ℝ), ratioJumpDensity rule c θ x * f (Real.log x) := by
  rw [perimeterJumpMeasure, integral_map Real.measurable_log.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by exact (measurable_ratioJumpDensity rule c θ).ennreal_ofReal)
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [ENNReal.toReal_ofReal (ratioJumpDensity_nonneg hq rule hx)]
  rfl

/-- Convergence for bounded logarithmic tests with quadratic vanishing at
zero and continuity almost everywhere in the ratio coordinate. -/
theorem tendsto_perimeterKernel_log_test {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) {f : ℝ → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : 0 < B) (hfB : ∀ x, ‖f x‖ ≤ B)
    (hquad : ∀ y, 0 < y → ‖f (Real.log y)‖ ≤ B * min 1 ((y - 1) ^ 2))
    (hcont : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
      ContinuousAt (fun x => f (Real.log x)) y) :
    Tendsto (fun n : ℕ+ => shiftedScale θ n *
      ∫ x, f x ∂jumpLaw (perimeterKernel hq rule) n) atTop
      (𝓝 (∫ x, f x ∂perimeterJumpMeasure rule c θ)) := by
  let G (m : ℕ) (x : ℝ) :=
    scaledGridAtom rule q γ θ m x * f (Real.log (arrivalRatio m (ratioGrid m x)))
  let H (x : ℝ) := ratioJumpDensity rule c θ x * f (Real.log x)
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hg (m : ℕ) : Measurable (G m) := by
    let g (k : ℕ) := (m : ℝ) ^ (θ + 1) * (perimeterAtom rule q γ m k).toReal *
      f (Real.log (arrivalRatio m k))
    exact (measurable_of_countable g).comp (measurable_ratioGrid m)
  obtain ⟨C, hC, hdom⟩ := scaledGridAtom_test_bound hq rule hB hquad
  have hdom' (m : ℕ) (hm : 2 ≤ m) : ∀ᵐ x ∂μ, ‖G m x‖ ≤ C * gridEnvelope θ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, μ.ae_ne 1] with x hx h1
    exact hdom m hm x hx h1
  have hd : Integrable (fun x => C * gridEnvelope θ x) μ :=
    (integrableOn_gridEnvelope hq.2.2.2.1 hq.2.2.2.2.1).const_mul C
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun m => G m x) atTop (𝓝 (H x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, μ.ae_ne 1, μ.ae_ne (1 / 2), hcont]
      with x hx h1 hh hc
    exact (tendsto_scaledGridAtom hq rule hx h1 hh).mul
      (hc.tendsto.comp (tendsto_arrivalRatio_grid hx.le))
  have hDCT := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (fun x => C * gridEnvelope θ x) (Eventually.of_forall fun m => (hg m).aestronglyMeasurable)
    ((eventually_ge_atTop (2 : ℕ)).mono hdom') hd hlim
  have hparam : Tendsto (fun n : ℕ+ => (n : ℕ) - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop (b + 1))]
      with n hn
    omega
  rw [integral_perimeterJumpMeasure hq rule hf]
  apply (hDCT.comp hparam).congr'
  filter_upwards [hparam.eventually (eventually_ge_atTop 2)] with n hn
  let m := (n : ℕ) - 1
  have hm : 0 < m := by dsimp [m]; omega
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have he : Nat.succPNat m = n := by
    apply Subtype.ext
    change m + 1 = (n : ℕ)
    dsimp [m]
    have := n.pos
    omega
  have hi : IntegrableOn (G m) (Ioi 0) := hd.mono' (hg m).aestronglyMeasurable (hdom' m hn)
  change (∫ x in Ioi (0 : ℝ), G m x) = _
  rw [← he, integral_jumpLaw_eq_tsum hq rule hf hfB]
  change _ = shiftedScale θ (m + 1) * _
  rw [shiftedScale_succ θ hm]
  let g (k : ℕ) := (m : ℝ) ^ (θ + 1) * (perimeterAtom rule q γ m k).toReal *
    f (Real.log (arrivalRatio m k))
  change (∫ x in Ioi (0 : ℝ), g ⌊(m : ℝ) * x⌋₊) = _
  rw [integral_grid_Ioi hmR g hi, ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro k
  dsimp only [g]
  rw [Real.rpow_add hmR, Real.rpow_one]
  field_simp

private theorem quadratic_test_bound {F : ℝ → ℝ} {M D : ℝ}
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hf : ∀ y, 0 < y → ‖F y‖ ≤ M)
    (hlocal : ∀ᶠ y in 𝓝 1, ‖F y‖ ≤ D * (y - 1) ^ 2) :
    ∃ B : ℝ, 0 < B ∧ M ≤ B ∧ ∀ y, 0 < y → ‖F y‖ ≤ B * min 1 ((y - 1) ^ 2) := by
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff_ball.mp hlocal
  let B := M + D + M / ε ^ 2 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hMB : M ≤ B := by dsimp [B]; linarith [div_nonneg hM (sq_nonneg ε)]
  have hDB : D ≤ B := by dsimp [B]; linarith [div_nonneg hM (sq_nonneg ε)]
  have hMB' : M / ε ^ 2 ≤ B := by dsimp [B]; linarith
  refine ⟨B, hB, hMB, fun y hy => ?_⟩
  rw [mul_min_of_nonneg _ _ hB.le, mul_one]
  refine le_min ((hf y hy).trans hMB) ?_
  by_cases he : y ∈ Metric.ball (1 : ℝ) ε
  · exact (hε' y he).trans (mul_le_mul_of_nonneg_right hDB (sq_nonneg _))
  · have hεy : ε ≤ |y - 1| := by
      simpa only [Metric.mem_ball, Real.dist_eq, not_lt] using he
    have hεy' : ε ^ 2 ≤ (y - 1) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hε.le hεy 2
    have h := mul_le_mul hMB' hεy' (sq_nonneg ε) hB.le
    rw [div_mul_cancel₀ _ (by positivity)] at h
    exact (hf y hy).trans h

/-- The scaled logarithmic step measures converge vaguely off zero. -/
theorem a1_perimeterKernel {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) :
    A1 (perimeterKernel hq rule) (shiftedScale θ) (perimeterJumpMeasure rule c θ) := by
  intro f hf hz
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hM₀ : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 (mem_univ _))
  let g (x : ℝ) := f (x : EReal)
  have hg : Continuous g := hf.comp continuous_coe_real_ereal
  have hz' : ∀ᶠ y : ℝ in 𝓝 1, g (Real.log y) = 0 := by
    have ht := continuous_coe_real_ereal.continuousAt.comp (Real.continuousAt_log one_ne_zero)
    have ht' : Tendsto (fun y : ℝ => (Real.log y : EReal)) (𝓝 1) (𝓝 0) := by
      change Tendsto (Real.toEReal ∘ Real.log) (𝓝 1) (𝓝 0)
      simpa only [Function.comp_apply, Real.log_one, EReal.coe_zero] using ht.tendsto
    exact ht'.eventually hz
  obtain ⟨B, hB, hMB, hquad⟩ := quadratic_test_bound (F := g ∘ Real.log) hM₀
    (D := 0) le_rfl (fun y _ => hM _ (mem_univ _)) (hz'.mono fun y hy => by
      change ‖g (Real.log y)‖ ≤ _
      simp [hy])
  exact tendsto_perimeterKernel_log_test hq rule hg.measurable hB
    (fun x => (hM _ (mem_univ _)).trans hMB) hquad
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy =>
      hg.continuousAt.comp (Real.continuousAt_log (ne_of_gt hy)))

private theorem abs_log_le_two_sub_one {x : ℝ} (hx : 1 / 2 ≤ x) :
    |Real.log x| ≤ 2 * |x - 1| := by
  have hp : 0 < x := by linarith
  have hu := Real.log_le_sub_one_of_pos hp
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  have he : x⁻¹ - 1 = (1 - x) / x := by field_simp
  rw [he] at hl
  have hb : (1 - x) / x ≤ 2 * |x - 1| := by
    apply (div_le_iff₀ hp).mpr
    have hab := neg_abs_le (x - 1)
    nlinarith [mul_nonneg (abs_nonneg (x - 1)) (show 0 ≤ 2 * x - 1 by linarith)]
  exact abs_le.mpr ⟨by linarith, by linarith [le_abs_self (x - 1), abs_nonneg (x - 1)]⟩

/-- The second-moment half of (A2), with zero Gaussian variance. -/
theorem truncated_second_moment_perimeterKernel {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) :
    Tendsto (fun n : ℕ+ => shiftedScale θ n *
      ∫ x in Icc (-1 : ℝ) 1, x ^ 2 ∂jumpLaw (perimeterKernel hq rule) n) atTop
      (𝓝 (∫ x in Icc (-1 : ℝ) 1, x ^ 2 ∂perimeterJumpMeasure rule c θ)) := by
  let f := (Icc (-1 : ℝ) 1).indicator (fun x : ℝ => x ^ 2)
  have hf : Measurable f := (by fun_prop : Measurable (fun x : ℝ => x ^ 2)).indicator measurableSet_Icc
  have hfB (x : ℝ) : ‖f x‖ ≤ 1 := by
    by_cases h : x ∈ Icc (-1 : ℝ) 1
    · have h' := abs_le.mpr h
      dsimp only [f]
      rw [indicator_of_mem h, Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) h' 2
    · dsimp only [f]
      rw [indicator_of_notMem h, norm_zero]
      exact zero_le_one
  have hlocal : ∀ᶠ x in 𝓝 1, ‖f (Real.log x)‖ ≤ 4 * (x - 1) ^ 2 := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
    by_cases h : Real.log x ∈ Icc (-1 : ℝ) 1
    · dsimp only [f]
      rw [indicator_of_mem h, Real.norm_of_nonneg (sq_nonneg _)]
      have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_log_le_two_sub_one hx.le) 2
      simpa only [mul_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using hh
    · dsimp only [f]
      rw [indicator_of_notMem h, norm_zero]
      positivity
  obtain ⟨B, hB, hB₁, hquad⟩ :=
    quadratic_test_bound (F := f ∘ Real.log) zero_le_one (by norm_num) (fun y _ => hfB (Real.log y)) hlocal
  have hc : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), ContinuousAt (fun x => f (Real.log x)) y := by
    let μ := volume.restrict (Ioi (0 : ℝ))
    filter_upwards [ae_restrict_mem measurableSet_Ioi, μ.ae_ne (Real.exp (-1)), μ.ae_ne (Real.exp 1)]
      with y hy hneg hpos
    have hy' : 0 < y := hy
    have hneg' : Real.log y ≠ -1 := fun h => hneg (by rw [← Real.exp_log hy', h])
    have hpos' : Real.log y ≠ 1 := fun h => hpos (by rw [← Real.exp_log hy', h])
    have hfront : Real.log y ∉ frontier (Icc (-1 : ℝ) 1) := by
      rw [frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
      simpa using ⟨hneg', hpos'⟩
    exact ((by fun_prop : Continuous (fun x : ℝ => x ^ 2)).continuousOn.continuousAt_indicator
      hfront).comp (Real.continuousAt_log hy'.ne')
  simpa only [f, integral_indicator measurableSet_Icc] using
    tendsto_perimeterKernel_log_test hq rule hf hB (fun x => (hfB x).trans hB₁) hquad hc

end GrowthFragmentationMartingales.P66
