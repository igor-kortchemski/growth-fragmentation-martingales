/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Driver.Exponent
public import GrowthFragmentationMartingales.Proofs.Driver.CompoundPoisson
public import Mathlib.Probability.Distributions.Gaussian.Real

public section

open MeasureTheory ProbabilityTheory BGW.Probability Filter Set Topology
open scoped ENNReal NNReal MeasureTheory

namespace GrowthFragmentationMartingales.N1

private def cutoff (n : ℕ) : Set ℝ :=
  {y | ((n : ℝ) + 1)⁻¹ < min 1 (y ^ 2)}

private theorem measurableSet_cutoff (n : ℕ) : MeasurableSet (cutoff n) :=
  measurableSet_lt measurable_const (by fun_prop)

private noncomputable def truncation (c : Characteristics) (n : ℕ) : FiniteMeasure ℝ :=
  ⟨c.levy.restrict (cutoff n), ⟨by
    rw [Measure.restrict_apply_univ]
    exact (integrable_min_sq c).measure_gt_lt_top (by positivity)⟩⟩

private noncomputable def jumps (c : Characteristics) (t : ℝ≥0) (n : ℕ) : FiniteMeasure ℝ :=
  ⟨t • (truncation c n : Measure ℝ), inferInstance⟩

private noncomputable abbrev gaussian (c : Characteristics) (t : ℝ≥0) (n : ℕ) : Measure ℝ :=
  gaussianReal (t * (c.drift + ∫ y, compensation y ∂(truncation c n : Measure ℝ))) (t * c.sigmaSq)

/-- Finite-jump Gaussian and compound Poisson approximations in the paper's convention. -/
noncomputable def approximation (c : Characteristics) (t : ℝ≥0) (n : ℕ) :
    ProbabilityMeasure ℝ :=
  ⟨gaussian c t n ∗ (compoundPoisson (jumps c t n) : Measure ℝ), by
    unfold gaussian
    infer_instance⟩

private theorem integrable_exp_truncation (c : Characteristics) {q : ℝ} (hq : 0 ≤ q)
    (ht : Integrable (tailTerm q) c.levy) (n : ℕ) :
    Integrable (fun y : ℝ => Real.exp (q * y)) (truncation c n : Measure ℝ) := by
  have hbase : Integrable (fun _ : ℝ => Real.exp q + 1) (truncation c n : Measure ℝ) :=
    integrable_const _
  refine (hbase.add (ht.restrict (s := cutoff n))).mono'
    (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  by_cases hy : y ≤ 1
  · have hb := Real.exp_le_exp.mpr (mul_le_of_le_one_right hq hy)
    simpa only [Pi.add_apply] using (show Real.exp (q * y) ≤ Real.exp q + 1 + tailTerm q y by
      linarith [tailTerm_nonneg hq y])
  · simp only [Pi.add_apply, tailTerm, indicator_of_mem (show y ∈ Ioi (1 : ℝ) from lt_of_not_ge hy)]
    linarith [Real.exp_nonneg q]

private theorem integrable_exp_jumps (c : Characteristics) {q : ℝ} (hq : 0 ≤ q)
    (ht : Integrable (tailTerm q) c.levy) (t : ℝ≥0) (n : ℕ) :
    Integrable (fun y : ℝ => Real.exp (q * y)) (jumps c t n : Measure ℝ) := by
  change Integrable _ (t • (truncation c n : Measure ℝ))
  rw [← Measure.coe_nnreal_smul]
  exact (integrable_exp_truncation c hq ht n).smul_measure ENNReal.coe_ne_top

theorem integrable_exp_approximation (c : Characteristics) {q : ℝ} (hq : 0 ≤ q)
    (ht : Integrable (tailTerm q) c.levy) (t : ℝ≥0) (n : ℕ) :
    Integrable (fun x : ℝ => Real.exp (q * x)) (approximation c t n : Measure ℝ) := by
  exact integrable_exp_conv _ _ q (integrable_exp_mul_gaussianReal q)
    (integrable_exp_compoundPoisson _ _ (integrable_exp_jumps c hq ht t n))

private theorem integral_exp_sub_one (c : Characteristics) {z : ℂ} (hq : 0 ≤ z.re)
    (ht : Integrable (tailTerm z.re) c.levy) (n : ℕ) :
    (∫ y, (Complex.exp (z * y) - 1) ∂(truncation c n : Measure ℝ)) =
      (∫ y, jumpTerm z y ∂(truncation c n : Measure ℝ)) -
        z * (∫ y, compensation y ∂(truncation c n : Measure ℝ) : ℝ) := by
  have hc : Integrable compensation (truncation c n : Measure ℝ) :=
    (integrable_const (1 + Real.exp 1)).mono' measurable_compensation.aestronglyMeasurable
      (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using abs_compensation_le y)
  have hj : Integrable (jumpTerm z) (truncation c n : Measure ℝ) :=
    (integrable_jumpTerm c hq ht).restrict
  rw [← integral_complex_ofReal, ← integral_const_mul]
  calc
    _ = ∫ y, (jumpTerm z y - z * (compensation y : ℂ)) ∂(truncation c n : Measure ℝ) := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by unfold jumpTerm; ring
    _ = _ := integral_sub hj (hc.ofReal.const_mul z)

private noncomputable def exponentApprox (c : Characteristics) (z : ℂ) (n : ℕ) : ℂ :=
  c.sigmaSq * z ^ 2 / 2 + c.drift * z + ∫ y in cutoff n, jumpTerm z y ∂c.levy

private theorem complexMGF_approximation (c : Characteristics) {z : ℂ} (hq : 0 ≤ z.re)
    (ht : Integrable (tailTerm z.re) c.levy) (t : ℝ≥0) (n : ℕ) :
    complexMGF id (approximation c t n : Measure ℝ) z =
      Complex.exp ((t : ℝ) * exponentApprox c z n) := by
  change complexMGF id (gaussian c t n ∗ (compoundPoisson (jumps c t n) : Measure ℝ)) z = _
  rw [complexMGF_conv, complexMGF_compoundPoisson _ _ (integrable_exp_jumps c hq ht t n)]
  unfold gaussian
  rw [complexMGF_id_gaussianReal, ← Complex.exp_add]
  congr 1
  have hJ : (jumps c t n : Measure ℝ) = t • (truncation c n : Measure ℝ) := rfl
  rw [hJ, ← Measure.coe_nnreal_smul, integral_smul_measure, ENNReal.coe_toReal,
    integral_exp_sub_one c hq ht n]
  unfold exponentApprox
  change _ = (t : ℝ) * (c.sigmaSq * z ^ 2 / 2 + c.drift * z +
    ∫ y, jumpTerm z y ∂(truncation c n : Measure ℝ))
  simp only [Complex.real_smul, NNReal.coe_mul]
  push_cast
  ring

private theorem tendsto_exponentApprox (c : Characteristics) {z : ℂ} (hq : 0 ≤ z.re)
    (ht : Integrable (tailTerm z.re) c.levy) :
    Tendsto (exponentApprox c z) atTop (𝓝 (exponent c z)) := by
  have hj := integrable_jumpTerm c hq ht
  have hi : Tendsto (fun n => ∫ y in cutoff n, jumpTerm z y ∂c.levy) atTop
      (𝓝 (∫ y, jumpTerm z y ∂c.levy)) := by
    simp_rw [← integral_indicator (measurableSet_cutoff _)]
    refine tendsto_integral_of_dominated_convergence (fun y => ‖jumpTerm z y‖)
      (fun n => (hj.indicator (measurableSet_cutoff n)).aestronglyMeasurable) hj.norm ?_ ?_
    · intro n
      exact ae_of_all _ fun y => norm_indicator_le_norm_self _ _
    · refine ae_of_all _ fun y => ?_
      by_cases hy : y = 0
      · subst y
        have h0 : jumpTerm z 0 = 0 := by simp [jumpTerm, compensation]
        have hall (n : ℕ) : (cutoff n).indicator (jumpTerm z) 0 = 0 := by
          by_cases h : (0 : ℝ) ∈ cutoff n
          · rw [indicator_of_mem h, h0]
          · exact indicator_of_notMem h _
        simp only [hall, h0]
        exact tendsto_const_nhds
      · have hpos : 0 < min 1 (y ^ 2) := lt_min zero_lt_one (sq_pos_of_ne_zero hy)
        have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
              tendsto_natCast_atTop_atTop)
        exact tendsto_const_nhds.congr' <| (hinv.eventually (eventually_lt_nhds hpos)).mono
          fun n hn => (indicator_of_mem (show y ∈ cutoff n from hn) _).symm
  exact tendsto_const_nhds.add hi

/-- The complex transforms converge on each vertical line with finite exponential moment. -/
theorem tendsto_complexMGF_approximation (c : Characteristics) {z : ℂ} (hq : 0 ≤ z.re)
    (ht : Integrable (tailTerm z.re) c.levy) (t : ℝ≥0) :
    Tendsto (fun n => complexMGF id (approximation c t n : Measure ℝ) z) atTop
      (𝓝 (Complex.exp ((t : ℝ) * exponent c z))) := by
  simp_rw [complexMGF_approximation c hq ht]
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_exponentApprox c hq ht).const_mul _)

/-- Continuity along the vertical line through a nonnegative argument with finite moment. -/
theorem continuousAt_exponent_line (c : Characteristics) {q : ℝ} (hq : 0 ≤ q)
    (ht : Integrable (tailTerm q) c.levy) :
    ContinuousAt (fun u : ℝ => exponent c ((q : ℂ) + (u : ℂ) * Complex.I)) 0 := by
  let z (u : ℝ) := (q : ℂ) + (u : ℂ) * Complex.I
  let M := q + 1
  have hz : Continuous z := by dsimp [z]; fun_prop
  have hzre (u : ℝ) : (z u).re = q := by simp [z]
  have hi : ContinuousAt (fun u => ∫ y, jumpTerm (z u) y ∂c.levy) 0 := by
    apply tendsto_integral_filter_of_dominated_convergence
      (bound := fun y => (M ^ 2 + M + (Real.exp q + 2 + M * (1 + Real.exp 1)) * M ^ 2) *
        min 1 (y ^ 2) + tailTerm q y)
    · exact Eventually.of_forall fun u => (measurable_jumpTerm (z u)).aestronglyMeasurable
    · have hnear : ∀ᶠ u : ℝ in 𝓝 0, |u| < 1 := by
        change {u : ℝ | |u| < 1} ∈ 𝓝 0
        simpa [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds (0 : ℝ) zero_lt_one
      refine hnear.mono fun u hu => ae_of_all _ fun y => ?_
      apply norm_jumpTerm_le hq (hzre u) (by dsimp [M]; linarith)
      calc
        ‖z u‖ ≤ ‖(q : ℂ)‖ + ‖(u : ℂ) * Complex.I‖ := norm_add_le _ _
        _ ≤ M := by simpa [M, abs_of_nonneg hq] using add_le_add_right hu.le q
    · exact ((integrable_min_sq c).const_mul _).add ht
    · exact ae_of_all _ fun y => ((continuous_jumpTerm y).comp hz).continuousAt
  change ContinuousAt (fun u => c.sigmaSq * z u ^ 2 / 2 + c.drift * z u +
    ∫ y, jumpTerm (z u) y ∂c.levy) 0
  exact ContinuousAt.add (by fun_prop) hi

end GrowthFragmentationMartingales.N1
