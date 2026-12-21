/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.Lamperti
public import SelfSimilarMarkovChains.Estimates.Lifetime

@[expose] public section

open MeasureTheory Set SelfSimilarMarkovChains
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

/-- Linear truncation in the Markov-chain limit theorem. -/
noncomputable def packageTruncation (y : ℝ) : ℝ := (Icc (-1 : ℝ) 1).indicator id y

/-- Change from the exponential truncation of the cell to the linear
truncation of the chain limit theorem. -/
noncomputable def cutoffChange (y : ℝ) : ℝ := N1.compensation y + packageTruncation y

theorem measurable_packageTruncation : Measurable packageTruncation :=
  measurable_id.indicator measurableSet_Icc

theorem measurable_cutoffChange : Measurable cutoffChange :=
  N1.measurable_compensation.add measurable_packageTruncation

theorem integrable_cutoffChange (ch : Characteristics) : Integrable cutoffChange ch.levy := by
  apply (N1.integrable_min_sq ch).mono' measurable_cutoffChange.aestronglyMeasurable
  refine ae_of_all _ fun y => ?_
  by_cases hy : y ∈ Icc (-1 : ℝ) 1
  · have hy' : ‖y‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact abs_le.mpr hy
    have hh := Real.norm_exp_sub_one_sub_id_le hy'
    rw [cutoffChange, N1.compensation, packageTruncation, indicator_of_mem hy,
      indicator_of_mem (show y ∈ Iic (1 : ℝ) from hy.2)]
    have he : 1 - Real.exp y + id y = -(Real.exp y - 1 - y) := by change _ + y = _; ring
    rw [he, norm_neg, min_eq_right]
    · simpa only [Real.norm_eq_abs, sq_abs] using hh
    · simpa only [Real.norm_eq_abs, sq_abs, one_pow] using pow_le_pow_left₀ (norm_nonneg y) hy' 2
  · have hs : 1 ≤ y ^ 2 := by
      have hh : 1 ≤ |y| := le_of_lt (lt_of_not_ge (fun h => hy (abs_le.mp h)))
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hh 2
    rw [min_eq_left hs, cutoffChange, packageTruncation, indicator_of_notMem hy, add_zero]
    by_cases h : y ≤ 1
    · have hneg : y < -1 := by
        exact lt_of_not_ge (fun h' => hy ⟨h', h⟩)
      rw [N1.compensation, indicator_of_mem (show y ∈ Iic (1 : ℝ) from h), Real.norm_of_nonneg
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
      exact sub_le_self _ (Real.exp_nonneg _)
    · rw [N1.compensation, indicator_of_notMem (show y ∉ Iic (1 : ℝ) from h), norm_zero]
      exact zero_le_one

/-- Drift of the time-accelerated driver in the package cutoff. -/
noncomputable def packageDrift (a : ℝ) (ch : Characteristics) : ℝ :=
  a * (ch.drift + ∫ y, cutoffChange y ∂ch.levy)

/-- The package jump integrand at a general complex argument. -/
noncomputable def packageJump (z : ℂ) (y : ℝ) : ℂ :=
  Complex.exp (z * y) - 1 - z * packageTruncation y

theorem packageJump_eq (z : ℂ) (y : ℝ) :
    packageJump z y = N1.jumpTerm z y - z * (cutoffChange y : ℂ) := by
  simp only [packageJump, N1.jumpTerm, cutoffChange, Complex.ofReal_add]
  ring

theorem integral_packageJump (ch : Characteristics) {z : ℂ} (hz : 0 ≤ z.re)
    (ht : Integrable (N1.tailTerm z.re) ch.levy) :
    (∫ y, packageJump z y ∂ch.levy) =
      (∫ y, N1.jumpTerm z y ∂ch.levy) - z * ((∫ y, cutoffChange y ∂ch.levy : ℝ) : ℂ) := by
  have hc : Integrable (fun y => (cutoffChange y : ℂ)) ch.levy :=
    (integrable_cutoffChange ch).ofReal
  simp_rw [packageJump_eq]
  rw [integral_sub (N1.integrable_jumpTerm ch hz ht) (hc.const_mul z), integral_const_mul,
    integral_complex_ofReal]

private theorem packageTruncation_eq_indicator (y : ℝ) :
    packageTruncation y = y * (Icc (-1 : ℝ) 1).indicator 1 y := by
  by_cases h : y ∈ Icc (-1 : ℝ) 1 <;> simp [packageTruncation, h]

/-- At zero Gaussian variance the characteristic exponents agree after
changing cutoff and applying the time multiplier. -/
theorem charExponent_eq_of_packageDrift {ch : Characteristics} (hσ : ch.sigmaSq = 0)
    {a : ℝ} (ha : 0 ≤ a) (u : ℝ) :
    charExponent 0 (packageDrift a ch) (ENNReal.ofReal a • ch.levy) u =
      (a : ℂ) * N1.exponent ch ((u : ℂ) * Complex.I) := by
  let z : ℂ := (u : ℂ) * Complex.I
  have hz : z.re = 0 := by simp [z, Complex.mul_re]
  have ht : Integrable (N1.tailTerm z.re) ch.levy := by
    rw [hz]
    simp [N1.tailTerm]
  have he (y : ℝ) : (Complex.exp (Complex.I * (u : ℂ) * y) - 1 -
      Complex.I * (u : ℂ) * y * (↑((Icc (-1 : ℝ) 1).indicator 1 y) : ℂ)) = packageJump z y := by
    rw [packageJump, packageTruncation_eq_indicator, Complex.ofReal_mul]
    have hh : (Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℂ) y =
        (((Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) y : ℝ) : ℂ) := by
      by_cases h : y ∈ Icc (-1 : ℝ) 1 <;> simp [h]
    rw [hh]
    dsimp only [z]
    ring
  unfold charExponent N1.exponent
  simp_rw [he]
  rw [integral_smul_measure, ENNReal.toReal_ofReal ha, integral_packageJump ch (hz ▸ le_rfl) ht, hσ]
  simp only [packageDrift, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_zero,
    NNReal.coe_zero]
  rw [Complex.real_smul]
  dsimp only [z]
  push_cast
  ring

/-- The real Laplace exponents agree in the same cutoff for every finite
nonnegative argument. -/
theorem laplaceExponent_eq_of_packageDrift {ch : Characteristics} (hσ : ch.sigmaSq = 0)
    (hk : ch.killing = 0) {a : ℝ} (ha : 0 ≤ a) {u : ℝ} (hu : 0 ≤ u) (hf : ch.Psi u ≠ ⊤) :
    laplaceExponent 0 (packageDrift a ch) (ENNReal.ofReal a • ch.levy) u =
      a * (ch.Psi u).toReal := by
  have ht := N1.integrable_tailTerm ch hu hf
  have he (y : ℝ) : ((Real.exp (u * y) - 1 -
      u * y * (Icc (-1 : ℝ) 1).indicator 1 y : ℝ) : ℂ) = packageJump (u : ℂ) y := by
    rw [packageJump, packageTruncation_eq_indicator]
    push_cast
    ring
  have h := integral_packageJump ch (z := (u : ℂ)) (by simpa) (by simpa using ht)
  have hx := N1.exponent_real ch hu hf
  rw [N1.exponent, hσ, hk] at hx
  have hreal := congrArg Complex.re h
  have hexp := congrArg Complex.re hx
  unfold laplaceExponent packageDrift
  rw [integral_smul_measure, ENNReal.toReal_ofReal ha]
  have hJ : (∫ y, (Real.exp (u * y) - 1 -
      u * y * (Icc (-1 : ℝ) 1).indicator 1 y) ∂ch.levy) =
      (∫ y, packageJump (u : ℂ) y ∂ch.levy).re := by
    rw [← Complex.ofReal_re (∫ y, (Real.exp (u * y) - 1 -
      u * y * (Icc (-1 : ℝ) 1).indicator 1 y) ∂ch.levy), ← integral_complex_ofReal]
    simp_rw [he]
  rw [hJ]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, NNReal.coe_zero, Complex.ofReal_zero, Complex.add_re, add_zero] at hreal hexp
  simp at hexp
  linear_combination a * hreal + a * hexp

/-- The accelerated jump measure satisfies the integrability condition
required by the chain package. -/
theorem isLevyMeasure_smul {ch : Characteristics} {a : ℝ}
    (hn : ch.levy {-1} = 0) (hp : ch.levy {1} = 0) :
    IsLevyMeasure (ENNReal.ofReal a • ch.levy) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Measure.smul_apply, ch.levy_zero]
  · simp [Measure.smul_apply, hn]
  · simp [Measure.smul_apply, hp]
  · rw [lintegral_smul_measure]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ch.lintegral_min_sq_lt_top

/-- The large-jump exponential moment is finite at a finite positive
argument of the cell's Laplace exponent. -/
theorem accelerated_exp_moment {ch : Characteristics} {a u : ℝ} (hu : 0 ≤ u)
    (hfin : ch.Psi u ≠ ⊤) (hp : ch.levy {1} = 0) :
    ∫⁻ y in Ici 1, ENNReal.ofReal (Real.exp (u * y)) ∂(ENNReal.ofReal a • ch.levy) < ⊤ := by
  have he : Ici (1 : ℝ) =ᵐ[ch.levy] Ioi 1 := by
    have hne : ∀ᵐ y ∂ch.levy, y ∉ ({1} : Set ℝ) := ae_iff.mpr (by simpa using hp)
    filter_upwards [hne] with y hy
    simp only [mem_singleton_iff] at hy
    exact propext ⟨fun h => lt_of_le_of_ne h (Ne.symm hy), le_of_lt⟩
  rw [Measure.restrict_smul, lintegral_smul_measure, setLIntegral_congr he]
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  have hlarge := (N2Shift.psi_ne_top_iff ch u).mp hfin
  have ht : (∫⁻ y in Ioi (1 : ℝ), (ENNReal.ofReal (Real.exp (u * y) - 1) + 1) ∂ch.levy) < ⊤ := by
    rw [lintegral_add_left (by fun_prop), lintegral_const, Measure.restrict_apply_univ, one_mul]
    exact ENNReal.add_lt_top.mpr ⟨hlarge.lt_top, N2Shift.measure_Ioi_one_lt_top ch⟩
  apply lt_of_eq_of_lt _ ht
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add
    (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hu (zero_le_one.trans hy.le)))) zero_le_one]
  rw [sub_add_cancel]

end GrowthFragmentationMartingales.P66
