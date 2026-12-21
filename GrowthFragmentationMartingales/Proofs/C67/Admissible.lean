/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.Roots
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.C67

/-- Every realization of the cumulant in Corollary 6.7 (`cor:area`) has
negative jumps, so the hypotheses of Theorem 3.7 (`T3`) apply. -/
theorem admissible_of_kappaTheta {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) {θ : ℝ} (hθ : 1 / 2 < θ)
    (hκ : ∀ q ∈ Ioo θ (2 * θ + 1), c.kappa q = (kappaTheta θ q : EReal)) :
    c.IsAdmissible (θ + 3 / 2) ∧ c.IsLowerRoot (θ + 1 / 2) (θ + 3 / 2) := by
  obtain ⟨hp, hm⟩ := P52.roots_of_kappaTheta hθ hκ
  refine ⟨⟨?_, hp⟩, hm⟩
  intro hz
  have hψ (q : ℝ) : c.Psi q = c.kappa q := by
    rw [Characteristics.kappa, Measure.restrict_eq_zero.mpr hz, lintegral_zero_measure]
    simp
  let m := θ + 1 / 2
  let z := θ + 1
  let r := m / z
  have hm₀ : 0 < m := by dsimp [m]; linarith
  have hz₀ : 0 < z := by dsimp [z]; linarith
  have hr₀ : 0 < r := div_pos hm₀ hz₀
  have hr₁ : r ≤ 1 := (div_le_one₀ hz₀).mpr (by dsimp [m, z]; linarith)
  have he : r * z = m := div_mul_cancel₀ _ hz₀.ne'
  have hκz : kappaTheta θ z < 0 := by
    unfold kappaTheta
    rw [show z - θ = 1 by dsimp [z]; ring, mul_one, Real.cos_pi]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (by norm_num) Real.pi_pos) (Real.Gamma_pos_of_pos one_pos))
      (Real.Gamma_pos_of_pos (by dsimp [z]; linarith))
  have hψm : c.Psi m = 0 := (hψ m).trans hm.2.2.1
  have hψz : c.Psi z = (kappaTheta θ z : EReal) :=
    (hψ z).trans (hκ z ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩)
  let X (w : Ω) : ℝ := ξ w 1
  let k : ℝ := c.killing
  let := hξ.isProbabilityMeasure
  have hmgfm : mgf X μ m = Real.exp k := by
    simpa [X, k, hξ.zero, hψm] using
      hξ.laplace 0 1 (by norm_num) m hm₀.le (by rw [hψm]; exact EReal.zero_ne_top)
  have hmgfz : mgf X μ z = Real.exp (kappaTheta θ z + k) := by
    simpa [X, k, hξ.zero, hψz] using
      hξ.laplace 0 1 (by norm_num) z hz₀.le (by rw [hψz]; exact EReal.coe_ne_top _)
  have hintm : Integrable (fun w => Real.exp (m * X w)) μ := by
    by_contra hn
    rw [mgf_undef hn] at hmgfm
    exact (Real.exp_ne_zero _) hmgfm.symm
  have hintz : Integrable (fun w => Real.exp (z * X w)) μ := by
    by_contra hn
    rw [mgf_undef hn] at hmgfz
    exact (Real.exp_ne_zero _) hmgfz.symm
  have hbound (w : Ω) : Real.exp (m * X w) ≤ (1 - r) + r * Real.exp (z * X w) := by
    have hh := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (z * X w))
      (sub_nonneg.mpr hr₁) hr₀.le (sub_add_cancel _ _)
    simpa only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, ← mul_assoc, he] using hh
  have hmgf : mgf X μ m ≤ (1 - r) + r * mgf X μ z := by
    unfold mgf
    have h := integral_mono hintm ((integrable_const (1 - r)).add (hintz.const_mul r)) hbound
    change (∫ w, Real.exp (m * X w) ∂μ) ≤ ∫ w, (1 - r) + r * Real.exp (z * X w) ∂μ at h
    rwa [integral_add (integrable_const (1 - r)) (hintz.const_mul r), integral_const_mul,
      integral_const, probReal_univ, one_smul] at h
  have hk : 1 ≤ Real.exp k := Real.one_le_exp_iff.mpr (NNReal.coe_nonneg _)
  have hsmall : Real.exp (kappaTheta θ z + k) < Real.exp k :=
    Real.exp_lt_exp.mpr (add_lt_of_neg_left k hκz)
  rw [hmgfm, hmgfz] at hmgf
  nlinarith [mul_nonneg (sub_nonneg.mpr hr₁) (sub_nonneg.mpr hk),
    mul_pos hr₀ (sub_pos.mpr hsmall)]

end GrowthFragmentationMartingales.C67
