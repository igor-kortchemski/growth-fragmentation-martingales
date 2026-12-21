/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Moments.ComplexMGF

/-!
# Uniqueness from moment generating functions on a right neighbourhood of zero
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology Complex
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.DriverLLN

private lemma Ioo_subset_interior_integrableExpSet {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} {r : ℝ}
    (hint : ∀ q ∈ Ioo (0 : ℝ) r, Integrable (fun ω => Real.exp (q * X ω)) μ) :
    Ioo (0 : ℝ) r ⊆ interior (integrableExpSet X μ) :=
  interior_maximal (fun q hq => hint q hq) isOpen_Ioo

private lemma analyticOnNhd_complexMGF_of_Ioo {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} {r : ℝ}
    (hint : ∀ q ∈ Ioo (0 : ℝ) r, Integrable (fun ω => Real.exp (q * X ω)) μ) :
    AnalyticOnNhd ℂ (complexMGF X μ) {z : ℂ | z.re ∈ Ioo (0 : ℝ) r} := by
  intro z hz
  exact analyticAt_complexMGF (Ioo_subset_interior_integrableExpSet hint hz)

private lemma complexMGF_eq_on_halfStrip {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {μ : Measure Ω} {r : ℝ} (hr : 0 < r)
    (hintX : ∀ q ∈ Ioo (0 : ℝ) r, Integrable (fun ω => Real.exp (q * X ω)) μ)
    (hintY : ∀ q ∈ Ioo (0 : ℝ) r, Integrable (fun ω => Real.exp (q * Y ω)) μ)
    (hL : ∀ q ∈ Ioo (0 : ℝ) r, mgf X μ q = mgf Y μ q)
    {z : ℂ} (hz : z.re ∈ Ioo (0 : ℝ) r) : complexMGF X μ z = complexMGF Y μ z := by
  let U : Set ℂ := {z : ℂ | z.re ∈ Ioo (0 : ℝ) r}
  let q : ℕ → ℝ := fun n => r / 2 + r / (4 * (n + 2))
  have hq_mem (n : ℕ) : q n ∈ Ioo (0 : ℝ) r := by
    have hn : (0 : ℝ) < n + 2 := by positivity
    have hqpos : 0 < r / (4 * (n + 2)) := by positivity
    have hqle : r / (4 * (n + 2)) ≤ r / 4 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      calc
        r / (4 * (n + 2)) = (r / 4) / (n + 2) := by field_simp
        _ ≤ (r / 4) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hn1
        _ = r / 4 := div_one _
    dsimp [q]
    constructor <;> linarith
  have hq_lim : Tendsto q atTop (𝓝 (r / 2)) := by
    have hn : Tendsto (fun n : ℕ => r / (4 * (n + 2))) atTop (𝓝 0) := by
      have hshift : Tendsto (fun n : ℕ => (4 : ℝ) * (n + 2)) atTop atTop := by
        exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop
          (by norm_num : (0 : ℝ) < 4)
      have h : Tendsto (fun n : ℕ => r / (4 * (n + 2))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hshift
      simpa using h
    simpa using tendsto_const_nhds.add hn
  have hq_ne (n : ℕ) : q n ≠ r / 2 := by
    dsimp [q]
    have hn : (0 : ℝ) < 4 * (n + 2) := by positivity
    have hne : r / (4 * (n + 2)) ≠ 0 := by positivity
    intro heq
    apply hne
    linarith
  have hfreq : ∃ᶠ w in 𝓝[≠] ((r / 2 : ℝ) : ℂ), complexMGF X μ w = complexMGF Y μ w := by
    have ht : Tendsto (fun n : ℕ => ((q n : ℝ) : ℂ)) atTop (𝓝[≠] ((r / 2 : ℝ) : ℂ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp hq_lim
      · exact Eventually.of_forall fun n => by
          simp only [mem_compl_iff, mem_singleton_iff]
          exact_mod_cast hq_ne n
    apply ht.frequently
    exact Frequently.of_forall fun n => by
      rw [complexMGF_ofReal, complexMGF_ofReal, hL (q n) (hq_mem n)]
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_complexMGF_of_Ioo hintX) (analyticOnNhd_complexMGF_of_Ioo hintY)
    ((convex_Ioo 0 r).linear_preimage reLm).isPreconnected
    (show ((r / 2 : ℝ) : ℂ) ∈ U by simp [U, hr]) hfreq hz

private lemma tendsto_complexMGF_right_boundary {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : Measurable X) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun ω => Real.exp (r * X ω)) μ) (t : ℝ) :
    Tendsto (fun ε : ℝ => complexMGF X μ ((ε : ℂ) + t * I)) (𝓝[>] 0)
      (𝓝 (complexMGF X μ (t * I))) := by
  unfold complexMGF
  apply tendsto_integral_filter_of_dominated_convergence
    (fun ω => 1 + Real.exp (r * X ω))
  · exact Eventually.of_forall fun ε => (by fun_prop : Measurable fun ω : Ω =>
      Complex.exp (((ε : ℂ) + t * I) * (X ω : ℂ))).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r from hr)] with ε hε
    exact Eventually.of_forall fun ω => by
      rw [Complex.norm_exp]
      have hre : (((ε : ℂ) + t * I) * (X ω : ℂ)).re = ε * X ω := by simp [mul_re]
      rw [hre]
      rcases le_or_gt 0 (X ω) with hω | hω
      · have h : Real.exp (ε * X ω) ≤ Real.exp (r * X ω) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hε.2.le hω)
        linarith
      · have h : Real.exp (ε * X ω) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hε.1])
        linarith [Real.exp_pos (r * X ω)]
  · exact (integrable_const 1).add hint
  · exact Eventually.of_forall fun ω => tendsto_nhdsWithin_of_tendsto_nhds (by
      have hc : Continuous fun ε : ℝ =>
          Complex.exp (((ε : ℂ) + t * I) * (X ω : ℂ)) := by fun_prop
      simpa using hc.tendsto 0)

/-- Equal finite exponential moments on a right neighbourhood of zero determine the law. -/
theorem identDistrib_of_mgf_eqOn_Ioo {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r)
    (hX : Measurable X) (hY : Measurable Y)
    (hintX : ∀ q ∈ Ioo (0 : ℝ) r, Integrable (fun ω => Real.exp (q * X ω)) μ)
    (hintY : ∀ q ∈ Ioo (0 : ℝ) r, Integrable (fun ω => Real.exp (q * Y ω)) μ)
    (hL : ∀ q ∈ Ioo (0 : ℝ) r, mgf X μ q = mgf Y μ q) : IdentDistrib X Y μ μ := by
  refine ⟨hX.aemeasurable, hY.aemeasurable, Measure.ext_of_charFun (funext fun t => ?_)⟩
  rw [← complexMGF_mul_I hX.aemeasurable, ← complexMGF_mul_I hY.aemeasurable]
  have hleft := tendsto_complexMGF_right_boundary hX (half_pos hr)
    (hintX (r / 2) ⟨half_pos hr, half_lt_self hr⟩) t
  have hright := tendsto_complexMGF_right_boundary hY (half_pos hr)
    (hintY (r / 2) ⟨half_pos hr, half_lt_self hr⟩) t
  apply tendsto_nhds_unique hleft
  apply Tendsto.congr' _ hright
  filter_upwards [Ioo_mem_nhdsGT (half_pos hr), self_mem_nhdsWithin] with ε hε hε0
  symm
  apply complexMGF_eq_on_halfStrip hr hintX hintY hL
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero]
  exact ⟨hε0, hε.2.trans (half_lt_self hr)⟩

end GrowthFragmentationMartingales.DriverLLN
