/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Uniqueness of a finite Laplace measure from a germ for Theorem 5.1 (`thm:kappaphi`). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace GrowthFragmentationMartingales.T51

/-- Finite measures on the line are determined by their Laplace transforms near zero,
when the transforms are finite on that neighborhood. -/
lemma measure_eq_of_mgf_germ {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {δ : ℝ} (hδ : 0 < δ)
    (hμ : Ioo (-δ) δ ⊆ integrableExpSet id μ)
    (hν : Ioo (-δ) δ ⊆ integrableExpSet id ν)
    (heq : EqOn (mgf id μ) (mgf id ν) (Ioo (-δ) δ)) : μ = ν := by
  let S : Set ℂ := Complex.re ⁻¹' Ioo (-δ) δ
  have hS : IsPreconnected S :=
    ((convex_Ioo (-δ) δ).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have h0 : (0 : ℂ) ∈ S := by simpa [S] using (show (0 : ℝ) ∈ Ioo (-δ) δ from ⟨neg_lt_zero.mpr hδ, hδ⟩)
  have han (ρ : Measure ℝ) (hρ : Ioo (-δ) δ ⊆ integrableExpSet id ρ) :
      AnalyticOnNhd ℂ (complexMGF id ρ) S := by
    intro z hz
    exact analyticAt_complexMGF ((interior_maximal hρ isOpen_Ioo) hz)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), complexMGF id μ z = complexMGF id ν z := by
    have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · simpa only [Complex.ofReal_zero] using
          (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
            (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simpa using hx
    apply Frequently.filter_mono ?_ ht
    rw [frequently_map]
    apply Eventually.frequently
    have hmem : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ Ioo (-δ) δ :=
      isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩
    filter_upwards [hmem.filter_mono nhdsWithin_le_nhds] with x hx
    simp only [complexMGF_ofReal]
    exact congrArg Complex.ofReal (heq hx)
  have h := (han μ hμ).eqOn_of_preconnected_of_frequently_eq (han ν hν) hS h0 hfreq
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  apply h
  simpa [S, Complex.mul_re] using (show (0 : ℝ) ∈ Ioo (-δ) δ from ⟨neg_lt_zero.mpr hδ, hδ⟩)

end GrowthFragmentationMartingales.T51
