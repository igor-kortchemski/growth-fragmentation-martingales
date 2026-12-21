/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Stable.Subordinator
public import BGW.Probability.LaplaceUniqueness

public section

open MeasureTheory ProbabilityTheory BGW.Probability Complex Filter Set
open scoped Topology

namespace GrowthFragmentationMartingales.N10

-- Analytic continuation on the left half-plane, as in BGW's Laplace uniqueness proof.
private theorem complexMGF_subordinator {ν : Measure ℝ} {β t : ℝ}
    (hL : ∀ s : ℝ, 0 < s →
      Integrable (fun x => Real.exp (-s * x)) ν ∧
        ∫ x, Real.exp (-s * x) ∂ν = Real.exp (-(t * s ^ β)))
    {z : ℂ} (hz : z.re < 0) :
    complexMGF id ν z = cexp (-(t * (-z) ^ (β : ℂ))) := by
  set U : Set ℂ := {z | z.re < 0}
  have hU : IsPreconnected U := (convex_halfSpace_re_lt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ (complexMGF id ν) U := by
    intro w hw
    apply analyticAt_complexMGF
    exact Iio_subset_interior_integrableExpSet_of_laplace (fun s hs => (hL s hs).1) hw
  have hg : AnalyticOnNhd ℂ (fun w : ℂ => cexp (-(t * (-w) ^ (β : ℂ)))) U := by
    intro w hw
    apply AnalyticAt.cexp
    refine (analyticAt_const.mul ?_).neg
    apply AnalyticAt.cpow (analyticAt_id.neg) analyticAt_const
    rw [mem_slitPlane_iff]; left
    have hw' : w.re < 0 := hw
    show 0 < (-w).re
    rw [neg_re]; linarith
  have hmem : (-1 : ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ w in 𝓝[≠] (-1 : ℂ), complexMGF id ν w = cexp (-(t * (-w) ^ (β : ℂ))) := by
    have ht : Tendsto (fun n : ℕ => ((-1 + 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝[≠] (-1 : ℂ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have : Tendsto (fun n : ℕ => (-1 + 1 / ((n : ℝ) + 2) : ℝ)) atTop (𝓝 (-1 + 0)) := by
          apply Tendsto.add tendsto_const_nhds
          apply Tendsto.div_atTop tendsto_const_nhds
          exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        rw [add_zero] at this
        have := (Complex.continuous_ofReal.tendsto _).comp this
        simpa [Function.comp_def] using this
      · refine Eventually.of_forall fun n => ?_
        simp only [mem_compl_iff, mem_singleton_iff]
        intro h
        have h2 : (-1 + 1 / ((n:ℝ) + 2) : ℝ) = -1 := by exact_mod_cast h
        have h3 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
    apply ht.frequently
    refine Frequently.of_forall fun n => ?_
    set s : ℝ := -1 + 1 / ((n : ℝ) + 2)
    have htneg : s < 0 := by
      have : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
      simp only [s]; linarith
    rw [complexMGF_ofReal]
    simp only [mgf, id_eq]
    have h1 := (hL (-s) (by linarith)).2
    simp only [neg_neg] at h1
    rw [h1]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow (by linarith : (0 : ℝ) ≤ -s)]
    push_cast
    rfl
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hf hg hU hmem hfreq hz

/-- Analytic continuation gives the characteristic function of the subordinator marginal. -/
theorem charFun_subordinator {ν : Measure ℝ} [IsProbabilityMeasure ν] {β t : ℝ}
    (hβ : 0 < β) (hL : ∀ s : ℝ, 0 < s →
      Integrable (fun x => Real.exp (-s * x)) ν ∧
        ∫ x, Real.exp (-s * x) ∂ν = Real.exp (-(t * s ^ β))) (u : ℝ) :
    charFun ν u = cexp (-(t * (-(u * I)) ^ (β : ℂ))) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [Complex.zero_cpow (by exact_mod_cast hβ.ne' : (β : ℂ) ≠ 0)]
  rw [← complexMGF_id_mul_I]
  apply tendsto_nhds_unique (tendsto_complexMGF_boundary_of_laplace
    (fun s hs => (hL s hs).1) u)
  have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      complexMGF id ν (-(ε : ℂ) + u * I) =
        cexp (-(t * (-(-(ε : ℂ) + u * I)) ^ (β : ℂ))) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    apply complexMGF_subordinator hL
    simpa using hε
  refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
  have hpow : ContinuousAt (fun z : ℂ => z ^ (β : ℂ)) (-(u * I)) := by
    apply continuousAt_cpow_const
    rw [mem_slitPlane_iff]
    right
    simpa using hu
  have hc : ContinuousAt (fun z : ℂ => cexp (-(t * (-z) ^ (β : ℂ)))) (u * I) :=
    ((hpow.comp continuousAt_neg).const_mul (t : ℂ)).neg.cexp
  have hz : Tendsto (fun ε : ℝ => -(ε : ℂ) + u * I) (𝓝[>] 0) (𝓝 (u * I)) := by
    have hc' : Continuous (fun ε : ℝ => -(ε : ℂ) + u * I) := by fun_prop
    simpa using (hc'.continuousAt (x := 0)).continuousWithinAt.tendsto
  exact hc.tendsto.comp hz

end GrowthFragmentationMartingales.N10
