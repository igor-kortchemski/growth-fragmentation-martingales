/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section5
public import BGW.Probability.Levy.CadlagLaw
public import BGW.Probability.Levy.Convolution
public import Mathlib.MeasureTheory.Measure.LevyConvergence

public section

open MeasureTheory ProbabilityTheory BGW.Probability.Levy BGW.Skorokhod
open scoped NNReal ProbabilityTheory

namespace GrowthFragmentationMartingales.N10

/-- A convolution semigroup with the prescribed characteristic exponent realizes the stable
process on local càdlàg paths, centered at their initial value. -/
theorem stableProcess_of_semigroup {θ ρ C : ℝ} (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (hsemigroup : IsContinuousConvolutionSemigroup ν)
    (hν : ∀ t : ℝ≥0, ∀ l : ℝ, charFun (ν t : Measure ℝ) l =
      Complex.exp (-(((t : ℝ) * C * |l| ^ θ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi * θ * (1 / 2 - ρ) * SignType.sign l)))) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : Ω → Path),
      IsStableProcess θ ρ C X μ := by
  obtain ⟨hzero, hadd, hcont⟩ := hsemigroup
  obtain ⟨μ, _, hind, hinc⟩ := exists_cadlag_convolution_law ν hzero hadd hcont
  let X (p : DLoc) (t : ℝ≥0) := p.1 t - p.1 0
  have hm (t : ℝ≥0) : Measurable (fun p : DLoc => p.1 t) := DLoc.measurable_eval t
  refine ⟨DLoc, inferInstance, (μ : Measure DLoc), X,
    ⟨inferInstance, fun t => (hm t).sub (hm 0), fun p => p.2.sub IsCadlag.const,
      fun p => sub_self (p.1 0), ?_, ?_⟩⟩
  · intro n t ht
    simpa only [X, sub_sub_sub_cancel_right] using hind n t ht
  · intro s t hst l
    let Δ (p : DLoc) := p.1 t - p.1 s
    have hΔ : Measurable Δ := (hm t).sub (hm s)
    have hf : Measurable (fun y : ℝ => Complex.exp (Complex.I * l * y)) := by fun_prop
    have hmap := integral_map (μ := (μ : Measure DLoc)) hΔ.aemeasurable
      hf.aestronglyMeasurable
    simp only [← Complex.ofReal_sub]
    simp only [X, sub_sub_sub_cancel_right]
    change (∫ p, Complex.exp (Complex.I * l * Δ p) ∂(μ : Measure DLoc)) = _
    rw [← hmap, show (μ : Measure DLoc).map Δ = (ν (t - s) : Measure ℝ) from hinc s t hst]
    have hchar : (∫ y, Complex.exp (Complex.I * l * y) ∂(ν (t - s) : Measure ℝ)) =
        charFun (ν (t - s) : Measure ℝ) l := by
      rw [charFun_apply_real]
      congr 1
      funext y
      congr 1
      ring
    rw [hchar, hν, NNReal.coe_sub hst]

/-- A family with exponential characteristic functions and a common exponent forms a
continuous convolution semigroup. -/
theorem semigroup_of_charFun (ν : ℝ≥0 → ProbabilityMeasure ℝ) (ψ : ℝ → ℂ)
    (hν : ∀ t u, charFun (ν t : Measure ℝ) u = Complex.exp ((t : ℝ) * ψ u)) :
    IsContinuousConvolutionSemigroup ν := by
  refine ⟨?_, ?_, ?_⟩
  · apply Measure.ext_of_charFun
    funext u
    simp [hν]
  · intro s t
    apply Measure.ext_of_charFun
    funext u
    rw [charFun_conv, hν, hν, hν, ← Complex.exp_add]
    push_cast
    ring_nf
  · apply continuous_iff_seqContinuous.mpr
    intro x seq hseq
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro u
    simp only [Function.comp_apply, hν]
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp NNReal.continuous_coe).mul
        continuous_const)).continuousAt.tendsto.comp hseq

/-- A valid triple suffices if its exponent has the stable form. -/
theorem stableProcess_of_triple {θ ρ C : ℝ} (triple : RealLevyTriple)
    (hvalid : IsValidRealLevyTriple triple)
    (hexp : ∀ l : ℝ, levyExponent triple l =
      -((C * |l| ^ θ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi * θ * (1 / 2 - ρ) * SignType.sign l))) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : Ω → Path),
      IsStableProcess θ ρ C X μ := by
  obtain ⟨ν, hsemigroup, hν⟩ := exists_levy_convolution_semigroup triple hvalid
  apply stableProcess_of_semigroup ν hsemigroup
  intro t l
  rw [hν, hexp]
  push_cast
  ring_nf

end GrowthFragmentationMartingales.N10
