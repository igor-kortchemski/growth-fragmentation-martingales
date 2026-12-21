/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StableTriple
public import GrowthFragmentationMartingales.Proofs.Stable.Realization
public import BGW.Probability.Levy.FellerCore

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ZeroAtInfty
open BGW.Probability.Levy BGW.Probability.Feller

namespace GrowthFragmentationMartingales.P52

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Path} {θ ρ C : ℝ}

/-- The marginal laws of the given stable process realize any valid triple
with its stated stable characteristic exponent. -/
theorem exists_stable_feller_generator (hX : IsStableProcess θ ρ C X μ)
    (data : RealLevyTriple) (hd : IsValidRealLevyTriple data)
    (hψ : ∀ u : ℝ, levyExponent data u = -((C * |u| ^ θ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (Real.pi * θ * (1 / 2 - ρ) * SignType.sign u))) :
    ∃ (S : C0FellerSemigroup ℝ) (A : C₀(ℝ, ℝ) → C₀(ℝ, ℝ)),
      (∀ t f x, S.op t f x = ∫ ω, f (x + X ω t) ∂μ) ∧ IsGeneratorCoreOn S A levyCore ∧
        ∀ f, f ∈ levyCore → ∀ x, A f x = levyGenerator data f x := by
  let := hX.isProbabilityMeasure
  let Q (t : ℝ≥0) : ProbabilityMeasure ℝ :=
    ⟨μ.map (fun ω => X ω t), (Measure.isProbabilityMeasure_map_iff (hX.measurable t).aemeasurable).2 inferInstance⟩
  have hQ : HasLevyExponent data Q := by
    intro t u
    change charFun (μ.map (fun ω => X ω t)) u = _
    rw [charFun_apply_real, integral_map (hX.measurable t).aemeasurable (by fun_prop), hψ]
    have h := hX.charFun 0 t zero_le u
    simp only [hX.zero, sub_zero, NNReal.coe_zero, Complex.ofReal_zero] at h
    convert h using 1
    · apply integral_congr_ae
      exact ae_of_all _ fun ω => congrArg Complex.exp (by ring)
    · congr 1
      push_cast
      ring
  obtain ⟨S, A, p, P, _, hS, hcore, hA, _⟩ :=
    exists_levyFellerCore data hd Q (N10.semigroup_of_charFun Q (levyExponent data) hQ) hQ
  refine ⟨S, A, ?_, hcore, hA⟩
  intro t f x
  rw [hS]
  exact integral_map (hX.measurable t).aemeasurable
    (f.continuous.comp (continuous_id.const_add x)).aestronglyMeasurable

/-- On the supercritical range, the smooth Feller generator of the actual unit stable law
is the compensated two-sided stable jump generator, including the spectrally negative case. -/
theorem exists_stable_feller_generator_supercritical
    (hθ : 1 < θ) (hθ₂ : θ < 2) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (hg : θ - h ∈ Icc (0 : ℝ) 1)
    (hX : IsStableProcess θ ((θ - h) / θ) 1 X μ) :
    ∃ (S : C0FellerSemigroup ℝ) (A : C₀(ℝ, ℝ) → C₀(ℝ, ℝ)),
      (∀ t f x, S.op t f x = ∫ ω, f (x + X ω t) ∂μ) ∧ IsGeneratorCoreOn S A levyCore ∧
        ∀ f, f ∈ levyCore → ∀ x, A f x = levyGenerator (stableTripleSupercritical θ h) f x :=
  exists_stable_feller_generator hX _ (isValid_stableTripleSupercritical hθ hθ₂)
    (fun u => by rw [levyExponent_stableTripleSupercritical hθ hθ₂ hh hg, one_mul]; push_cast; rfl)

end GrowthFragmentationMartingales.P52
