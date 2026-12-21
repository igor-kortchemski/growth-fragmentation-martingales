/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StableSurvival
public import GrowthFragmentationMartingales.Proofs.P52.StablePathLaw
public import GrowthFragmentationMartingales.Proofs.L32.CellMarkov

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.StableTrees

namespace GrowthFragmentationMartingales.P52

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'} {X : Ω → Path} {X' : Ω' → Path} {θ ρ C : ℝ}

theorem stableCadlagLaw_eq (hX : IsStableProcess θ ρ C X μ)
    (hX' : IsStableProcess θ ρ C X' μ') :
    μ.map (stableCadlagPath hX) = μ'.map (stableCadlagPath hX') := by
  ext B hB
  obtain ⟨A, hA, rfl⟩ := N6.dloc_le_comap B hB
  rw [Measure.map_apply (measurable_stableCadlagPath hX) hB,
    Measure.map_apply (measurable_stableCadlagPath hX') hB]
  change μ (X ⁻¹' A) = μ' (X' ⁻¹' A)
  rw [← Measure.map_apply (measurable_pi_iff.mpr hX.measurable) hA,
    ← Measure.map_apply (measurable_pi_iff.mpr hX'.measurable) hA, stablePathLaw_eq hX hX']

theorem stable_shift_cadlagLaw (hX : IsStableProcess θ ρ C X μ) (s : ℝ≥0) :
    μ.map (fun ω => DLoc.shift s (stableCadlagPath hX ω)) = μ.map (stableCadlagPath hX) :=
  stableCadlagLaw_eq (stable_shift hX s) hX

@[expose] noncomputable def stableWeight (e x : ℝ) (t : ℝ≥0) (p : DLoc) : ℝ≥0∞ :=
  if 0 < x + runningInfLoc p t then ENNReal.ofReal (((x + p.1 t) / x) ^ e) else 0

theorem measurable_stableWeight (e : ℝ) :
    Measurable (fun p : (ℝ≥0 × ℝ) × DLoc => stableWeight e p.1.2 p.1.1 p.2) := by
  let f (p : (ℝ≥0 × ℝ) × DLoc) : ℝ≥0 × DLoc := (p.1.1, p.2)
  have hf : Measurable f := measurable_fst.fst.prodMk measurable_snd
  have ha : Measurable (fun p : (ℝ≥0 × ℝ) × DLoc => p.1.2 + runningInfLoc p.2 p.1.1) :=
    measurable_fst.snd.add (Measurable.comp (f := f) measurable_runningInfLoc_uncurry hf)
  have hb : Measurable (fun p : (ℝ≥0 × ℝ) × DLoc => p.1.2 + p.2.1 p.1.1) :=
    measurable_fst.snd.add (DLoc.measurable_eval₂.comp (measurable_snd.prodMk measurable_fst.fst))
  unfold stableWeight
  exact Measurable.ite (measurableSet_lt measurable_const ha)
    (((hb.div measurable_fst.snd).pow_const _).ennreal_ofReal) measurable_const

/-- The positive transition of the stable process, weighted by the ratio of
the terminal and initial powers. The weight is zero outside survival. -/
noncomputable def stableWeightedLaw (hX : IsStableProcess θ ρ C X μ)
    (e : ℝ) (t : ℝ≥0) (x : ℝ) : Measure ℝ :=
  (μ.withDensity fun ω => stableWeight e x t (stableCadlagPath hX ω)).map
    (fun ω => x + X ω t)

theorem lintegral_stableWeightedLaw (hX : IsStableProcess θ ρ C X μ)
    (e : ℝ) (t : ℝ≥0) (x : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂stableWeightedLaw hX e t x) =
      ∫⁻ ω, stableWeight e x t (stableCadlagPath hX ω) * f (x + X ω t) ∂μ := by
  have hm : Measurable (fun ω => stableWeight e x t (stableCadlagPath hX ω)) :=
    (measurable_stableWeight e).comp
      ((measurable_const (a := (t, x))).prodMk (measurable_stableCadlagPath hX))
  rw [stableWeightedLaw, lintegral_map hf ((hX.measurable t).const_add x)]
  have htest : Measurable (fun ω => f (x + X ω t)) := hf.comp ((hX.measurable t).const_add x)
  exact lintegral_withDensity_eq_lintegral_mul μ hm htest

theorem measurable_stableWeightedLaw (hX : IsStableProcess θ ρ C X μ) (e : ℝ) :
    Measurable (fun p : ℝ≥0 × ℝ => stableWeightedLaw hX e p.1 p.2) := by
  let := hX.isProbabilityMeasure
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  let f : ℝ → ℝ≥0∞ := B.indicator 1
  have hf : Measurable f := measurable_const.indicator hB
  have hh (t : ℝ≥0) (x : ℝ) : stableWeightedLaw hX e t x B =
      ∫⁻ ω, stableWeight e x t (stableCadlagPath hX ω) * f (x + X ω t) ∂μ := by
    rw [← lintegral_stableWeightedLaw hX e t x hf]
    exact (lintegral_indicator_one hB).symm
  simp_rw [hh]
  let w (p : (ℝ≥0 × ℝ) × Ω) := (p.1, stableCadlagPath hX p.2)
  have hw : Measurable w := measurable_fst.prodMk
    ((measurable_stableCadlagPath hX).comp measurable_snd)
  have hz : Measurable (fun p : (ℝ≥0 × ℝ) × Ω => p.1.2 + X p.2 p.1.1) :=
    measurable_fst.snd.add (DLoc.measurable_eval₂.comp
      (((measurable_stableCadlagPath hX).comp measurable_snd).prodMk measurable_fst.fst))
  exact ((Measurable.comp (f := w) (measurable_stableWeight e) hw).mul (hf.comp hz)).lintegral_prod_right'

theorem stableWeightedLaw_nonpos (hX : IsStableProcess θ ρ C X μ)
    (e : ℝ) (t : ℝ≥0) (x : ℝ) : stableWeightedLaw hX e t x (Iic 0) = 0 := by
  classical
  let f : ℝ → ℝ≥0∞ := (Iic (0 : ℝ)).indicator 1
  have hf : Measurable f := measurable_const.indicator measurableSet_Iic
  rw [← lintegral_indicator_one measurableSet_Iic, lintegral_stableWeightedLaw hX e t x hf]
  dsimp only [f]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [] with ω
  by_cases hw : 0 < x + runningInfLoc (stableCadlagPath hX ω) t
  · have hp := runningInfLoc_le_eval (stableCadlagPath hX ω) t ⟨t, le_rfl⟩
    change runningInfLoc (stableCadlagPath hX ω) t ≤ X ω t at hp
    have hy : x + X ω t ∉ Iic (0 : ℝ) := not_le.mpr (by linarith)
    rw [indicator_of_notMem hy, mul_zero, Pi.zero_apply]
  · rw [stableWeight, ite_eq_right hw, zero_mul, Pi.zero_apply]

/-- A measurable killed stable path weight realizes the exact strict survival event
in the finite-dimensional tests of prop:hyper. -/
theorem integral_stable_survival_eq (hX : IsStableProcess θ ρ C X μ)
    (hθ : 0 < θ) (hC : 0 < C) (hphase : |θ * (1 / 2 - ρ)| < 1 / 2)
    {x : ℝ} (hx : 0 < x) (t : ℝ≥0) (e : ℝ) {k : ℕ} (s : Fin k → ℝ≥0)
    (g : (Fin k → ℝ) → ℝ) :
    (∫ ω, (open Classical in if ∀ u ≤ t, 0 < x + X ω u then
        ((x + X ω t) / x) ^ e * g (fun i => x + X ω (s i)) else 0) ∂μ) =
      ∫ ω, (stableWeight e x t (stableCadlagPath hX ω)).toReal *
        g (fun i => x + X ω (s i)) ∂μ := by
  apply integral_congr_ae
  filter_upwards [ae_stable_survives_iff hX hθ hC hphase hx t] with ω hω
  by_cases ha : 0 < x + runningInfLoc (stableCadlagPath hX ω) t
  · have hp := runningInfLoc_le_eval (stableCadlagPath hX ω) t ⟨t, le_rfl⟩
    change runningInfLoc (stableCadlagPath hX ω) t ≤ X ω t at hp
    have hpos : 0 ≤ (x + X ω t) / x := div_nonneg (by linarith) hx.le
    rw [ite_eq_left (hω.mpr ha), stableWeight, ite_eq_left ha]
    change _ = (ENNReal.ofReal (((x + X ω t) / x) ^ e)).toReal * _
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hpos _)]
  · rw [ite_eq_right (mt hω.mp ha), stableWeight, ite_eq_right ha, ENNReal.toReal_zero, zero_mul]

end GrowthFragmentationMartingales.P52
