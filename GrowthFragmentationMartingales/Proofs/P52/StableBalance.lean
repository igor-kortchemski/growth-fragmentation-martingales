/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StableScaledPower
public import GrowthFragmentationMartingales.Proofs.P52.StableOnePower
public import GrowthFragmentationMartingales.Proofs.P52.StableDensityFourier
public import GrowthFragmentationMartingales.Proofs.P52.StableFourierSubcritical
public import GrowthFragmentationMartingales.Proofs.P52.StablePowerPassage
public import GrowthFragmentationMartingales.Proofs.P52.StableOccupationBridge
public import GrowthFragmentationMartingales.Proofs.P52.StableFeller

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ZeroAtInfty
open BGW.Probability.Levy BGW.Probability.Feller

namespace GrowthFragmentationMartingales.P52

/-- The normalized Fourier symbol identifies the Feller core of the actual stable
process. The power generator limit then gives the stopped balance. -/
theorem stable_stopped_power_of_symbol {γ h : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1)
    (hh : h ∈ Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Path}
    (hX : IsStableProcess (γ + h) (γ / (γ + h)) 1 X μ)
    (hψ : ∀ u : ℝ, levyExponent (stableDensityTriple (γ + h) h) u =
      -((|u| ^ (γ + h) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi * (γ + h) * (1 / 2 - γ / (γ + h)) * SignType.sign u))) :
    HasStableStoppedPowerBalance hX := by
  unfold HasStableStoppedPowerBalance
  intro q hq T
  have hθ : 0 < γ + h := add_pos hγ.1 hh.1
  have hθ₂ : γ + h < 2 := by linarith [hγ.2, hh.2]
  have hg : γ + h - h ∈ Icc (0 : ℝ) 1 := by
    simpa only [add_sub_cancel_right] using ⟨hγ.1.le, hγ.2⟩
  have hh' : h ∈ Icc (0 : ℝ) 1 := ⟨hh.1.le, hh.2.le⟩
  have hphase : |(γ + h) * (1 / 2 - γ / (γ + h))| < 1 / 2 := by
    rw [show (γ + h) * (1 / 2 - γ / (γ + h)) = (h - γ) / 2 by
      field_simp [hθ.ne']; ring]
    exact abs_lt.mpr ⟨by linarith [hγ.2, hh.1], by linarith [hγ.1, hh.2]⟩
  obtain ⟨S, A, hS, hA, hgen⟩ :=
    exists_stable_feller_generator hX (stableDensityTriple (γ + h) h)
      (isValid_stableDensityTriple hθ hθ₂) (fun u => by
        rw [one_mul]
        push_cast
        exact hψ u)
  have he (n : ℕ) (x : ℝ) :
      A (stablePowerTest q n) x = levyGenerator (stableDensityTriple (γ + h) h) (stablePowerTest q n) x :=
    hgen _ (stablePowerTest_mem_core q n) x
  have hq' : q ∈ Ioo (0 : ℝ) 1 := ⟨hq.1, hq.2.trans hh.2⟩
  have hqθ : q < γ + h := by linarith [hq.2, hγ.1]
  obtain ⟨hlim, hb⟩ := stablePowerTest_generator_limit (stableDensityTriple (γ + h) h)
    (isValid_stableDensityTriple hθ hθ₂)
    rfl hq' (fun _ hd => integrable_stableDensityMeasure_tail hθ hqθ hd)
  apply stable_power_balance_of_generator_limit hX zero_lt_one hphase S hS A hA hq.1 hqθ
    (neg_pos.mpr (stableKilledExponent_neg hγ.1 hh.2 hq)) _ _ T
  · intro x hx
    simp_rw [he]
    have hpower :
        (stableDensityTriple (γ + h) h).b * (q * x ^ (q - 1)) +
          (∫ y, compensatedKilledPower q x y ∂(stableDensityTriple (γ + h) h).Pi) =
            stableKilledExponent (γ + h) h q * x ^ (q - (γ + h)) := by
      by_cases hθ₁ : γ + h = 1
      · rw [hθ₁]
        exact stableDensity_power_generator_one hh' hq' hx
      · exact stableDensity_power_generator_ne_one hθ hθ₂ hθ₁ hh' hg hq' hqθ hx
    simpa only [hpower, neg_neg] using hlim x hx
  · simpa only [he] using hb

/-- The actual unit-scale stable process satisfies the stopped balance, including
the index-one and spectrally negative cases. -/
theorem stable_stopped_power {γ h : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1)
    (hh : h ∈ Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Path}
    (hX : IsStableProcess (γ + h) (γ / (γ + h)) 1 X μ) :
    HasStableStoppedPowerBalance hX := by
  apply stable_stopped_power_of_symbol hγ hh hX
  intro u
  have hh' : h ∈ Icc (0 : ℝ) 1 := ⟨hh.1.le, hh.2.le⟩
  have hg : γ + h - h ∈ Icc (0 : ℝ) 1 := by
    simpa only [add_sub_cancel_right] using (show γ ∈ Icc (0 : ℝ) 1 from ⟨hγ.1.le, hγ.2⟩)
  have hθ₂ : γ + h < 2 := by linarith [hγ.2, hh.2]
  have hs : levyExponent (stableDensityTriple (γ + h) h) u =
      -((|u| ^ (γ + h) : ℝ) : ℂ) * Complex.exp (Complex.I *
        (Real.pi * (γ + h) * (1 / 2 - ((γ + h) - h) / (γ + h)) * SignType.sign u)) := by
    rcases lt_trichotomy (γ + h) 1 with hlt | heq | hgt
    · simpa only [Complex.ofReal_add] using
        levyExponent_stableDensityTriple_subcritical ⟨add_pos hγ.1 hh.1, hlt⟩ hh' hg u
    · have hθc : (γ : ℂ) + h = 1 := by exact_mod_cast heq
      rw [heq, hθc, levyExponent_stableDensityTriple_one hh]
    · rw [stableDensityTriple_eq_supercritical hgt hθ₂ hh' hg,
        levyExponent_stableTripleSupercritical hgt hθ₂ hh' hg, Complex.ofReal_add]
  rw [hs, add_sub_cancel_right]

end GrowthFragmentationMartingales.P52
