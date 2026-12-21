/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.LiveHistory
public import GrowthFragmentationMartingales.Proofs.P52.ClockCanonical

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.StableTrees BGW.Skorokhod

namespace GrowthFragmentationMartingales.P52

variable {Ω Ω₀ Ω₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
  {μ : Measure Ω} {ν₀ : Measure Ω₀} {ν₁ : Measure Ω₁} {X : Ω → Path} {θ ρ C : ℝ}
  {c₀ c₁ : Characteristics} {ξ : Ω₀ → Path} {η : Ω₁ → Path} {ζ₀ : Ω₀ → ℝ≥0∞}
  {ζ₁ : Ω₁ → ℝ≥0∞}

/-- Once the unweighted live transition rows are identified, the Esscher change at the
Lamperti clock gives the full survival-weighted finite-dimensional law. -/
theorem isHTransform_of_unweighted_rows (hX : IsStableProcess θ ρ C X μ)
    (hθ : 0 < θ) (hC : 0 < C) (hphase : |θ * (1 / 2 - ρ)| < 1 / 2)
    (hξ : IsDriver c₀ ξ ζ₀ ν₀) (hη : IsDriver c₁ η ζ₁ ν₁)
    (hrows : ∀ t y, 0 < y → stableWeightedLaw hX 0 t y = N14.liveLaw (-θ) ν₀ ξ ζ₀ t y)
    {F : ℝ → ℝ} {e R : ℝ} (hR : 0 < R) (heR : e < R)
    (hΨ₀ : ∀ q ≥ 0, q < R → c₀.Psi q = (F q : EReal))
    (hΨ₁ : ∀ q ≥ 0, e + q < R → c₁.Psi q = (F (e + q) : EReal))
    {x : ℝ} (hx : 0 < x) :
    IsHTransform e x X μ (fun w => cellProcess (-θ) x (η w) (ζ₁ w)) ν₁ := by
  classical
  intro t k s hs g hg _
  let Y₀ (w : Ω₀) := cellProcess (-θ) x (ξ w) (ζ₀ w)
  let Y₁ (w : Ω₁) := cellProcess (-θ) x (η w) (ζ₁ w)
  let E₁ := {w | 0 < Y₁ w t}
  let Z (w : Ω) (r : Iic t) := x + X w r
  let P (w : Ω₁) (r : Iic t) := Y₁ w r
  let v : Iic t := ⟨t, le_rfl⟩
  let W (p : Iic t → ℝ) :=
    if 0 < p v then ENNReal.ofReal ((p v / x) ^ e) else 1
  let G (p : Iic t → ℝ) : ℝ := g (fun i => p ⟨s i, hs i⟩)
  have hmP : Measurable P := measurable_pi_iff.mpr fun _ =>
    N6.measurable_cellProcess_eval measurable_const (N4.measurable_driverPath hη)
      hη.measurable_lifetime measurable_const (-θ)
  have hmZ : Measurable Z := measurable_pi_iff.mpr fun r => (hX.measurable r).const_add x
  have hmE : MeasurableSet E₁ := measurableSet_lt measurable_const
    ((measurable_pi_apply v).comp hmP)
  have hmG : Measurable G := hg.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (⟨s i, hs i⟩ : Iic t))
  have hmv : Measurable (fun p : Iic t → ℝ => p v) := measurable_pi_apply v
  have hmW : Measurable W :=
    Measurable.ite (measurableSet_lt measurable_const hmv)
      ((hmv.div_const x).pow_const e).ennreal_ofReal measurable_const
  have hWfinite (p : Iic t → ℝ) : W p < ⊤ := by
    unfold W
    split
    · exact ENNReal.ofReal_lt_top
    · exact ENNReal.one_lt_top
  have hΨ₀' (q : ℝ) (hq : 0 ≤ q) (hqr : 0 + q < R) : c₀.Psi q = (F (0 + q) : EReal) := by
    simpa only [zero_add] using hΨ₀ q hq (by simpa only [zero_add] using hqr)
  have hclock := map_cellPast_esscher_of_psi_any_spaces hR heR hΨ₀' hΨ₁ hξ hη (α := -θ) hx t
  dsimp only at hclock
  rw [← map_cellPast_eq_unkilled_on_live hξ (α := -θ) hx t,
    ← map_cellPast_eq_unkilled_on_live hη (α := -θ) hx t,
    ← map_stableKilledPast_eq_cellPast hX hξ hrows hx t, sub_zero] at hclock
  have hclock' : ((μ.restrict (stableAlive hX x t)).map Z).withDensity W =
      (ν₁.restrict E₁).map P := hclock
  have htest (w : Ω₁) :
      (if 0 < Y₁ w t then g (fun i => Y₁ w (s i)) else 0) = E₁.indicator (G ∘ P) w := rfl
  change (∫ w, (if 0 < Y₁ w t then g (fun i => Y₁ w (s i)) else 0) ∂ν₁) = _
  simp_rw [htest]
  rw [integral_indicator hmE]
  change (∫ w in E₁, G (P w) ∂ν₁) = _
  rw [← integral_map hmP.aemeasurable hmG.aestronglyMeasurable, ← hclock',
    integral_withDensity_eq_integral_toReal_smul hmW (ae_of_all _ hWfinite)]
  have hmWG : Measurable (fun p => (W p).toReal • G p) := hmW.ennreal_toReal.smul hmG
  rw [integral_map hmZ.aemeasurable hmWG.aestronglyMeasurable,
    integral_stable_survival_eq hX hθ hC hphase hx t e s g,
    ← integral_indicator (measurableSet_stableAlive hX x t)]
  apply integral_congr_ae
  filter_upwards [] with ω
  by_cases hw : ω ∈ stableAlive hX x t
  · have hp := stableAlive_size_pos hX hw
    have hω : 0 < x + runningInfLoc (stableCadlagPath hX ω) t := hw
    rw [indicator_of_mem hw, smul_eq_mul, stableWeight, ite_eq_left hω]
    change (W (Z ω)).toReal * G (Z ω) = _
    have hp' : 0 < Z ω v := hp
    rw [show W (Z ω) = ENNReal.ofReal (((x + X ω t) / x) ^ e) by exact ite_eq_left hp']
    rfl
  · have hω : ¬ 0 < x + runningInfLoc (stableCadlagPath hX ω) t := hw
    rw [indicator_of_notMem hw, stableWeight, ite_eq_right hω, ENNReal.toReal_zero, zero_mul]

end GrowthFragmentationMartingales.P52
