/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.OvershootLimit

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

/-- Terminal log height of the cycle sampled by its driver and trigger. -/
@[expose] noncomputable def cycleHeight {Ω : Type*} (y : Ω → Path) (p : Ω × ℝ) : ℝ :=
  y p.1 (upperPassage p.2 (y p.1)).toNNReal

/-- The levels in the half-open interval covered by the cycle. -/
@[expose] def cycleWindow {Ω : Type*} (y : Ω → Path) : Set ((Ω × ℝ) × ℝ) :=
  {p | p.2 ∈ Ico 0 (cycleHeight y p.1)}

/-- Excess above the observation level in a marked cycle. -/
@[expose] noncomputable def cycleExcess {Ω : Type*} (y : Ω → Path) (p : (Ω × ℝ) × ℝ) : ℝ :=
  y p.1.1 (upperPassage p.2 (y p.1.1)).toNNReal - p.2

/-- Equilibrium sampling of a marked cycle and an observation level. The
restriction to its level interval biases the cycle by its height. -/
@[expose] noncomputable def equilibriumCycleLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (y : Ω → Path) : Measure ((Ω × ℝ) × ℝ) :=
  (ENNReal.ofReal (∫ h, h ∂renewalStepLaw μ y))⁻¹ •
    ((μ.prod (expMeasure 1)).prod volume).restrict (cycleWindow y)

/-- The overshoot marginal of equilibrium cycle sampling. -/
@[expose] noncomputable def equilibriumOvershootLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (y : Ω → Path) : Measure ℝ :=
  (equilibriumCycleLaw μ y).map (cycleExcess y)

theorem measurable_cycleHeight {Ω : Type*} [MeasurableSpace Ω] {c : Characteristics}
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) : Measurable (cycleHeight y) :=
  DLoc.measurable_eval₂.comp (((N4.measurable_driverPath hy).comp measurable_fst).prodMk
    (ENNReal.measurable_toNNReal.comp (measurable_upperPassage measurable_snd
      (fun t => (hy.measurable t).comp measurable_fst) fun p => hy.cadlag p.1)))

theorem measurable_cycleExcess {Ω : Type*} [MeasurableSpace Ω] {c : Characteristics}
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) : Measurable (cycleExcess y) := by
  let P := (Ω × ℝ) × ℝ
  have hm : Measurable (fun p : P => N4.driverPath hy p.1.1) :=
    (N4.measurable_driverPath hy).comp (measurable_fst.comp measurable_fst)
  have ht := measurable_upperPassage (measurable_snd (α := Ω × ℝ) (β := ℝ))
    (fun t => (hy.measurable t).comp (measurable_fst.comp measurable_fst))
      (fun p => hy.cadlag p.1.1)
  exact (DLoc.measurable_eval₂.comp (hm.prodMk
    (ENNReal.measurable_toNNReal.comp ht))).sub measurable_snd

theorem measurableSet_cycleWindow {Ω : Type*} [MeasurableSpace Ω] {c : Characteristics}
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) : MeasurableSet (cycleWindow y) :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd ((measurable_cycleHeight hy).comp measurable_fst))

/-- The total mass of the unnormalized marked-level law equals the mean cycle height. -/
theorem measure_cycleWindow {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) :
    ((μ.prod (expMeasure 1)).prod volume) (cycleWindow y) =
      ENNReal.ofReal (∫ h, h ∂renewalStepLaw μ y) := by
  let ρ := μ.prod (expMeasure 1)
  let ν := renewalStepLaw μ y
  obtain ⟨_, hpos, _⟩ := renewalStepLaw_properties hc hs hy hlat
  have hν : 0 ≤ᵐ[ν] (id : ℝ → ℝ) := by
    have hh : ∀ᵐ r ∂ν, 0 < r := hpos
    exact hh.mono fun _ hr => hr.le
  have hint := integrable_renewalStepLaw hc hs hy
  change _ = ENNReal.ofReal (∫ h, id h ∂ν)
  rw [Measure.prod_apply (measurableSet_cycleWindow hy),
    ofReal_integral_eq_lintegral_ofReal hint hν]
  change (∫⁻ p, volume (Prod.mk p ⁻¹' cycleWindow y) ∂ρ) = ∫⁻ h, ENNReal.ofReal h ∂ν
  have he (p : Ω × ℝ) : Prod.mk p ⁻¹' cycleWindow y = Ico 0 (cycleHeight y p) := rfl
  simp_rw [he, Real.volume_Ico, sub_zero]
  have hmap : ν = ρ.map (cycleHeight y) := rfl
  rw [hmap, lintegral_map ENNReal.measurable_ofReal (measurable_cycleHeight hy)]

/-- Equilibrium marked-cycle sampling and its overshoot marginal are probability laws. -/
theorem equilibriumCycleLaw_isProbability {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) :
    IsProbabilityMeasure (equilibriumCycleLaw μ y) ∧
      IsProbabilityMeasure (equilibriumOvershootLaw μ y) := by
  let ν := renewalStepLaw μ y
  obtain ⟨hν, hpos, _⟩ := renewalStepLaw_properties hc hs hy hlat
  let _ : IsProbabilityMeasure ν := hν
  have hp : ∀ᵐ h ∂ν, 0 < h := hpos
  have hm : 0 < ∫ h, h ∂ν := by
    refine (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ hh => hh.le)
      (integrable_renewalStepLaw hc hs hy)).mpr ?_
    have he := (prob_compl_eq_zero_iff measurableSet_Ioi).mp hpos
    have hsub : Ioi (0 : ℝ) ⊆ Function.support id := fun _ hh => ne_of_gt hh
    exact (show 0 < (1 : ℝ≥0∞) by norm_num).trans_le (he ▸ measure_mono hsub)
  have hprob : IsProbabilityMeasure (equilibriumCycleLaw μ y) := by
    constructor
    rw [equilibriumCycleLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      measure_cycleWindow hc hs hy hlat]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top
  exact ⟨hprob, (Measure.isProbabilityMeasure_map_iff
    (measurable_cycleExcess hy).aemeasurable).mpr hprob⟩

/-- The equilibrium overshoot tail is the normalized occupation integral of the
one-cycle excess kernel. -/
theorem equilibriumOvershootLaw_tail {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) (z : ℝ) :
    (equilibriumOvershootLaw μ y).real (Ioi z) =
      (∫ h, h ∂renewalStepLaw μ y)⁻¹ * ∫ r in Ioi 0, overshootTailKernel μ y z r := by
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let ρ := μ.prod (expMeasure 1)
  have hE : MeasurableSet (cycleExcess y ⁻¹' Ioi z) :=
    (measurable_cycleExcess hy) measurableSet_Ioi
  have he : cycleExcess y ⁻¹' Ioi z ∩ cycleWindow y = overshootEvents y z := by
    ext p
    change (z < cycleExcess y p ∧ (0 ≤ p.2 ∧ p.2 < cycleHeight y p.1)) ↔
      (0 ≤ p.2 ∧ p.2 < cycleHeight y p.1 ∧ z < cycleExcess y p)
    tauto
  rw [measureReal_def, equilibriumOvershootLaw, Measure.map_apply (measurable_cycleExcess hy)
    measurableSet_Ioi, equilibriumCycleLaw, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply hE, he, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by
      have hp : ∀ᵐ h ∂renewalStepLaw μ y, 0 < h :=
        (renewalStepLaw_properties hc hs hy hlat).2.1
      exact integral_nonneg_of_ae (hp.mono fun _ hh => hh.le))]
  congr 1
  rw [Measure.prod_apply_symm (measurableSet_overshootEvents hy z)]
  have hm : Measurable (fun r : ℝ => ρ ((fun p => (p, r)) ⁻¹' overshootEvents y z)) :=
    measurable_measure_prodMk_right (measurableSet_overshootEvents hy z)
  rw [← integral_toReal hm.aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
  change (∫ r, overshootTailKernel μ y z r) = _
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [Set.countable_singleton (0 : ℝ) |>.ae_notMem (volume : Measure ℝ)] with r hr
  rcases lt_or_gt_of_ne hr with h | h
  · rw [indicator_of_notMem (s := Ioi (0 : ℝ)) (not_lt_of_ge h.le), overshootTailKernel_neg μ y z h]
  · rw [indicator_of_mem (s := Ioi (0 : ℝ)) h]

end GrowthFragmentationMartingales.N17
