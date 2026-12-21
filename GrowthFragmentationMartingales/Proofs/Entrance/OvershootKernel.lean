/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.HeightMoment

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

/-- Pairs of a cycle sample and a level for which the within-cycle excess exceeds `z`. -/
@[expose] def overshootEvents {Ω : Type*} (y : Ω → Path) (z : ℝ) : Set ((Ω × ℝ) × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 < y p.1.1 (upperPassage p.1.2 (y p.1.1)).toNNReal ∧
    z < y p.1.1 (upperPassage p.2 (y p.1.1)).toNNReal - p.2}

/-- The probability that the observed cycle contains level `r` and that the
within-cycle crossing of `r` has excess greater than `z`. -/
@[expose] noncomputable def overshootTailKernel {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (y : Ω → Path) (z r : ℝ) : ℝ :=
  (μ.prod (expMeasure 1)).real ((fun p => (p, r)) ⁻¹' overshootEvents y z)

@[simp] theorem overshootTailKernel_neg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (y : Ω → Path) (z : ℝ) {r : ℝ} (hr : r < 0) :
    overshootTailKernel μ y z r = 0 := by
  simp [overshootTailKernel, overshootEvents, not_le_of_gt hr]

theorem measurableSet_overshootEvents {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (z : ℝ) : MeasurableSet (overshootEvents y z) := by
  let P := (Ω × ℝ) × ℝ
  have hY : Measurable (fun p : P => N4.driverPath hy p.1.1) :=
    (N4.measurable_driverPath hy).comp (measurable_fst.comp measurable_fst)
  have he (f : P → ℝ) (hf : Measurable f) :
      Measurable fun p : P => y p.1.1 (upperPassage (f p) (y p.1.1)).toNNReal :=
    DLoc.measurable_eval₂.comp (hY.prodMk
      (ENNReal.measurable_toNNReal.comp (measurable_upperPassage hf
        (fun t => (hy.measurable t).comp (measurable_fst.comp measurable_fst))
          fun p => hy.cadlag p.1.1)))
  exact (measurableSet_le measurable_const measurable_snd).inter
    ((measurableSet_lt measurable_snd (he _ (measurable_snd.comp measurable_fst))).inter
      (measurableSet_lt measurable_const ((he _ measurable_snd).sub measurable_snd)))

theorem measurable_overshootTailKernel {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (z : ℝ) : Measurable (overshootTailKernel μ y z) := by
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  exact (measurable_measure_prodMk_right (μ := μ.prod (expMeasure 1))
    (measurableSet_overshootEvents hy z)).ennreal_toReal

/-- The probability of a crossing within one cycle is bounded by the probability
that the terminal height of that cycle exceeds the level. -/
theorem overshootTailKernel_le_heightTail {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (z r : ℝ) :
    overshootTailKernel μ y z r ≤ (renewalStepLaw μ y).real (Ioi r) := by
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let H (p : Ω × ℝ) := y p.1 (upperPassage p.2 (y p.1)).toNNReal
  have hm : Measurable H := DLoc.measurable_eval₂.comp
    (((N4.measurable_driverPath hy).comp measurable_fst).prodMk
      (ENNReal.measurable_toNNReal.comp (measurable_upperPassage measurable_snd
        (fun t => (hy.measurable t).comp measurable_fst) fun p => hy.cadlag p.1)))
  rw [renewalStepLaw, measureReal_def, Measure.map_apply hm measurableSet_Ioi]
  change ((μ.prod (expMeasure 1)) _).toReal ≤ _
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
  exact measure_mono fun p (hp : 0 ≤ r ∧ r < H p ∧ _) => hp.2.1

/-- The overshoot tail kernel has an integrable decreasing envelope on the
positive half-line. -/
theorem integrableOn_overshootTailKernel {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) (z : ℝ) :
    IntegrableOn (overshootTailKernel μ y z) (Ioi 0) := by
  let ν := renewalStepLaw μ y
  obtain ⟨_, hpos, _⟩ := renewalStepLaw_properties hc hs hy hlat
  have hint : Integrable id ν := integrable_renewalStepLaw hc hs hy
  have hp : (0 : ℝ → ℝ) ≤ᵐ[ν] id := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hpos] with r hr
    exact (show 0 < r by simpa using hr).le
  have htm : Measurable (fun r : ℝ => ν (Ioi r)) :=
    (show Antitone (fun r : ℝ => ν (Ioi r)) from
      fun _ _ hab => measure_mono (Ioi_subset_Ioi hab)).measurable
  have htail : (∫⁻ r in Ioi (0 : ℝ), ν (Ioi r)) < ⊤ := by
    change (∫⁻ r in Ioi (0 : ℝ), ν {a | r < id a}) < ⊤
    rw [← lintegral_eq_lintegral_meas_lt ν hp hint.aemeasurable]
    exact (hasFiniteIntegral_iff_ofReal hp).mp hint.hasFiniteIntegral
  have hdom := integrable_toReal_of_lintegral_ne_top htm.aemeasurable htail.ne
  refine hdom.mono' (measurable_overshootTailKernel hy z).aestronglyMeasurable ?_
  exact ae_of_all _ fun r => by
    have hn : 0 ≤ overshootTailKernel μ y z r := ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact overshootTailKernel_le_heightTail hy z r

/-- The mean height and non-lattice property supply the renewal theorem for
any directly Riemann-integrable kernel supported on the nonnegative half-line. -/
theorem keyRenewal_entranceStep {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ)
    (f : ℝ → ℝ) (hfm : Measurable f) (hnonneg : ∀ r, 0 ≤ f r)
    (hneg : ∀ r < 0, f r = 0) (hdri : BGW.Probability.DirectlyRiemannIntegrable f) :
    Tendsto (fun t => ∫ u, f (t - u) ∂BGW.Probability.renewalMeasure (renewalStepLaw μ y))
      atTop (𝓝 ((∫ u, u ∂renewalStepLaw μ y)⁻¹ * ∫ r in Ioi 0, f r)) := by
  let ν := renewalStepLaw μ y
  obtain ⟨hprob, hpos, hnlat⟩ := renewalStepLaw_properties hc hs hy hlat
  let _ : IsProbabilityMeasure ν := hprob
  have hint : Integrable id ν := integrable_renewalStepLaw hc hs hy
  have hp : ∀ᵐ r ∂ν, 0 < r := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hpos] with r hr
    simpa using hr
  have hm : 0 < ∫ u, u ∂ν := by
    refine (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ hr => hr.le) hint).mpr ?_
    have hmass := (prob_compl_eq_zero_iff measurableSet_Ioi).mp hpos
    have hh : Ioi (0 : ℝ) ⊆ Function.support id := fun _ hr => ne_of_gt hr
    exact (show 0 < (1 : ℝ≥0∞) by norm_num).trans_le (hmass ▸ measure_mono hh)
  exact BGW.Probability.keyRenewal ν hpos hnlat hint hm f hfm hnonneg hneg hdri

/-- The renewal convolution of the overshoot tail has the equilibrium limit once
the kernel's direct Riemann integrability has been established. -/
theorem keyRenewal_overshootTailKernel {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) (z : ℝ)
    (hdri : BGW.Probability.DirectlyRiemannIntegrable (overshootTailKernel μ y z)) :
    Tendsto (fun t => ∫ u, overshootTailKernel μ y z (t - u)
      ∂BGW.Probability.renewalMeasure (renewalStepLaw μ y)) atTop
      (𝓝 ((∫ u, u ∂renewalStepLaw μ y)⁻¹ * ∫ r in Ioi 0, overshootTailKernel μ y z r)) :=
  keyRenewal_entranceStep hc hs hy hlat _ (measurable_overshootTailKernel hy z)
    (fun _ => ENNReal.toReal_nonneg) (fun _ hr => overshootTailKernel_neg μ y z hr) hdri

end GrowthFragmentationMartingales.N17
