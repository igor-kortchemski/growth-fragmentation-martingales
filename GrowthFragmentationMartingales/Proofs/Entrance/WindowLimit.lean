/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.Equilibrium
public import GrowthFragmentationMartingales.Proofs.Entrance.WindowRenewal

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open BGW.Probability (renewalMeasure)

namespace GrowthFragmentationMartingales.N17

/-- The equilibrium-cycle law integrates a bounded marked test by normalized
occupation in the age variable. -/
theorem integral_equilibriumCycleLaw_eq_ageKernel {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ)
    {F : (Ω × ℝ) × ℝ → ℝ} (hF : Measurable F) {C : ℝ}
    (hbound : ∀ p, |F p| ≤ C) :
    (∫ p, F p ∂equilibriumCycleLaw μ y) =
      (∫ h, h ∂renewalStepLaw μ y)⁻¹ *
        ∫ r in Ioi 0, cycleAgeKernel (μ.prod (expMeasure 1)) (cycleHeight y) F r := by
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let ρ := μ.prod (expMeasure 1)
  let W := cycleWindow y
  let m := ∫ h, h ∂renewalStepLaw μ y
  have hW := measurableSet_cycleWindow hy
  have hm : 0 ≤ m := by
    have hp : ∀ᵐ h ∂renewalStepLaw μ y, 0 < h :=
      (renewalStepLaw_properties hc hs hy hlat).2.1
    exact integral_nonneg_of_ae (hp.mono fun _ hh => hh.le)
  have hfin : IsFiniteMeasure ((ρ.prod volume).restrict W) := by
    constructor
    rw [Measure.restrict_apply_univ, measure_cycleWindow hc hs hy hlat]
    exact ENNReal.ofReal_lt_top
  have hI : IntegrableOn F W (ρ.prod volume) :=
    (integrable_const C).mono' hF.aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hbound p)
  have hI' : Integrable (W.indicator F) (ρ.prod volume) := (integrable_indicator_iff hW).2 hI
  rw [equilibriumCycleLaw, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hm, smul_eq_mul, ← integral_indicator hW, integral_prod_symm _ hI']
  congr 1
  have he (r : ℝ) : (∫ p, W.indicator F (p, r) ∂ρ) = cycleAgeKernel ρ (cycleHeight y) F r := by
    apply integral_congr_ae
    apply ae_of_all
    intro p
    change W.indicator F (p, r) = (if 0 ≤ r ∧ r < cycleHeight y p then F (p, r) else 0)
    have H : (p, r) ∈ W ↔ 0 ≤ r ∧ r < cycleHeight y p := Iff.rfl
    by_cases hr : 0 ≤ r ∧ r < cycleHeight y p
    · rw [indicator_of_mem (H.mpr hr)]
      exact (ite_eq_left hr).symm
    · rw [indicator_of_notMem (fun hp => hr (H.mp hp))]
      exact (ite_eq_right hr).symm
  simp_rw [he]
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [(countable_singleton (0 : ℝ)).ae_notMem (volume : Measure ℝ)] with r hr
  rcases lt_or_gt_of_ne hr with h | h
  · rw [indicator_of_notMem (s := Ioi (0 : ℝ)) (not_lt_of_ge h.le)]
    simp [cycleAgeKernel, not_le_of_gt h]
  · rw [indicator_of_mem (s := Ioi (0 : ℝ)) h]

/-- At each fixed window length the renewal expression converges to the
joint expectation under earlier marks and the equilibrium-cycle law. -/
theorem tendsto_cycleWindow_equilibriumCycleLaw {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ)
    {Q : Type*} [MeasurableSpace Q] (σ : Measure Q) [IsFiniteMeasure σ]
    {d : Q → ℝ} (hd : Measurable d)
    {F : Q × ((Ω × ℝ) × ℝ) → ℝ} (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ p, F p ∈ Icc 0 C)
    (hreg : ∀ᵐ q ∂σ, ∀ x : ℝ, ∀ᵐ a ∂μ.prod (expMeasure 1),
      (∃ L, Tendsto (fun r => F (q, (a, r))) (𝓝[<] x) (𝓝 L)) ∧
        ∃ R, Tendsto (fun r => F (q, (a, r))) (𝓝[>] x) (𝓝 R)) :
    let k (q : Q) := cycleAgeKernel (μ.prod (expMeasure 1)) (cycleHeight y) (fun p => F (q, p))
    Tendsto (fun t => ∫ q, (∫ u, k q (t - d q - u) ∂renewalMeasure (renewalStepLaw μ y)) ∂σ)
      atTop (𝓝 (∫ q, (∫ p, F (q, p) ∂equilibriumCycleLaw μ y) ∂σ)) := by
  dsimp only
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let ν := renewalStepLaw μ y
  obtain ⟨hν, hpos, hnlat⟩ := renewalStepLaw_properties hc hs hy hlat
  let _ : IsProbabilityMeasure ν := hν
  have hint := integrable_renewalStepLaw hc hs hy
  have hp : ∀ᵐ h ∂ν, 0 < h := hpos
  have hm : 0 < ∫ h, h ∂ν := by
    refine (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ hh => hh.le) hint).mpr ?_
    have he := (prob_compl_eq_zero_iff measurableSet_Ioi).mp hpos
    have hsub : Ioi (0 : ℝ) ⊆ Function.support id := fun _ hh => ne_of_gt hh
    exact (show 0 < (1 : ℝ≥0∞) by norm_num).trans_le (he ▸ measure_mono hsub)
  have ht := tendsto_cycleWindow_renewalMeasure (μ.prod (expMeasure 1)) σ
    (measurable_cycleHeight hy) hd hF hC hbound hreg hpos hnlat hint hm
  have hE (q : Q) : (∫ p, F (q, p) ∂equilibriumCycleLaw μ y) =
      (∫ h, h ∂ν)⁻¹ * (∫ r in Ioi 0,
        cycleAgeKernel (μ.prod (expMeasure 1)) (cycleHeight y) (fun p => F (q, p)) r) :=
    integral_equilibriumCycleLaw_eq_ageKernel hc hs hy hlat
      (F := fun p => F (q, p)) (hF.comp measurable_prodMk_left)
      (fun p => by rw [abs_of_nonneg (hbound (q, p)).1]; exact (hbound (q, p)).2)
  simp_rw [hE]
  exact ht

end GrowthFragmentationMartingales.N17
