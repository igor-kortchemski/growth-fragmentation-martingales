/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StableKernelRestart
public import GrowthFragmentationMartingales.Proofs.Lemma3_4

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.StableTrees

namespace GrowthFragmentationMartingales.P52

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'} {X : Ω → Path} {X' : Ω' → Path} {θ ρ C : ℝ}

private theorem stableWeightedLaw_integral_eq (hX : IsStableProcess θ ρ C X μ)
    (hX' : IsStableProcess θ ρ C X' μ') (e : ℝ) (t : ℝ≥0) (x : ℝ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂stableWeightedLaw hX e t x) =
      ∫⁻ y, f y ∂stableWeightedLaw hX' e t x := by
  let G (p : DLoc) := stableWeight e x t p * f (x + p.1 t)
  have hw : Measurable (fun p : DLoc => stableWeight e x t p) :=
    (measurable_stableWeight e).comp (measurable_prodMk_left (x := (t, x)))
  have hG : Measurable G := hw.mul (hf.comp ((DLoc.measurable_eval t).const_add x))
  rw [lintegral_stableWeightedLaw hX e t x hf, lintegral_stableWeightedLaw hX' e t x hf]
  change (∫⁻ ω, G (stableCadlagPath hX ω) ∂μ) = ∫⁻ ω, G (stableCadlagPath hX' ω) ∂μ'
  rw [← lintegral_map hG (measurable_stableCadlagPath hX),
    ← lintegral_map hG (measurable_stableCadlagPath hX'), stableCadlagLaw_eq hX hX']

private theorem runningInfLoc_rescale {x : ℝ} (hx : 0 < x) {a : ℝ≥0} (ha : 0 < a)
    (p p' : DLoc) (he : ∀ t, p'.1 t = x * p.1 (t * a)) (s : ℝ≥0) :
    runningInfLoc p' s = x * runningInfLoc p (s * a) := by
  apply le_antisymm
  · have hh : runningInfLoc p' s / x ≤ runningInfLoc p (s * a) := by
      apply le_runningInfLoc
      intro u
      have hu : (u : ℝ≥0) / a ≤ s := (div_le_iff₀ ha).mpr u.2
      have h := runningInfLoc_le_eval p' s ⟨u / a, hu⟩
      change runningInfLoc p' s ≤ p'.1 (u / a) at h
      rw [he, div_mul_cancel₀ _ ha.ne'] at h
      exact (div_le_iff₀ hx).mpr (by simpa only [mul_comm] using h)
    exact (div_le_iff₀ hx).mp hh |>.trans_eq (mul_comm _ _)
  · apply le_runningInfLoc
    intro u
    have hu : (u : ℝ≥0) * a ≤ s * a := mul_le_mul_of_nonneg_right u.2 ha.le
    have hh := runningInfLoc_le_eval p (s * a) ⟨u * a, hu⟩
    rw [he]
    exact mul_le_mul_of_nonneg_left hh hx.le

/-- Space-time scaling of the survival-weighted transition. The power weight
scales as an endpoint ratio, so the scale factor cancels from it. -/
theorem stableWeightedLaw_scale (hX : IsStableProcess θ ρ C X μ)
    (e : ℝ) (t : ℝ≥0) {x : ℝ} (hx : 0 < x) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂stableWeightedLaw hX e t x) =
      ∫⁻ y, f (x * y) ∂stableWeightedLaw hX e (t * (x ^ (-θ)).toNNReal) 1 := by
  let a := (x ^ (-θ)).toNNReal
  have ha : 0 < a := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hx _)
  let hS := stable_rescale hX hx
  have htest : Measurable (fun y => f (x * y)) := hf.comp (measurable_id.const_mul x)
  rw [stableWeightedLaw_integral_eq hX hS e t x hf,
    lintegral_stableWeightedLaw hS e t x hf, lintegral_stableWeightedLaw hX e (t * a) 1 htest]
  apply lintegral_congr
  intro ω
  have hI : runningInfLoc (stableCadlagPath hS ω) t =
      x * runningInfLoc (stableCadlagPath hX ω) (t * a) :=
    runningInfLoc_rescale hx ha _ _ (fun _ => rfl) t
  change stableWeight e x t (stableCadlagPath hS ω) * f (x + x * X ω (t * a)) =
    stableWeight e 1 (t * a) (stableCadlagPath hX ω) * f (x * (1 + X ω (t * a)))
  rw [show x + x * X ω (t * a) = x * (1 + X ω (t * a)) by ring]
  congr 1
  have hsurv : 0 < x + runningInfLoc (stableCadlagPath hS ω) t ↔
      0 < 1 + runningInfLoc (stableCadlagPath hX ω) (t * a) := by
    rw [hI, show x + x * runningInfLoc (stableCadlagPath hX ω) (t * a) =
      x * (1 + runningInfLoc (stableCadlagPath hX ω) (t * a)) by ring, mul_pos_iff_of_pos_left hx]
  have he : (x + (stableCadlagPath hS ω).1 t) / x = (1 + (stableCadlagPath hX ω).1 (t * a)) / 1 := by
    change (x + x * X ω (t * a)) / x = (1 + X ω (t * a)) / 1
    field_simp [hx.ne']
  unfold stableWeight
  simp only [hsurv, he]

private theorem stableWeight_zeroPower (t : ℝ≥0) (x : ℝ) (p : DLoc) :
    stableWeight 0 x t p = if 0 < x + runningInfLoc p t then 1 else 0 := by
  simp [stableWeight]

/-- At power zero the killed transition is a subprobability measure. -/
theorem stableKilledLaw_mass_le_one (hX : IsStableProcess θ ρ C X μ) (t : ℝ≥0) (x : ℝ) :
    stableWeightedLaw hX 0 t x univ ≤ 1 := by
  let := hX.isProbabilityMeasure
  rw [← lintegral_one, lintegral_stableWeightedLaw hX 0 t x measurable_const]
  trans (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ)
  · apply lintegral_mono
    intro ω
    change stableWeight 0 x t (stableCadlagPath hX ω) * 1 ≤ 1
    rw [stableWeight_zeroPower]
    simp only [mul_one]
    split_ifs <;> simp
  · simp

/-- The killed process started at a positive point starts with a Dirac transition. -/
theorem stableKilledLaw_zero (hX : IsStableProcess θ ρ C X μ) {x : ℝ} (hx : 0 < x) :
    stableWeightedLaw hX 0 0 x = Measure.dirac x := by
  let := hX.isProbabilityMeasure
  ext B hB
  let f : ℝ → ℝ≥0∞ := B.indicator 1
  have hf : Measurable f := measurable_const.indicator hB
  rw [← lintegral_indicator_one hB, lintegral_stableWeightedLaw hX 0 0 x hf]
  have hI (ω : Ω) : runningInfLoc (stableCadlagPath hX ω) 0 = 0 := by
    rw [runningInfLoc_eq_iInf_rat]
    have he (q : ℚ) : (if 0 ≤ q ∧ (q : ℝ) ≤ ((0 : ℝ≥0) : ℝ) then
      (stableCadlagPath hX ω).1 (Real.toNNReal q) else (stableCadlagPath hX ω).1 0) = 0 := by
      split_ifs with h
      · change X ω (Real.toNNReal q) = 0
        have hq : (q : ℝ) ≤ 0 := h.2
        rw [Real.toNNReal_eq_zero.mpr hq, hX.zero]
      · exact hX.zero ω
    simp_rw [he, ciInf_const]
  simp_rw [stableWeight_zeroPower, hI, hX.zero, add_zero, ite_eq_left hx, one_mul]
  change (∫⁻ _ : Ω, f x ∂μ) = Measure.dirac x B
  rw [lintegral_const, measure_univ, mul_one, Measure.dirac_apply' _ hB]

/-- The unweighted killed stable transition is identified by its potential
as soon as the stopped occupation moments and the Lamperti exponent agree. -/
theorem stableKilledLaw_eq_liveLaw_of_mellin (hX : IsStableProcess θ ρ C X μ)
    {Ωd : Type} [MeasurableSpace Ωd] {ν : Measure Ωd}
    {c : Characteristics} {ξ : Ωd → Path} {ζ : Ωd → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ ν) (hn : ∃ q : ℝ, 0 < q ∧ c.Psi q < 0)
    (hmoment : ∀ q : ℝ, 0 < q → c.Psi q < 0 →
      (∫⁻ t in Ici (0 : ℝ), ∫⁻ y, ENNReal.ofReal (y ^ (q - θ))
        ∂stableWeightedLaw hX 0 t.toNNReal 1) = ENNReal.ofReal (-1 / (c.Psi q).toReal))
    (t : ℝ≥0) {x : ℝ} (hx : 0 < x) :
    stableWeightedLaw hX 0 t x = N14.liveLaw (-θ) ν ξ ζ t x := by
  apply (lemma3_4_proof c (-θ) Ωd ν ξ ζ hξ).2 hn (stableWeightedLaw hX 0) ?_ ?_ ?_ ?_ ?_ ?_ t x hx
  · intro B hB
    exact (Measure.measurable_coe hB).comp (measurable_stableWeightedLaw hX 0)
  · intro s y
    exact ⟨stableWeightedLaw_nonpos hX 0 s y, stableKilledLaw_mass_le_one hX s y⟩
  · exact fun _ hy => stableKilledLaw_zero hX hy
  · exact fun s u _ hy _ hB => stableWeightedLaw_add hX 0 hy s u hB
  · exact fun s _ hy _ hf => stableWeightedLaw_scale hX 0 s hy hf
  · simpa only [sub_eq_add_neg] using hmoment

end GrowthFragmentationMartingales.P52
