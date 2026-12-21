/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.FreezeSeparation
public import GrowthFragmentationMartingales.Proofs.P22.KilledCompensation

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations.Xi
open scoped ENNReal NNReal
open BGW.StableTrees (lebNN)

namespace GrowthFragmentationMartingales.T68R

open N5

/-- At every live negative jump, two fixed unit-size restart paths
have distinct positive finite candidate freeze dates. Compensation
allows the mass before the split to be random. -/
theorem ae_no_simultaneous_freeze_of_live_jump
    {W : Type*} [MeasurableSpace W] {μ : Measure W}
    {c : Characteristics} [NullSingletonClass c.levy] {ξ : W → Path} {ζ : W → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) {β : ℝ} (hβ : 0 < β) (b : ℝ≥0)
    {x : ℝ} (hx : 0 < x) (f g : Path) (a d : ℝ≥0) :
    ∀ᵐ w ∂μ, ∀ s ∈ jumpTimes (ξ w), (s : ℝ≥0∞) < ζ w →
      let P := (x * Real.exp (Function.leftLim (ξ w) s)).toNNReal
      let p := ((P : ℝ) * Real.exp (signedJump (ξ w) s)).toNNReal
      signedJump (ξ w) s < 0 →
        0 < scaledFreezeDate β b f a p → scaledFreezeDate β b f a p < ⊤ →
        scaledFreezeDate β b f a p ≠ scaledFreezeDate β b g d (P - p) := by
  let P (v : ℝ) := (x * Real.exp v).toNNReal
  let p (v r : ℝ) := ((P v : ℝ) * Real.exp r).toNNReal
  let L (v r : ℝ) := scaledFreezeDate β b f a (p v r)
  let R (v r : ℝ) := scaledFreezeDate β b g d (P v - p v r)
  let E : Set (ℝ≥0 × ℝ × ℝ) := {u | u.2.2 < 0 ∧ 0 < L u.2.1 u.2.2 ∧
    L u.2.1 u.2.2 < ⊤ ∧ L u.2.1 u.2.2 = R u.2.1 u.2.2}
  let H : (ℝ≥0 × ℝ × ℝ) → ℝ≥0∞ := E.indicator (fun _ => 1)
  have hP : Measurable P := (Real.measurable_exp.const_mul x).real_toNNReal
  have hp : Measurable (fun u : ℝ≥0 × ℝ × ℝ => p u.2.1 u.2.2) :=
    (((measurable_coe_nnreal_real.comp hP).comp measurable_snd.fst).mul
      (Real.measurable_exp.comp measurable_snd.snd)).real_toNNReal
  have hL : Measurable (fun u : ℝ≥0 × ℝ × ℝ => L u.2.1 u.2.2) :=
    (measurable_scaledFreezeDate β hβ b f a).comp hp
  have hR : Measurable (fun u : ℝ≥0 × ℝ × ℝ => R u.2.1 u.2.2) :=
    (measurable_scaledFreezeDate β hβ b g d).comp ((hP.comp measurable_snd.fst).sub hp)
  have hE : MeasurableSet E := (measurableSet_lt measurable_snd.snd measurable_const).inter
    ((measurableSet_lt measurable_const hL).inter
      ((measurableSet_lt hL measurable_const).inter (measurableSet_eq_fun hL hR)))
  have hH : Measurable H := measurable_const.indicator hE
  have hu (s : ℝ≥0) (v : ℝ) : ∫⁻ r, H (s, v, r) ∂c.levy = 0 := by
    let B : Set ℝ := {r | (s, v, r) ∈ E}
    have hB : MeasurableSet B := (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)) hE
    have H' := measure_simultaneous_freeze_mark_eq_zero c.levy β hβ b
      (P := P v) (Real.toNNReal_pos.mpr (mul_pos hx (Real.exp_pos v))) f g a d
    change c.levy B = 0 at H'
    change (∫⁻ r, B.indicator (fun _ => (1 : ℝ≥0∞)) r ∂c.levy) = 0
    rw [lintegral_indicator hB, setLIntegral_one, H']
  let G (w : W) := ∑' s : jumpTimes (ξ w), if (s.1 : ℝ≥0∞) < ζ w then
    H (s.1, Function.leftLim (ξ w) s.1, signedJump (ξ w) s.1) else 0
  have hG : Measurable G :=
    (measurable_killed_jumpSum hH).comp (hξ.measurable_lifetime.prodMk (N4.measurable_driverPath hξ))
  have hz : (∫⁻ w, G w ∂μ) = 0 := by
    rw [show (∫⁻ w, G w ∂μ) = _ from compensation_killed hξ hH]
    have hzero (s : ℝ≥0) (w : W) :
        (∫⁻ r, if (s : ℝ≥0∞) < ζ w then H (s, ξ w s, r) else 0 ∂c.levy) = 0 := by
      by_cases hs : (s : ℝ≥0∞) < ζ w
      · simp only [hs, ite_true, hu]
      · simp only [hs, ite_false, lintegral_zero]
    simp_rw [hzero, lintegral_zero]
  filter_upwards [(lintegral_eq_zero_iff hG).mp hz] with w hw s hs hlive
  intro P' p' hmark hpos hfin heq
  have hb : (s, Function.leftLim (ξ w) s, signedJump (ξ w) s) ∈ E :=
    ⟨hmark, hpos, hfin, heq⟩
  have H' := ENNReal.le_tsum (f := fun s : jumpTimes (ξ w) =>
    if (s.1 : ℝ≥0∞) < ζ w then H (s.1, Function.leftLim (ξ w) s.1, signedJump (ξ w) s.1)
    else 0) ⟨s, hs⟩
  change (if (s : ℝ≥0∞) < ζ w then H (s, Function.leftLim (ξ w) s, signedJump (ξ w) s)
      else 0) ≤ G w at H'
  simp only [hlive, ite_true, H, indicator_of_mem hb, hw] at H'
  exact one_pos.not_ge H'

end GrowthFragmentationMartingales.T68R
