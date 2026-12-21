/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.StoppedMarks
public import GrowthFragmentationMartingales.Statements.Section4

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations.Xi
  (jumpTimes signedJump jumpMeasure measurable_jumpMeasure lintegral_jumpMeasure)

namespace GrowthFragmentationMartingales.N28

open N17

private theorem tiltedLevy_Ioi_eq_zero {c : Characteristics} (w : ℝ)
    (hc : c.levy (Ioi 0) = 0) : tiltedLevy c w (Ioi 0) = 0 := by
  have himage := N2Shift.imageLevy_apply_eq_zero_of_subset_Ici (c := c)
    measurableSet_Ioi (Ioi_subset_Ici_self (a := (0 : ℝ)))
  have hb : N2Shift.baseLevy c (Ioi 0) = 0 := by
    rw [N2Shift.baseLevy, Measure.add_apply, hc, himage, zero_add]
  rw [N2Shift.tiltedLevy_eq, withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_eq_zero.mpr hb, lintegral_zero_measure]

/-- A driver whose Lévy measure charges no positive marks has no positive
jumps almost surely, simultaneously at all strictly positive times. -/
theorem ae_signedJump_nonpos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (hc : c.levy (Ioi 0) = 0) :
    ∀ᵐ w ∂μ, ∀ s : ℝ≥0, 0 < s → signedJump (y w) s ≤ 0 := by
  let F : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator measurableSet_Ioi
  let H (p : ℝ≥0 × ℝ × ℝ) := F p.2.2
  have hH : Measurable H := hF.comp measurable_snd.snd
  let K (w : Ω) := ∑' s : jumpTimes (y w), F (signedJump (y w) s.1)
  have hK : Measurable K := by
    have he (w : Ω) : K w = ∫⁻ p, H p ∂jumpMeasure (N4.driverPath hy w) :=
      (lintegral_jumpMeasure (N4.driverPath hy w) hH).symm
    rw [show K = _ from funext he]
    exact (Measure.measurable_lintegral hH).comp
      (measurable_jumpMeasure.comp (N4.measurable_driverPath hy))
  have hzero : (∫⁻ z, F z ∂c.levy) = 0 := by
    change (∫⁻ z, (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) z ∂c.levy) = 0
    rw [lintegral_indicator measurableSet_Ioi, setLIntegral_one, hc]
  have hK₀ : (∫⁻ w, K w ∂μ) = 0 := by
    change (∫⁻ w, ∑' s : jumpTimes (y w), H (s.1, Function.leftLim (y w) s.1,
      signedJump (y w) s.1) ∂μ) = 0
    rw [N4.compensation hy hH]
    simp only [H, hzero, lintegral_zero]
  filter_upwards [(lintegral_eq_zero_iff hK).mp hK₀] with w hw s hs
  by_contra! h
  let j : jumpTimes (y w) := ⟨s, hs, h.ne'⟩
  have hj : F (signedJump (y w) j.1) = 1 := indicator_of_mem h _
  have hle : F (signedJump (y w) j.1) ≤ K w :=
    ENNReal.le_tsum (f := fun i : jumpTimes (y w) => F (signedJump (y w) i.1)) j
  rw [hj, hw] at hle
  exact one_ne_zero (nonpos_iff_eq_zero.mp hle)

/-- A finite upper passage of a positive level is exact for a driver
starting at zero and having only nonpositive jumps. -/
theorem eq_at_upperPassage_of_noPosJump {y : Path} (hy : IsCadlag y) (hy0 : y 0 = 0)
    (hjump : ∀ s, 0 < s → signedJump y s ≤ 0) {a : ℝ} (ha : 0 < a)
    (hfin : upperPassage a y < ⊤) :
    y (upperPassage a y).toNNReal = a := by
  let T := (upperPassage a y).toNNReal
  have hhit := level_le_at_upperPassage hy hfin
  have hT : 0 < T := by
    by_contra! h
    change a ≤ y T at hhit
    rw [le_antisymm h zero_le, hy0] at hhit
    exact ha.not_ge hhit
  refine le_antisymm ?_ hhit
  have hleft := leftLim_le_of_le_upperPassage hy hT (ENNReal.coe_toNNReal hfin.ne).le
  exact (sub_nonpos.mp (hjump T hT)).trans hleft

/-- The upper shift preserves spectral negativity, for any driver whose
exponent realizes the shift. -/
theorem ae_signedJump_nonpos_of_shift {c c' : Characteristics} {ω : ℝ}
    (hc : c.IsAdmissible ω) (hneg : c.levy (Ioi 0) = 0) (hs : c'.IsShiftOf c ω)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) : ∀ᵐ w ∂μ, ∀ s, 0 < s → signedJump (y w) s ≤ 0 := by
  obtain ⟨c₀, hk₀, _, hl, hs₀, _⟩ := lemma2_1_analytic c ω hc
  have hk' := (shift_positive_mean hc hs).1
  have hψ (r : ℝ) (hr : 0 ≤ r) : c'.Psi r = c₀.Psi r := (hs r hr).trans (hs₀ r hr).symm
  let hy₀ : IsDriver c₀ y ζ μ :=
    { hy with
      laplace := fun s t hst r hr hfin => by
        rw [← hψ r hr, hk₀, ← hk']
        exact hy.laplace s t hst r hr (hψ r hr ▸ hfin)
      lifetime_gt := fun t => by rw [hk₀, ← hk']; exact hy.lifetime_gt t }
  exact ae_signedJump_nonpos hy₀ (show c₀.levy (Ioi 0) = 0 by rw [hl, tiltedLevy_Ioi_eq_zero ω hneg])

/-- Spectral negativity implies the non-lattice condition needed for the
entrance law at the upper root. -/
theorem spineNonLattice_of_levy_Ioi_eq_zero {c : Characteristics} {ω : ℝ}
    (hc : c.IsAdmissible ω) (hneg : c.levy (Ioi 0) = 0) : c.SpineNonLattice ω := by
  intro c' hs Ω _ μ y ζ hy hlat
  have hj := ae_signedJump_nonpos_of_shift hc hneg hs hy
  obtain ⟨h, hh, hG⟩ := hlat
  let _ := hy.isProbabilityMeasure
  obtain ⟨w, hD, hw, hJ⟩ := ((shifted_driver_tendsto_atTop hc hs hy).and (hG.and hj)).exists
  have hhit := eq_at_upperPassage_of_noPosJump (hy.cadlag w) (hy.zero w) hJ (half_pos hh)
    (upperPassage_lt_top hD.2)
  obtain ⟨n, hn⟩ := hw (upperPassage (h / 2) (y w)).toNNReal
  rw [hhit] at hn
  have hn' : (n : ℝ) = 1 / 2 := by
    apply mul_right_cancel₀ hh.ne'
    linarith
  have hn₀ : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hn₁ : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
  omega

end GrowthFragmentationMartingales.N28
