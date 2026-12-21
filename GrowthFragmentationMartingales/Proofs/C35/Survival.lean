/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T33.ManyToOne

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N22

open N2Shift N5 N6 N13

/-- The expected population power at a positive root is the initial power times the
survival probability of a driver with the shifted characteristics. -/
theorem lintegral_popSum_eq_survival {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {c c' : Characteristics}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {η : Ω' → Path} {l : Ω' → ℝ≥0∞} {w r α x : ℝ}
    (hw : 0 < w) (hroot : c.kappa w = 0) (hneg : c.levy (Iio 0) ≠ 0)
    (hr : 0 < r) (hstrip : ∀ q ∈ Icc 0 r, c.Psi (q + w) ≠ ⊤)
    (hs : c'.IsShiftOf c w) (hx : 0 < x)
    (hξ : IsCellDriving c ξ ζ μ) (hη : IsDriver c' η l ν) (t : ℝ≥0) :
    (∫⁻ v, popSum α x (ξ v) (ζ v) w t ∂μ) =
      ENNReal.ofReal (x ^ w) * ν {v | (clockScale α x * t : ℝ≥0) < lampertiTotal α (η v) (l v)} := by
  classical
  let root : c.IsRoot w := ⟨hw.le, hroot⟩
  let hexp : ∃ a : ℝ, 0 < a ∧ largeMoment c (a + w) ≠ ⊤ :=
    ⟨r, hr, (psi_ne_top_iff c (r + w)).mp (hstrip r ⟨hr.le, le_rfl⟩)⟩
  let d := esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp
  obtain ⟨E, m, P, φ, k, hφ⟩ := exists_driver d
  let _ : MeasurableSpace E := m
  let Q := P.map (fun v => (⟨N4.driverPath hφ v, hφ.zero v⟩ : ZeroDriver))
  have hQ : IsDriver d (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q :=
    isDriver_zeroDriver_top hφ rfl
  let rate := -(c.Psi w).toReal
  let hrate : 0 < rate := neg_pos.mpr (root_psi_toReal_neg root hneg)
  let J := daughterMarkProbability c w root hneg
  let M := Q.prod (markedSwitchLaw J)
  have hD : IsDriver c' (markedSpinePath (fun f : ZeroDriver => f.1.1) rate) (fun _ => ⊤) M :=
    isDriver_of_isMarkedDriver hroot hs (isMarkedDriver_markedSpine hw hroot hneg hQ)
  let f : ℝ → ℝ≥0∞ := fun _ => 1
  have hf : Measurable f := measurable_const
  have hgen n : weightedGeneration hξ α w x t n f = spineGeneration Q J hrate α x t n f :=
    weightedGeneration_eq_spineGeneration hw hroot hneg hr hstrip hξ hQ α n hf (fun _ => le_rfl) hx t
  have hSlice n : Measurable (fun p : SpinePoint => spineSlice hrate α x t n f p) :=
    measurable_spineSlice hrate α n measurable_const measurable_const measurable_id hf
  let F (p : KilledDriver) := if 0 < cellProcess α x p.1.1 p.2 t then (1 : ℝ≥0∞) else 0
  have hF : Measurable F := measurable_const.ite
    (measurableSet_lt measurable_const
      (measurable_cellProcess_eval measurable_const measurable_fst measurable_snd measurable_const α))
    measurable_const
  have hDM : Measurable (fun p : SpinePoint => (N4.driverPath hD p, (⊤ : ℝ≥0∞))) :=
    (N4.measurable_driverPath hD).prodMk measurable_const
  have hDν : Measurable (fun v => (N4.driverPath hη v, l v)) :=
    (N4.measurable_driverPath hη).prodMk hη.measurable_lifetime
  have hsurv :
      (∫⁻ v, ∑' u : Ulam, if 0 < cellAt α x (ξ v) (ζ v) u t then
        relativePower x w (cellAt α x (ξ v) (ζ v) u t) * f (cellAt α x (ξ v) (ζ v) u t)
        else 0 ∂μ) = ∫⁻ v, F (N4.driverPath hη v, l v) ∂ν := by
    rw [← tsum_weightedGeneration hξ α w x t hf]
    simp_rw [hgen, spineGeneration]
    rw [← lintegral_tsum (μ := M) (fun n => (hSlice n).aemeasurable)]
    simp_rw [tsum_spineSlice]
    change (∫⁻ p, F (N4.driverPath hD p, ⊤) ∂M) = _
    rw [← lintegral_map hF hDM, shiftedKilledDriverLaw_eq hroot hs hs hD hη, lintegral_map hF hDν]
  have hpower : ∀ y > 0, ENNReal.ofReal (x ^ w) * relativePower x w y = ENNReal.ofReal (y ^ w) := by
    intro y hy
    rw [relativePower, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _),
      ← Real.mul_rpow hx.le (div_nonneg hy.le hx.le)]
    congr 2
    exact mul_div_cancel₀ _ hx.ne'
  have hscale : Measurable (fun v =>
      ∑' u : Ulam, if 0 < cellAt α x (ξ v) (ζ v) u t then
        relativePower x w (cellAt α x (ξ v) (ζ v) u t) * f (cellAt α x (ξ v) (ζ v) u t)
        else 0) := by
    apply Measurable.tsum
    intro u
    have hu := measurable_cellAt hξ α x u t
    exact (((measurable_relativePower x w).comp hu).mul (hf.comp hu)).ite
      (measurableSet_lt measurable_const hu) measurable_const
  let A := {v | 0 < cellProcess α x (η v) (l v) t}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (measurable_cellProcess_eval measurable_const (N4.measurable_driverPath hη)
      hη.measurable_lifetime measurable_const α)
  have heA : A = {v | (clockScale α x * t : ℝ≥0) < lampertiTotal α (η v) (l v)} :=
    Set.ext fun v => cellProcess_pos_iff (hη.cadlag v) hx t
  rw [← heA, ← lintegral_indicator_one hA]
  change _ = ENNReal.ofReal (x ^ w) * (∫⁻ v, F (N4.driverPath hη v, l v) ∂ν)
  rw [← hsurv, ← lintegral_const_mul _ hscale]
  apply lintegral_congr
  intro v
  rw [popSum, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro u
  by_cases hu : 0 < cellAt α x (ξ v) (ζ v) u t
  · simp [hu, f, hpower _ hu]
  · simp [hu]

/-- The survival identity in Bochner form, with integrability of the power sum. -/
theorem integral_popSum_eq_survival {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {c c' : Characteristics}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {η : Ω' → Path} {l : Ω' → ℝ≥0∞} {w r α x : ℝ}
    (hw : 0 < w) (hroot : c.kappa w = 0) (hneg : c.levy (Iio 0) ≠ 0)
    (hr : 0 < r) (hstrip : ∀ q ∈ Icc 0 r, c.Psi (q + w) ≠ ⊤)
    (hs : c'.IsShiftOf c w) (hx : 0 < x)
    (hξ : IsCellDriving c ξ ζ μ) (hη : IsDriver c' η l ν) (t : ℝ≥0) :
    Integrable (fun v => (popSum α x (ξ v) (ζ v) w t).toReal) μ ∧
      (∫ v, (popSum α x (ξ v) (ζ v) w t).toReal ∂μ) =
        x ^ w * (ν {v | (clockScale α x * t : ℝ≥0) < lampertiTotal α (η v) (l v)}).toReal := by
  classical
  let _ : IsProbabilityMeasure ν := hη.isProbabilityMeasure
  have he := lintegral_popSum_eq_survival (α := α) hw hroot hneg hr hstrip hs hx hξ hη t
  have hm : Measurable (fun v => popSum α x (ξ v) (ζ v) w t) := by
    apply Measurable.tsum
    intro u
    have hu := measurable_cellAt hξ α x u t
    exact (hu.pow_const w).ennreal_ofReal.ite (measurableSet_lt measurable_const hu) measurable_const
  have ht : (∫⁻ v, popSum α x (ξ v) (ζ v) w t ∂μ) ≠ ⊤ := by
    rw [he]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable ht, ?_⟩
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm ht), he, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hx.le _)]

end GrowthFragmentationMartingales.N22
