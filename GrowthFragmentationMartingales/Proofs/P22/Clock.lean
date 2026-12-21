/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Sections23
public import PlanarMapsGrowthFragmentations.Limit.LampertiPath

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations (clock lifetime)
open PlanarMapsGrowthFragmentations.LampertiPath

namespace GrowthFragmentationMartingales.N5

variable {α x : ℝ} {y : Path} {ζ : ℝ≥0∞}

/-- At a finite killing time, the total clock is the ordinary clock at that time. -/
theorem lampertiTotal_eq_clock (hζ : ζ ≠ ⊤) :
    lampertiTotal α y ζ = clock (-α) y ζ.toNNReal := by
  have hm : MeasurableSet {s : ℝ | (s.toNNReal : ℝ≥0∞) < ζ} :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal)
      measurable_const
  rw [lampertiTotal, lintegral_indicator hm, Measure.restrict_restrict hm]
  have he : {s : ℝ | (s.toNNReal : ℝ≥0∞) < ζ} ∩ Ioi 0 = Ioo 0 (ζ.toNNReal : ℝ) := by
    ext s
    constructor
    · rintro ⟨hs, hs0⟩
      change 0 < s at hs0
      change (s.toNNReal : ℝ≥0∞) < ζ at hs
      rw [← ENNReal.coe_toNNReal hζ, ENNReal.coe_lt_coe] at hs
      exact ⟨hs0, by simpa [Real.coe_toNNReal _ hs0.le] using NNReal.coe_lt_coe.mpr hs⟩
    · rintro ⟨hs0, hs⟩
      change 0 < s at hs0
      refine ⟨?_, hs0⟩
      change (s.toNNReal : ℝ≥0∞) < ζ
      rw [← ENNReal.coe_toNNReal hζ, ENNReal.coe_lt_coe]
      exact NNReal.coe_lt_coe.mp (by simpa [Real.coe_toNNReal _ hs0.le] using hs)
  rw [he, restrict_Ioo_eq_restrict_Ioc]
  rfl

@[simp] theorem lampertiTotal_top : lampertiTotal α y ⊤ = lifetime (-α) y := by
  simp [lampertiTotal, lifetime]

/-- Killing clips the ordinary clock at its total value. -/
theorem lampertiClock_eq_min (hy : IsCadlag y) (r : ℝ≥0) :
    lampertiClock α y ζ r = min (clock (-α) y r) (lampertiTotal α y ζ) := by
  classical
  by_cases hζ : ζ = ⊤
  · subst ζ
    rw [lampertiTotal_top, min_eq_left (clock_lt_lifetime hy r).le, lampertiClock, clock]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) r))] with s hs
    simp [hs.1]
  · have hm : MeasurableSet (Ioi (0 : ℝ) ∩ {s : ℝ | (s.toNNReal : ℝ≥0∞) < ζ}) :=
      measurableSet_Ioi.inter (measurableSet_lt
        (measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal) measurable_const)
    rw [lampertiClock, lintegral_indicator hm, Measure.restrict_restrict hm,
      lampertiTotal_eq_clock hζ, ← (strictMono_clock (γ := -α) hy).monotone.map_min]
    unfold clock
    by_cases hr : r < ζ.toNNReal
    · rw [min_eq_left hr.le]
      congr 1
      congr 1
      ext s
      constructor
      · exact fun hs => hs.2
      · intro hs
        refine ⟨⟨hs.1, ?_⟩, hs⟩
        change (s.toNNReal : ℝ≥0∞) < ζ
        rw [← ENNReal.coe_toNNReal hζ, ENNReal.coe_lt_coe]
        refine lt_of_le_of_lt ?_ hr
        exact NNReal.coe_le_coe.mp (by simpa [Real.coe_toNNReal _ hs.1.le] using hs.2)
    · have hzr := le_of_not_gt hr
      rw [min_eq_right hzr]
      have he : (Ioi (0 : ℝ) ∩ {s : ℝ | (s.toNNReal : ℝ≥0∞) < ζ}) ∩ Ioc 0 (r : ℝ) =
          Ioo 0 (ζ.toNNReal : ℝ) := by
        ext s
        constructor
        · rintro ⟨⟨hs0, hs⟩, _⟩
          change 0 < s at hs0
          change (s.toNNReal : ℝ≥0∞) < ζ at hs
          rw [← ENNReal.coe_toNNReal hζ, ENNReal.coe_lt_coe] at hs
          exact ⟨hs0, by simpa [Real.coe_toNNReal _ hs0.le] using NNReal.coe_lt_coe.mpr hs⟩
        · rintro ⟨hs0, hs⟩
          change 0 < s at hs0
          refine ⟨⟨hs0, ?_⟩, hs0, hs.le.trans (NNReal.coe_le_coe.mpr hzr)⟩
          change (s.toNNReal : ℝ≥0∞) < ζ
          rw [← ENNReal.coe_toNNReal hζ, ENNReal.coe_lt_coe]
          exact NNReal.coe_lt_coe.mp (by simpa [Real.coe_toNNReal _ hs0.le] using hs)
      rw [he, restrict_Ioo_eq_restrict_Ioc]

/-- The change of time units from physical time to the unscaled clock reading. -/
@[expose] noncomputable def clockScale (α x : ℝ) : ℝ≥0 := (x ^ α).toNNReal

theorem clockScale_pos (hx : 0 < x) : 0 < clockScale α x :=
  Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hx _)

/-- The physical time of an event at driver time `s`. -/
@[expose] noncomputable def eventTime (α x : ℝ) (y : Path) (s : ℝ≥0) : ℝ≥0 :=
  (clock (-α) y s).toNNReal / clockScale α x

theorem eventTime_strictMono (hy : IsCadlag y) (hx : 0 < x) :
    StrictMono (eventTime α x y) := by
  intro a b hab
  apply (div_lt_div_iff_of_pos_right (clockScale_pos hx)).mpr
  rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal (clock_ne_top hy a),
    ENNReal.coe_toNNReal (clock_ne_top hy b)]
  exact strictMono_clock hy hab

@[simp] theorem eventTime_zero : eventTime α x y 0 = 0 := by
  simp [eventTime, clock_zero]

theorem clockScale_eventTime (hy : IsCadlag y) (hx : 0 < x) (s : ℝ≥0) :
    ((clockScale α x * eventTime α x y s : ℝ≥0) : ℝ≥0∞) = clock (-α) y s := by
  rw [eventTime, mul_div_cancel₀ _ (clockScale_pos hx).ne', ENNReal.coe_toNNReal (clock_ne_top hy s)]

theorem clock_lt_lampertiTotal_iff (hy : IsCadlag y) (s : ℝ≥0) :
    clock (-α) y s < lampertiTotal α y ζ ↔ (s : ℝ≥0∞) < ζ := by
  by_cases hζ : ζ = ⊤
  · simp [hζ, clock_lt_lifetime hy s]
  · rw [lampertiTotal_eq_clock hζ, (strictMono_clock hy).lt_iff_lt,
      ← ENNReal.coe_toNNReal hζ, ENNReal.coe_lt_coe, ENNReal.toNNReal_coe]

theorem cellProcess_eq_inverse (hy : IsCadlag y) (hx : 0 < x) (t : ℝ≥0) :
    cellProcess α x y ζ t =
      if ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ζ then
        x * Real.exp (y (inverseClock (-α) y (clockScale α x * t))) else 0 := by
  classical
  have he : ENNReal.ofReal (t * x ^ α) = ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, clockScale,
      Real.coe_toNNReal _ (Real.rpow_pos_of_pos hx _).le, mul_comm]
  rw [cellProcess, he]
  simp only [hx, true_and]
  split_ifs with ht
  · congr 3
    unfold inverseClock
    congr 1
    ext r
    change ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiClock α y ζ r ↔
      ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < clock (-α) y r
    rw [lampertiClock_eq_min hy, lt_min_iff, and_iff_left ht]
  · rfl

theorem inverseClock_lt_lifetime (hy : IsCadlag y) {u : ℝ≥0} (hu : (u : ℝ≥0∞) < lampertiTotal α y ζ) :
    (u : ℝ≥0∞) < lifetime (-α) y := by
  by_cases hζ : ζ = ⊤
  · simpa [hζ] using hu
  · rw [lampertiTotal_eq_clock hζ] at hu
    exact hu.trans (clock_lt_lifetime hy _)

theorem eventTime_inverseClock (hy : IsCadlag y) (hx : 0 < x) {t : ℝ≥0}
    (ht : ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ζ) :
    eventTime α x y (inverseClock (-α) y (clockScale α x * t)) = t := by
  rw [eventTime, clock_inverseClock hy (inverseClock_lt_lifetime hy ht),
    ENNReal.toNNReal_coe, mul_comm, mul_div_cancel_right₀ _ (clockScale_pos hx).ne']

theorem cellProcess_eventTime (hy : IsCadlag y) (hx : 0 < x) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < ζ) :
    cellProcess α x y ζ (eventTime α x y s) = x * Real.exp (y s) := by
  rw [cellProcess_eq_inverse hy hx, ite_eq_left
    (by rwa [clockScale_eventTime hy hx, clock_lt_lampertiTotal_iff hy])]
  have he := congrArg ENNReal.toNNReal (clockScale_eventTime (α := α) hy hx s)
  rw [ENNReal.toNNReal_coe] at he
  rw [he, inverseClock_clock hy]

theorem leftLim_cellProcess_eventTime (hy : IsCadlag y) (hx : 0 < x) {s : ℝ≥0}
    (hs0 : 0 < s) (hs : (s : ℝ≥0∞) < ζ) :
    Function.leftLim (cellProcess α x y ζ) (eventTime α x y s) =
      x * Real.exp (Function.leftLim y s) := by
  let t := eventTime α x y s
  let d := clockScale α x
  have ht0 : 0 < t := by
    simpa [t] using eventTime_strictMono (α := α) hy hx hs0
  let _ : (𝓝[<] t).NeBot := nhdsWithin_Iio_neBot' ⟨0, ht0⟩ le_rfl
  have ht : ((d * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ζ := by
    change ((clockScale α x * eventTime α x y s : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ζ
    rwa [clockScale_eventTime hy hx, clock_lt_lampertiTotal_iff hy]
  have htu := inverseClock_lt_lifetime hy ht
  have hinv : inverseClock (-α) y (d * t) = s := by
    have he := congrArg ENNReal.toNNReal (clockScale_eventTime (α := α) hy hx s)
    simpa [d, t, inverseClock_clock hy] using congrArg (inverseClock (-α) y) he
  have hc : ContinuousAt (fun r : ℝ≥0 => inverseClock (-α) y (d * r)) t := by
    have ho : IsOpen {v : ℝ≥0 | (v : ℝ≥0∞) < lifetime (-α) y} :=
      isOpen_lt ENNReal.continuous_coe continuous_const
    exact ((continuousOn_inverseClock hy).continuousAt (ho.mem_nhds htu)).comp
      (continuous_const.mul continuous_id).continuousAt
  have hτ : Tendsto (fun r : ℝ≥0 => inverseClock (-α) y (d * r)) (𝓝[<] t) (𝓝[<] s) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [hinv] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hrt : d * r < d * t := mul_lt_mul_of_pos_left hr (clockScale_pos hx)
      have hru : ((d * r : ℝ≥0) : ℝ≥0∞) < lifetime (-α) y :=
        (ENNReal.coe_lt_coe.mpr hrt).trans htu
      simpa only [mem_Iio, hinv] using strictMonoOn_inverseClock hy hru htu hrt
  apply leftLim_eq_of_tendsto
  refine ((Real.continuous_exp.continuousAt.tendsto.comp
    ((hy.tendsto_nhdsLT_leftLim s).comp hτ)).const_mul x).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrt : d * r < d * t := mul_lt_mul_of_pos_left hr (clockScale_pos hx)
  have halive := (ENNReal.coe_lt_coe.mpr hrt).trans ht
  rw [cellProcess_eq_inverse hy hx, ite_eq_left halive]
  rfl

end GrowthFragmentationMartingales.N5
