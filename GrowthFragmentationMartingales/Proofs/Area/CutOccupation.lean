/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L34.ClockOccupation
public import GrowthFragmentationMartingales.Proofs.T33.BirthSegment
public import GrowthFragmentationMartingales.Proofs.T33.BirthClock

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.Probability
open PlanarMapsGrowthFragmentations (clock)
open PlanarMapsGrowthFragmentations.LampertiPath

namespace GrowthFragmentationMartingales.N26

open N5

private theorem eventTime_lt_iff {α x : ℝ} {y : Path} (hy : IsCadlag y) (hx : 0 < x)
    (s t : ℝ≥0) :
    eventTime α x y s < t ↔ clock (-α) y s < ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) := by
  rw [← clockScale_eventTime hy hx, ENNReal.coe_lt_coe,
    mul_lt_mul_iff_right₀ (clockScale_pos hx)]

/-- Change from physical time to driver time in an occupation integral up to a finite time. -/
theorem lintegral_cutOccupation_path {α x : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) (q : ℝ) (t : ℝ≥0) :
    (∫⁻ s in Icc (0 : ℝ) (t : ℝ), alivePow (cellProcess α x y l) (q + α) s.toNNReal) =
      ENNReal.ofReal (x ^ q) *
        ∫⁻ s in Ioi (0 : ℝ≥0), if (s : ℝ≥0∞) < l ∧ eventTime α x y s ≤ t then
          ENNReal.ofReal (Real.exp (q * y s)) else 0 ∂lebNN := by
  let scale := clockScale α x
  let a := inverseClock (-α) y (scale * t)
  let live := ((scale * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y l
  let k := if live then (a : ℝ≥0∞) else l
  have ha (ht : live) : eventTime α x y a = t := eventTime_inverseClock hy hx ht
  have hk (s : ℝ≥0) : (s : ℝ≥0∞) < k ↔ (s : ℝ≥0∞) < l ∧ eventTime α x y s < t := by
    by_cases ht : live
    · have hlt : (a : ℝ≥0∞) < l := by
        apply (clock_lt_lampertiTotal_iff hy a).mp
        rwa [← clockScale_eventTime hy hx, ha ht]
      rw [show k = (a : ℝ≥0∞) from ite_eq_left ht, ENNReal.coe_lt_coe, ← ha ht,
        (eventTime_strictMono hy hx).lt_iff_lt]
      exact ⟨fun hs => ⟨(ENNReal.coe_lt_coe.mpr hs).trans hlt, hs⟩, And.right⟩
    · rw [show k = l from ite_eq_right ht, eventTime_lt_iff hy hx]
      exact ⟨fun hs => ⟨hs, ((clock_lt_lampertiTotal_iff hy s).mpr hs).trans_le
        (le_of_not_gt ht)⟩, And.left⟩
  have hcompare (s : ℝ≥0) :
      ((scale * s : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y k ↔
        ((scale * s : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y l ∧ s < t := by
    by_cases ht : live
    · rw [show k = (a : ℝ≥0∞) from ite_eq_left ht, lampertiTotal_eq_clock ENNReal.coe_ne_top,
        ENNReal.toNNReal_coe, ← clockScale_eventTime hy hx, ha ht,
        ENNReal.coe_lt_coe, mul_lt_mul_iff_right₀ (clockScale_pos hx)]
      exact ⟨fun hs => ⟨(ENNReal.coe_lt_coe.mpr
        (mul_lt_mul_of_pos_left hs (clockScale_pos hx))).trans ht, hs⟩, And.right⟩
    · rw [show k = l from ite_eq_right ht]
      refine ⟨fun hs => ⟨hs, ?_⟩, And.left⟩
      exact lt_of_not_ge fun hst => hs.not_ge ((le_of_not_gt ht).trans
        (ENNReal.coe_le_coe.mpr (mul_le_mul_right hst scale)))
  have he (s : ℝ≥0) : cellProcess α x y k s =
      if s < t then cellProcess α x y l s else 0 := by
    rw [cellProcess_eq_inverse hy hx, cellProcess_eq_inverse hy hx]
    have hc := hcompare s
    dsimp only [scale] at hc
    by_cases hs : s < t <;> simp only [hc, hs, and_true, and_false, ite_true, ite_false]
  have hleft : (∫⁻ s in Icc (0 : ℝ) (t : ℝ),
      alivePow (cellProcess α x y l) (q + α) s.toNNReal) =
      ∫⁻ s in Ici (0 : ℝ), alivePow (cellProcess α x y k) (q + α) s.toNNReal := by
    rw [← restrict_Ico_eq_restrict_Icc, ← lintegral_indicator measurableSet_Ico,
      ← lintegral_indicator measurableSet_Ici]
    apply lintegral_congr
    intro s
    by_cases hs : s ∈ Ici (0 : ℝ)
    · rw [indicator_of_mem hs]
      have hst : s.toNNReal < t ↔ s < (t : ℝ) := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs]
      by_cases h : s < (t : ℝ)
      · rw [indicator_of_mem (show s ∈ Ico (0 : ℝ) (t : ℝ) from ⟨hs, h⟩)]
        simp [alivePow, he, hst.mpr h]
      · rw [indicator_of_notMem (show s ∉ Ico (0 : ℝ) (t : ℝ) from fun hh => h hh.2)]
        have hn : ¬ s.toNNReal < t := h ∘ hst.mp
        simp [alivePow, he, hn]
    · rw [indicator_of_notMem hs, indicator_of_notMem (fun hh => hs hh.1)]
  rw [hleft, N14.lintegral_alivePow_path hy hx]
  congr 1
  let f (s : ℝ≥0) : ℝ≥0∞ :=
    if (s : ℝ≥0∞) < k then ENNReal.ofReal (Real.exp (q * y s)) else 0
  rw [← lintegral_subtype_comap measurableSet_Ici]
  have hchange : (∫⁻ s : Ici (0 : ℝ), if (s.val.toNNReal : ℝ≥0∞) < k then
      ENNReal.ofReal (Real.exp (q * y s.val.toNNReal)) else 0
      ∂((volume : Measure ℝ).comap Subtype.val)) = ∫⁻ s, f s ∂lebNN := by
    apply lintegral_congr
    intro s
    have hs : s.val.toNNReal = (⟨s.val, s.property⟩ : ℝ≥0) :=
      NNReal.eq (Real.coe_toNNReal _ s.property)
    rw [hs]
    rfl
  rw [hchange]
  have : NullSingletonClass (lebNN : Measure ℝ≥0) := ⟨fun s => by
    change Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume {s} = 0
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ici).comap_apply]
    have he : (Subtype.val : Ici (0 : ℝ) → ℝ) '' ({s} : Set (Ici (0 : ℝ))) =
        {(s : ℝ)} := image_singleton
    rw [he, measure_singleton]⟩
  have hr : lebNN.restrict (Ioi (0 : ℝ≥0)) = lebNN := by
    rw [restrict_Ioi_eq_restrict_Ici, show Ici (0 : ℝ≥0) = univ by ext; simp,
      Measure.restrict_univ]
  conv_lhs => rw [← hr]
  have hs : {s : ℝ≥0 | eventTime α x y s = t}.Subsingleton :=
    fun a ha b hb => (eventTime_strictMono hy hx).injective (ha.trans hb.symm)
  have hn : ∀ᵐ s ∂lebNN.restrict (Ioi (0 : ℝ≥0)), eventTime α x y s ≠ t := by
    apply ae_restrict_of_ae
    exact hs.countable.ae_notMem _
  apply lintegral_congr_ae
  filter_upwards [hn] with s hst
  have hh : eventTime α x y s < t ↔ eventTime α x y s ≤ t :=
    ⟨le_of_lt, fun hs => lt_of_le_of_ne hs hst⟩
  simp only [f, hk s, hh]

end GrowthFragmentationMartingales.N26
