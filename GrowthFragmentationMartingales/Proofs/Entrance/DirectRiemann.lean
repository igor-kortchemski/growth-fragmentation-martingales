/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.OvershootContinuity
public import Mathlib.MeasureTheory.Group.LIntegral

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N17

private def meshCell (h : ℝ) (k : ℕ) : Set ℝ :=
  Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h)

private theorem mem_meshCell_floor {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    x ∈ meshCell h ⌊x / h⌋₊ :=
  ⟨(le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hx hh.le)),
    (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (x / h))⟩

private theorem meshCell_disjoint {h : ℝ} (hh : 0 < h) :
    Pairwise (fun i j => Disjoint (meshCell h i) (meshCell h j)) := by
  intro i j hij
  have hd (i j : ℕ) (hij : i < j) : Disjoint (meshCell h i) (meshCell h j) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have hcast : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hcast hh.le).trans hy.1)) hx.2
  exact (lt_or_gt_of_ne hij).elim (hd i j) (fun h => (hd j i h).symm)

private noncomputable def meshStep (a : ℕ → ℝ≥0∞) (h x : ℝ) : ℝ≥0∞ :=
  ∑' k, (meshCell h k).indicator (fun _ => a k) x

private theorem measurable_meshStep (a : ℕ → ℝ≥0∞) (h : ℝ) :
    Measurable (meshStep a h) :=
  Measurable.tsum fun _ => measurable_const.indicator measurableSet_Ico

private theorem meshStep_eq {a : ℕ → ℝ≥0∞} {h x : ℝ} (hh : 0 < h) {k : ℕ}
    (hx : x ∈ meshCell h k) : meshStep a h x = a k := by
  rw [meshStep, tsum_eq_single k, indicator_of_mem hx]
  intro i hi
  exact indicator_of_notMem (fun hxi => disjoint_left.mp (meshCell_disjoint hh hi) hxi hx) _

private theorem meshStep_eq_zero {a : ℕ → ℝ≥0∞} {h x : ℝ} (hh : 0 < h) (hx : x < 0) :
    meshStep a h x = 0 := by
  unfold meshStep
  have he (k : ℕ) : x ∉ meshCell h k :=
    fun h => (not_le_of_gt hx) ((mul_nonneg (Nat.cast_nonneg k) hh.le).trans h.1)
  simp only [indicator_of_notMem (he _), tsum_zero]

private theorem lintegral_meshStep (a : ℕ → ℝ≥0∞) (h : ℝ) :
    (∫⁻ x, meshStep a h x) = ENNReal.ofReal h * ∑' k, a k := by
  unfold meshStep
  rw [lintegral_tsum, ← ENNReal.tsum_mul_left]
  · apply tsum_congr
    intro k
    rw [meshCell, lintegral_indicator_const measurableSet_Ico, Real.volume_Ico,
      show ((k : ℝ) + 1) * h - (k : ℝ) * h = h by ring, mul_comm]
  · exact fun _ => (measurable_const.indicator measurableSet_Ico).aemeasurable

private noncomputable def meshValue (upper : Bool) (f : ℝ → ℝ) (h : ℝ) (k : ℕ) : ℝ≥0∞ :=
  if upper then ⨆ x ∈ meshCell h k, ENNReal.ofReal (f x)
  else ⨅ x ∈ meshCell h k, ENNReal.ofReal (f x)

private theorem meshValue_mem_Icc {upper : Bool} {f : ℝ → ℝ} {h : ℝ} {k : ℕ}
    (hh : 0 < h) {a b : ℝ≥0∞}
    (hb : ∀ x ∈ meshCell h k, ENNReal.ofReal (f x) ∈ Icc a b) :
    meshValue upper f h k ∈ Icc a b := by
  have hx : (meshCell h k).Nonempty :=
    nonempty_Ico.mpr (mul_lt_mul_of_pos_right (lt_add_one _) hh)
  obtain ⟨x, hx⟩ := hx
  cases upper
  · simp only [meshValue, Bool.false_eq_true, ite_false, mem_Icc]
    exact ⟨le_iInf₂ fun x hx => (hb x hx).1, (iInf₂_le x hx).trans (hb x hx).2⟩
  · simp only [meshValue, ite_true, mem_Icc]
    exact ⟨(hb x hx).1.trans (le_iSup₂ (f := fun x _ => ENNReal.ofReal (f x)) x hx),
      iSup₂_le fun x hx => (hb x hx).2⟩

private noncomputable def shiftedEnvelope (g : ℝ → ℝ≥0∞) (H x : ℝ) : ℝ≥0∞ :=
  (Icc 0 H).indicator (fun _ => g 0) x + (Ioi 0).indicator g (x - H)

private theorem shiftedEnvelope_integral_lt_top {g : ℝ → ℝ≥0∞} (_hg : Measurable g)
    (hg₀ : g 0 < ⊤) (hgi : (∫⁻ x in Ioi 0, g x) < ⊤) (H : ℝ) :
    (∫⁻ x, shiftedEnvelope g H x) < ⊤ := by
  unfold shiftedEnvelope
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Icc),
    lintegral_indicator_const measurableSet_Icc]
  have he : (∫⁻ x, (Ioi (0 : ℝ)).indicator g (x - H)) = ∫⁻ x in Ioi 0, g x := by
    simp_rw [sub_eq_add_neg]
    rw [lintegral_add_right_eq_self, lintegral_indicator measurableSet_Ioi]
  rw [he]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hg₀ (by simp [Real.volume_Icc]), hgi⟩

private theorem meshStep_bound (upper : Bool) {f : ℝ → ℝ} {g : ℝ → ℝ≥0∞}
    (hg : Antitone g) (hf : ∀ x, 0 ≤ x → ENNReal.ofReal (f x) ≤ g x)
    {h H : ℝ} (hh : 0 < h) (hhH : h ≤ H) (x : ℝ) :
    meshStep (meshValue upper f h) h x ≤ shiftedEnvelope g H x := by
  by_cases hx : 0 ≤ x
  · have hcell := mem_meshCell_floor hx hh
    rw [meshStep_eq hh hcell]
    apply (meshValue_mem_Icc hh (a := 0) ?_).2
    intro y hy
    refine ⟨zero_le, (hf y ((mul_nonneg (Nat.cast_nonneg _) hh.le).trans hy.1)).trans ?_⟩
    by_cases hxH : x ≤ H
    · exact (hg ((mul_nonneg (Nat.cast_nonneg _) hh.le).trans hy.1)).trans
        (by simp [shiftedEnvelope, hx, hxH])
    · have hxy : x - H ≤ y := by
        have h₁ := hcell.2
        have h₂ := hy.1
        change x < ((↑⌊x / h⌋₊ : ℝ) + 1) * h at h₁
        change (↑⌊x / h⌋₊ : ℝ) * h ≤ y at h₂
        linarith
      exact (hg hxy).trans (by simp [shiftedEnvelope, hx, hxH, sub_pos.mpr (lt_of_not_ge hxH)])
  · rw [meshStep_eq_zero hh (lt_of_not_ge hx)]
    exact zero_le

private theorem eventually_pos_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[Ioi 0] (0 : ℝ), 0 < h ∧ h < δ := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
    with _ ha hb
  exact ⟨ha, hb⟩

private theorem tendsto_meshStep (upper : Bool) {f : ℝ → ℝ} {x : ℝ}
    (hneg : ∀ t < 0, f t = 0) (hc : ContinuousAt f x) :
    Tendsto (fun h : ℝ => meshStep (meshValue upper f h) h x)
      (𝓝[Ioi 0] 0) (𝓝 (ENNReal.ofReal (f x))) := by
  by_cases hx : 0 ≤ x
  · have hc' : ContinuousAt (ENNReal.ofReal ∘ f) x :=
      ENNReal.continuous_ofReal.continuousAt.comp hc
    have near (P : ℝ → Prop) (hP : ∀ᶠ y in 𝓝 x, P y) :
        ∀ᶠ h in 𝓝[Ioi 0] (0 : ℝ), 0 < h ∧ ∀ y ∈ meshCell h ⌊x / h⌋₊, P y := by
      obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.mp hP
      filter_upwards [eventually_pos_lt hδ] with h hh
      refine ⟨hh.1, fun y hy => hδP ?_⟩
      obtain ⟨hlx, hux⟩ := mem_meshCell_floor hx hh.1
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · obtain ⟨a', haa, ha'⟩ := exists_between ha
      filter_upwards [near _ (hc'.tendsto.eventually (Ioi_mem_nhds ha'))] with h hh
      rw [meshStep_eq hh.1 (mem_meshCell_floor hx hh.1)]
      exact haa.trans_le (meshValue_mem_Icc hh.1 fun y hy =>
        ⟨(hh.2 y hy).le, le_top⟩).1
    · obtain ⟨b', hb', hbb⟩ := exists_between hb
      filter_upwards [near _ (hc'.tendsto.eventually (Iio_mem_nhds hb'))] with h hh
      rw [meshStep_eq hh.1 (mem_meshCell_floor hx hh.1)]
      exact (meshValue_mem_Icc hh.1 fun y hy =>
        ⟨zero_le, (hh.2 y hy).le⟩).2.trans_lt hbb
  · have hnegx := lt_of_not_ge hx
    rw [hneg x hnegx, ENNReal.ofReal_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact (meshStep_eq_zero hh hnegx).symm

/-- An almost everywhere continuous kernel on the nonnegative half-line with a
decreasing integrable envelope is directly Riemann integrable. -/
theorem directlyRiemannIntegrable_of_ae_continuous {f : ℝ → ℝ} {g : ℝ → ℝ≥0∞}
    (hneg : ∀ x < 0, f x = 0)
    (hcont : ∀ᵐ x ∂(volume : Measure ℝ), ContinuousAt f x) (hg : Antitone g)
    (hg₀ : g 0 < ⊤) (hgi : (∫⁻ x in Ioi 0, g x) < ⊤)
    (hf : ∀ x, 0 ≤ x → ENNReal.ofReal (f x) ≤ g x) :
    BGW.Probability.DirectlyRiemannIntegrable f := by
  have hfin : (∫⁻ x, ENNReal.ofReal (f x)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (shiftedEnvelope_integral_lt_top hg.measurable hg₀ hgi 0).ne
      (lintegral_mono ?_)
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [hneg x hx]
    · simp [shiftedEnvelope, hf 0 le_rfl]
    · simpa [shiftedEnvelope, hx, hx.le, hx.ne'] using hf x hx.le
  have hlim (upper : Bool) :
      Tendsto (fun h => (∫⁻ x, meshStep (meshValue upper f h) h x).toReal)
        (𝓝[Ioi 0] 0) (𝓝 ((∫⁻ x, ENNReal.ofReal (f x)).toReal)) := by
    apply (ENNReal.continuousAt_toReal hfin).tendsto.comp
    apply tendsto_lintegral_filter_of_dominated_convergence (shiftedEnvelope g 1)
    · exact Eventually.of_forall fun h => measurable_meshStep _ h
    · filter_upwards [eventually_pos_lt zero_lt_one] with h hh
      exact Eventually.of_forall (meshStep_bound upper hg hf hh.1 hh.2.le)
    · exact (shiftedEnvelope_integral_lt_top hg.measurable hg₀ hgi 1).ne
    · exact hcont.mono fun _ hx => tendsto_meshStep upper hneg hx
  refine ⟨(∫⁻ x, ENNReal.ofReal (f x)).toReal, fun h hh => ?_, ?_, ?_⟩
  · have he := lintegral_meshStep (meshValue true f h) h
    change _ = BGW.Probability.upperMeshSum f h at he
    rw [← he]
    exact ne_top_of_le_ne_top (shiftedEnvelope_integral_lt_top hg.measurable hg₀ hgi h).ne
      (lintegral_mono (meshStep_bound true hg hf hh le_rfl))
  · simpa only [lintegral_meshStep, meshValue, ite_true, meshCell,
      BGW.Probability.upperMeshSum] using hlim true
  · simpa only [lintegral_meshStep, meshValue, Bool.false_eq_true, ite_false, meshCell,
      BGW.Probability.lowerMeshSum] using hlim false

/-- For every positive excess threshold, the overshoot tail kernel of the
exponentially marked cycle is directly Riemann integrable. -/
theorem directlyRiemannIntegrable_overshootTailKernel {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) {z : ℝ} (hz : 0 < z) :
    BGW.Probability.DirectlyRiemannIntegrable (overshootTailKernel μ y z) := by
  let ν := renewalStepLaw μ y
  obtain ⟨hν, hpos, _⟩ := renewalStepLaw_properties hc hs hy hlat
  let _ : IsProbabilityMeasure ν := hν
  have hint : Integrable id ν := integrable_renewalStepLaw hc hs hy
  have hp : (0 : ℝ → ℝ) ≤ᵐ[ν] id := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hpos] with r hr
    exact (show 0 < r by simpa using hr).le
  have htail : (∫⁻ r in Ioi (0 : ℝ), ν (Ioi r)) < ⊤ := by
    change (∫⁻ r in Ioi (0 : ℝ), ν {a | r < id a}) < ⊤
    rw [← lintegral_eq_lintegral_meas_lt ν hp hint.aemeasurable]
    exact (hasFiniteIntegral_iff_ofReal hp).mp hint.hasFiniteIntegral
  have hD := (shifted_driver_tendsto_atTop hc hs hy).mono fun _ hw => hw.2
  refine directlyRiemannIntegrable_of_ae_continuous
    (fun _ hx => overshootTailKernel_neg μ y z hx)
    (ae_continuousAt_overshootTailKernel hy hD hz)
    (g := fun r => ν (Ioi r)) (fun _ _ hab => measure_mono (Ioi_subset_Ioi hab))
    (measure_lt_top _ _) htail ?_
  intro r _
  refine (ENNReal.ofReal_le_ofReal (overshootTailKernel_le_heightTail hy z r)).trans ?_
  exact ENNReal.ofReal_toReal_le

/-- The renewal convolution for the actual positive-excess kernel converges to the
normalized integral of that kernel. -/
theorem tendsto_overshootTail_convolution {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun t => ∫ u, overshootTailKernel μ y z (t - u)
      ∂BGW.Probability.renewalMeasure (renewalStepLaw μ y)) atTop
      (𝓝 ((∫ u, u ∂renewalStepLaw μ y)⁻¹ * ∫ r in Ioi 0, overshootTailKernel μ y z r)) :=
  keyRenewal_overshootTailKernel hc hs hy hlat z
    (directlyRiemannIntegrable_overshootTailKernel hc hs hy hlat hz)

end GrowthFragmentationMartingales.N17
