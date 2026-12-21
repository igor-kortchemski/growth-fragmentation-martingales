/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.OpenPos

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace GrowthFragmentationMartingales.C67

/-- Two nonnegative laws ordered by upper tails agree if their finite first
moments agree. This is the equality step in `eq:stoineg`. -/
theorem eq_of_tail_le_of_mean_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (horder : ∀ t : ℝ, ν (Ioi t) ≤ μ (Ioi t))
    (hfin : (∫⁻ x, ENNReal.ofReal x ∂ν) ≠ ⊤)
    (hmean : (∫⁻ x, ENNReal.ofReal x ∂μ) = ∫⁻ x, ENNReal.ofReal x ∂ν) :
    μ = ν := by
  have htμ := lintegral_eq_lintegral_meas_lt μ hμ measurable_id.aemeasurable
  have htν := lintegral_eq_lintegral_meas_lt ν hν measurable_id.aemeasurable
  change (∫⁻ x, ENNReal.ofReal x ∂μ) = ∫⁻ t in Ioi 0, μ (Ioi t) at htμ
  change (∫⁻ x, ENNReal.ofReal x ∂ν) = ∫⁻ t in Ioi 0, ν (Ioi t) at htν
  have hanti : Antitone (fun t : ℝ => μ (Ioi t)) :=
    fun _ _ hab => measure_mono (Ioi_subset_Ioi hab)
  have hmeas := hanti.measurable
  have hae : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), ν (Ioi t) = μ (Ioi t) :=
    ae_eq_of_ae_le_of_lintegral_le (Eventually.of_forall horder)
      (htν ▸ hfin) hmeas.aemeasurable (htμ ▸ htν ▸ hmean.le)
  have heq (x : ℝ) : ν (Ioi x) = μ (Ioi x) := by
    refine le_antisymm (horder x) ?_
    by_cases hx : 0 ≤ x
    · by_contra! h
      let r (n : ℕ) := x + 1 / ((n : ℝ) + 1)
      have hr (n : ℕ) : x < r n := lt_add_of_pos_right _ (by positivity)
      have hrlim : Tendsto r atTop (𝓝 x) := by
        simpa [r] using tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hU : (⋃ n, Ioi (r n)) = Ioi x := by
        ext t
        simp only [mem_iUnion, mem_Ioi]
        exact ⟨fun ⟨n, hn⟩ => (hr n).trans hn, fun ht =>
          (hrlim.eventually (gt_mem_nhds ht)).exists⟩
      have hmono : Monotone (fun n => Ioi (r n)) := by
        intro n m hnm
        apply Ioi_subset_Ioi
        exact add_le_add_right ((one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hnm)) :
          1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1)) x
      rw [show μ (Ioi x) = ⨆ n, μ (Ioi (r n)) from hU ▸ hmono.measure_iUnion, lt_iSup_iff] at h
      obtain ⟨n, hn⟩ := h
      have hsub : Ioo x (r n) ⊆ {t | ¬ν (Ioi t) = μ (Ioi t)} := by
        intro t ht
        exact ((measure_mono (Ioi_subset_Ioi ht.1.le)).trans_lt
          (hn.trans_le (measure_mono (Ioi_subset_Ioi ht.2.le)))).ne
      have hz := measure_mono_null hsub (ae_iff.mp hae)
      have hI : Ioo x (r n) ⊆ Ioi (0 : ℝ) := fun _ ht => hx.trans_lt ht.1
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hI] at hz
      exact (Measure.measure_Ioo_pos volume |>.mpr (hr n)).ne' hz
    · have hlt : x < 0 := lt_of_not_ge hx
      have hp₁ : μ (Ioi x) = 1 := by
        apply (mem_ae_iff_prob_eq_one measurableSet_Ioi).mp
        exact hμ.mono fun _ hy => hlt.trans_le hy
      have hp₂ : ν (Ioi x) = 1 := by
        apply (mem_ae_iff_prob_eq_one measurableSet_Ioi).mp
        exact hν.mono fun _ hy => hlt.trans_le hy
      exact (hp₁.trans hp₂.symm).le
  apply Measure.ext_of_Iic
  intro x
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ, measure_univ, heq]

end GrowthFragmentationMartingales.C67
