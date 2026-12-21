/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.LawMapping

/-!
Stop paths at deterministic continuity times, using the original clocks to compare
the stopped paths. The endpoint error is controlled by continuity at the cutoff.
-/

public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace GrowthFragmentationMartingales.T68I

/-- Hold a path at its value at the cutoff. -/
@[expose] def stop {E : Type*} (T : ℝ≥0) (f : ℝ≥0 → E) (t : ℝ≥0) : E := f (min t T)

theorem isCadlag_stop {E : Type*} [TopologicalSpace E] {f : ℝ≥0 → E}
    (hf : IsCadlag f) (T : ℝ≥0) : IsCadlag (stop T f) := by
  constructor
  · intro t
    by_cases ht : t < T
    · exact ContinuousWithinAt.comp (x := t) (f := fun u : ℝ≥0 => min u T)
        (hf.isRightContinuous (min t T))
        (continuous_id.min continuous_const).continuousAt.continuousWithinAt
        (fun u hu => by
          change min t T < min u T
          rw [min_eq_left ht.le]
          exact lt_min hu ht)
    · have hT := le_of_not_gt ht
      exact tendsto_nhdsWithin_congr
        (fun u hu => by
          change f T = f (min u T)
          rw [min_eq_right (hT.trans (le_of_lt hu))])
        (by simpa only [stop, min_eq_right hT] using
          (tendsto_const_nhds : Tendsto (fun _ : ℝ≥0 => f T) (𝓝[Set.Ioi t] t) (𝓝 (f T))))
  · intro t
    by_cases ht : t ≤ T
    · obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (min t T)
      refine ⟨l, hl.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)⟩
      · exact tendsto_nhdsWithin_of_tendsto_nhds
          (continuous_id.min continuous_const).continuousAt
      · filter_upwards [self_mem_nhdsWithin] with u hu
        change min u T < min t T
        rw [min_eq_left ht]
        exact (min_le_left _ _).trans_lt hu
    · have hT := lt_of_not_ge ht
      refine ⟨f T, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [(eventually_gt_nhds hT).filter_mono
        (nhdsWithin_le_nhds (s := Iio t))] with u hu
      simp only [stop, min_eq_right (le_of_lt hu)]

open PlanarMapsGrowthFragmentations

theorem aePath_stop {E Ω : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ≥0 → E}
    (hY : AEPath μ Y) (T : ℝ≥0) : AEPath μ (fun w => stop T (Y w)) :=
  ⟨fun t => hY.1 (min t T), hY.2.mono fun _ hw => isCadlag_stop hw T⟩

theorem j1Tendsto_stop {E : Type*} [PseudoMetricSpace E] {u : ℕ → ℝ≥0 → E}
    {f : ℝ≥0 → E} {T : ℝ≥0} (hf : ContinuousAt f T) (h : J1Tendsto u f) :
    J1Tendsto (fun n => stop T (u n)) (stop T f) := by
  obtain ⟨c, hc, hp⟩ := h
  refine ⟨c, hc, fun R => Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  have he : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hf (ε / 3) he
  filter_upwards [Metric.tendstoUniformly_iff.mp hc δ hδ,
    Metric.tendstoUniformlyOn_iff.mp (hp (max R T)) (ε / 3) he] with n hn hn' t ht
  let S := (c n).symm T
  have hS : dist S T < δ := by simpa only [S, id_eq, OrderIso.apply_symm_apply] using hn S
  have heq : min (c n t) T = c n (min t S) := by
    rw [(c n).monotone.map_min, show c n S = T from (c n).apply_symm_apply T]
  change dist (f (min t T)) (u n (min (c n t) T)) < ε
  rw [heq]
  have h₁ := hn' (min t S) ((min_le_left _ _).trans (ht.trans (le_max_left _ _)))
  by_cases ht' : t ≤ min S T
  · simp only [min_eq_left (ht'.trans (min_le_right _ _)),
      min_eq_left (ht'.trans (min_le_left _ _))] at ⊢ h₁
    exact h₁.trans (by linarith)
  · have hb : min S T ≤ t := le_of_not_ge ht'
    have hclose {x : ℝ≥0} (hl : min S T ≤ x) (hu : x ≤ max S T) : dist x T < δ := by
      by_cases hs : S ≤ T
      · rw [min_eq_left hs] at hl
        rw [max_eq_right hs] at hu
        rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hu))]
        rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hs))] at hS
        exact (neg_le_neg (sub_le_sub_right (NNReal.coe_le_coe.mpr hl) _)).trans_lt hS
      · have hs' := le_of_not_ge hs
        rw [min_eq_right hs'] at hl
        rw [max_eq_left hs'] at hu
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hl))]
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs'))] at hS
        exact (sub_le_sub_right (NNReal.coe_le_coe.mpr hu) _).trans_lt hS
    have h₂ := hnear (hclose (le_min hb (min_le_right _ _))
      ((min_le_right t T).trans (le_max_right _ _)))
    have h₃ := hnear (hclose (le_min hb (min_le_left _ _))
      ((min_le_right t S).trans (le_max_left _ _)))
    have htri := (dist_triangle (f (min t T)) (f T) (u n (c n (min t S)))).trans
      (add_le_add_right (dist_triangle (f T) (f (min t S)) (u n (c n (min t S)))) _)
    rw [dist_comm (f T)] at htri
    linarith

theorem j1Tendsto_eval {E : Type*} [PseudoMetricSpace E] {u : ℕ → ℝ≥0 → E}
    {f : ℝ≥0 → E} {T : ℝ≥0} (hf : ContinuousAt f T) (h : J1Tendsto u f) :
    Tendsto (fun n => u n T) atTop (𝓝 (f T)) := by
  obtain ⟨c, hc, hp⟩ := j1Tendsto_stop hf h
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp hc 1 zero_lt_one,
    Metric.tendstoUniformlyOn_iff.mp (hp (T + 1)) ε hε] with n hn hp'
  have hT := hn (T + 1)
  have hcT : T ≤ c n (T + 1) := by
    rw [id_eq, NNReal.dist_eq, NNReal.coe_add, NNReal.coe_one, abs_sub_lt_iff] at hT
    exact NNReal.coe_le_coe.mp (by linarith [hT.1])
  simpa only [stop, min_eq_right (le_self_add (a := T)), min_eq_right hcT, dist_comm]
    using hp' (T + 1) le_rfl

end GrowthFragmentationMartingales.T68I
