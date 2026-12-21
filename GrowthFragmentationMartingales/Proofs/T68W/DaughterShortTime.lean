/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.ClockBasic
public import Mathlib.MeasureTheory.Integral.Indicator

public section

open Filter MeasureTheory Set PlanarMapsGrowthFragmentations
open scoped NNReal Topology

namespace GrowthFragmentationMartingales.T68W

/-- Under a peeling-time coupling, a window shrinking to zero in scaled
time has uniformly vanishing oscillation. -/
theorem J1Tendsto.eventually_dist_le_initialWindow {E : Type*} [PseudoMetricSpace E]
    {X : ℕ → ℝ≥0 → E} {x : ℝ≥0 → E} (hJ : J1Tendsto X x)
    (hx : ContinuousWithinAt x (Ici 0) 0)
    {b : ℕ → ℝ≥0} (hb : Tendsto b atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ≤ b n, dist (X n t) (x 0) < ε := by
  obtain ⟨σ,hσ,hU⟩ := hJ
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp hx (ε/2) (by positivity)
  let e := min (δ/2) (1/2 : ℝ)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have hinv := K4Clocks.tendstoUniformly_orderIso_symm hσ
  rw [Metric.tendstoUniformly_iff] at hinv
  have hb' := (Metric.tendsto_nhds.mp hb) e he
  filter_upwards [hinv e he, hb', Metric.tendstoUniformlyOn_iff.mp (hU 1) (ε/2) (by positivity)]
    with n hn hbn hUn
  intro t ht
  let s := (σ n).symm t
  have hds : dist s t < e := by simpa [s,dist_comm] using hn t
  rw [NNReal.dist_eq, abs_lt] at hds
  have ht' : (t : ℝ) < e := by
    have H := NNReal.coe_le_coe.mpr ht
    rw [NNReal.dist_eq] at hbn
    exact H.trans_lt (by simpa using hbn)
  have hsδ : (s : ℝ) < δ := by
    have H : e ≤ δ/2 := min_le_left _ _
    linarith [hds.2]
  have hs1 : s ≤ 1 := NNReal.coe_le_coe.mp (by
    have H : e ≤ 1/2 := min_le_right _ _
    push_cast
    linarith [hds.2])
  have hsx := hd (show s ∈ Ici (0 : ℝ≥0) by simp) (by
    rw [NNReal.dist_eq]
    simpa using hsδ)
  have hXX := hUn s hs1
  change dist (x s) (X n (σ n s)) < ε/2 at hXX
  rw [show σ n s = t from (σ n).apply_symm_apply t, dist_comm] at hXX
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- A finite collection of evaluations in a shrinking initial window
has uniformly vanishing error in probability on a peeling-time coupling. -/
theorem tendsto_measure_initialWindow_error {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ≥0 → ℝ} {x : Ω → ℝ≥0 → ℝ}
    (hX : ∀ n t, Measurable (fun w => X n w t)) (hx0 : Measurable (fun w => x w 0))
    (hJ : ∀ᵐ w ∂μ, J1Tendsto (fun n => X n w) (x w) ∧ ContinuousWithinAt (x w) (Ici 0) 0)
    (b : ℕ → ℝ≥0) (hb : Tendsto b atTop (𝓝 0)) (M : ℕ → ℕ)
    (t : ℕ → ℕ → ℝ≥0) (ht : ∀ n i, i ≤ M n → t n i ≤ b n)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {w | ∃ i ≤ M n, ε ≤ dist (X n w (t n i)) (x w 0)}) atTop (𝓝 0) := by
  let B (n : ℕ) := {w | ∃ i ≤ M n, ε ≤ dist (X n w (t n i)) (x w 0)}
  have hm (n : ℕ) : MeasurableSet (B n) := by
    rw [show B n = ⋃ i : Fin (M n + 1), {w | ε ≤ dist (X n w (t n i)) (x w 0)} by
      ext w
      exact ⟨fun ⟨i,hi,hw⟩ => mem_iUnion.mpr ⟨⟨i,by omega⟩,hw⟩,
        fun hw => by
          obtain ⟨i,hi⟩ := mem_iUnion.mp hw
          exact ⟨i,by have := i.isLt; omega,hi⟩⟩]
    exact MeasurableSet.iUnion fun i => measurableSet_le measurable_const ((hX _ _).dist hx0)
  rw [← measure_empty (μ := μ)]
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty hm
  filter_upwards [hJ] with w hw
  filter_upwards [J1Tendsto.eventually_dist_le_initialWindow hw.1 hw.2 hb hε] with n hn
  simp only [mem_empty_iff_false, iff_false]
  exact fun ⟨i,hi,hbad⟩ => (not_le_of_gt (hn _ (ht n i hi))) hbad

end GrowthFragmentationMartingales.T68W
