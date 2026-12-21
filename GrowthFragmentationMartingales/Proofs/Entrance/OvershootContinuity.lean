/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.OvershootKernel
public import GrowthFragmentationMartingales.Proofs.Entrance.OvershootIntervals
public import Mathlib.Topology.Compactness.Lindelof

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N17

private theorem eventually_Ico_right (a b x : ℝ) :
    ∀ᶠ u in 𝓝[>] x, u ∈ Ico a b ↔ x ∈ Ico a b := by
  have ha : ∀ᶠ u in 𝓝[>] x, a ≤ u ↔ a ≤ x := by
    by_cases h : a ≤ x
    · filter_upwards [self_mem_nhdsWithin (s := Ioi x)] with u hu
      exact iff_of_true (h.trans hu.le) h
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge h))]
        with u hu
      exact iff_of_false (not_le_of_gt hu) h
  have hb : ∀ᶠ u in 𝓝[>] x, u < b ↔ x < b := by
    by_cases h : x < b
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with u hu
      exact iff_of_true hu h
    · filter_upwards [self_mem_nhdsWithin (s := Ioi x)] with u hu
      exact iff_of_false (not_lt_of_ge ((le_of_not_gt h).trans hu.le)) h
  filter_upwards [ha, hb] with u hu hv
  exact and_congr hu hv

private theorem eventually_Ico_left (a b x : ℝ) :
    ∀ᶠ u in 𝓝[<] x, u ∈ Ico a b ↔ x ∈ Ioc a b := by
  have ha : ∀ᶠ u in 𝓝[<] x, a ≤ u ↔ a < x := by
    by_cases h : a < x
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with u hu
      exact iff_of_true hu.le h
    · filter_upwards [self_mem_nhdsWithin (s := Iio x)] with u hu
      exact iff_of_false (not_le_of_gt (hu.trans_le (le_of_not_gt h))) h
  have hb : ∀ᶠ u in 𝓝[<] x, u < b ↔ x ≤ b := by
    by_cases h : x ≤ b
    · filter_upwards [self_mem_nhdsWithin (s := Iio x)] with u hu
      exact iff_of_true (hu.trans_le h) h
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_of_not_ge h))]
        with u hu
      exact iff_of_false (not_lt_of_ge hu.le) h
  filter_upwards [ha, hb] with u hu hv
  exact and_congr hu hv

/-- Finite unions of half-open intervals have one-sided indicator limits.
The right limit equals the value at the base point. -/
theorem finite_intervals_oneSided {ι : Type*} [Finite ι] (a b : ι → ℝ) (x : ℝ) :
    (∀ᶠ u in 𝓝[<] x, u ∈ (⋃ i, Ico (a i) (b i)) ↔ x ∈ (⋃ i, Ioc (a i) (b i))) ∧
    (∀ᶠ u in 𝓝[>] x, u ∈ (⋃ i, Ico (a i) (b i)) ↔ x ∈ (⋃ i, Ico (a i) (b i))) := by
  constructor
  · have h := (eventually_all_finite (finite_univ (α := ι))).2
      (fun i _ => eventually_Ico_left (a i) (b i) x)
    filter_upwards [h] with u hu
    simp only [mem_iUnion]
    exact exists_congr fun i => hu i (mem_univ _)
  · have h := (eventually_all_finite (finite_univ (α := ι))).2
      (fun i _ => eventually_Ico_right (a i) (b i) x)
    filter_upwards [h] with u hu
    simp only [mem_iUnion]
    exact exists_congr fun i => hu i (mem_univ _)

/-- The positive-excess kernel has both one-sided limits. The sample indicators
are eventually constant from either side by the finite-interval decomposition. -/
theorem overshootTailKernel_oneSided {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (hdrift : ∀ᵐ w ∂μ, Tendsto (y w) atTop atTop)
    {z : ℝ} (hz : 0 < z) : ∀ x : ℝ,
      (∃ l, Tendsto (overshootTailKernel μ y z) (𝓝[<] x) (𝓝 l)) ∧
        ∃ v, Tendsto (overshootTailKernel μ y z) (𝓝[>] x) (𝓝 v) := by
  classical
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let ρ := μ.prod (expMeasure 1)
  let A (r : ℝ) : Set (Ω × ℝ) := (fun p => (p, r)) ⁻¹' overshootEvents y z
  let F (r : ℝ) := (A r).indicator (fun _ => (1 : ℝ))
  have hm (r : ℝ) : MeasurableSet (A r) :=
    (measurableSet_overshootEvents hy z).preimage measurable_prodMk_right
  have he (r : ℝ) : ∫ p, F r p ∂ρ = overshootTailKernel μ y z r :=
    integral_indicator_one (hm r)
  have hlimit (l : Filter ℝ) [l.IsCountablyGenerated]
      (hl : ∀ᵐ p ∂ρ, ∃ v : ℝ, Tendsto (fun r => F r p) l (𝓝 v)) :
      ∃ v : ℝ, Tendsto (overshootTailKernel μ y z) l (𝓝 v) := by
    let V (p : Ω × ℝ) : ℝ :=
      if h : ∃ v : ℝ, Tendsto (fun r => F r p) l (𝓝 v) then h.choose else 0
    rw [← show (fun r => ∫ p, F r p ∂ρ) = overshootTailKernel μ y z from funext he]
    refine ⟨∫ p, V p ∂ρ, tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun r => (measurable_const.indicator (hm r)).aestronglyMeasurable)
      (Eventually.of_forall fun r => ae_of_all _ fun p => ?_) (integrable_const _) ?_⟩
    · by_cases hp : p ∈ A r <;> simp [F, hp]
    · filter_upwards [hl] with p hp
      simpa only [V, dite_eq_left hp] using hp.choose_spec
  intro x
  have hfin : ∀ᵐ p ∂ρ, upperPassage p.2 (y p.1) < ⊤ :=
    (Measure.quasiMeasurePreserving_fst.ae hdrift).mono fun _ hp => upperPassage_lt_top hp
  have hp (p : Ω × ℝ) (ht : upperPassage p.2 (y p.1) < ⊤) :
      (∃ v : ℝ, Tendsto (fun r => F r p) (𝓝[<] x) (𝓝 v)) ∧
        ∃ v : ℝ, Tendsto (fun r => F r p) (𝓝[>] x) (𝓝 v) := by
    let T := (upperPassage p.2 (y p.1)).toNNReal
    let J := {t : ℝ≥0 | t ≤ T ∧ z < BGW.Skorokhod.jumpSize (y p.1) t}
    let lo (t : J) := max 0 (sSup (y p.1 '' Iio t.val))
    let hi (t : J) := min (y p.1 T) (y p.1 t.val - z)
    obtain ⟨hJ, hE⟩ := overshootLevels_eq_iUnion_intervals (hy.cadlag p.1) (hy.zero p.1) hz ht
    let _ : Finite J := hJ.to_subtype
    obtain ⟨hl, hr⟩ := finite_intervals_oneSided lo hi x
    have hEquiv (r : ℝ) : p ∈ A r ↔ r ∈ ⋃ i : J, Ico (lo i) (hi i) := by
      change r ∈ {r | 0 ≤ r ∧ r < y p.1 T ∧ z < y p.1 (upperPassage r (y p.1)).toNNReal - r}
        ↔ _
      rw [hE]
    refine ⟨⟨if x ∈ (⋃ i : J, Ioc (lo i) (hi i)) then 1 else 0, ?_⟩, ⟨F x p, ?_⟩⟩
    · apply tendsto_const_nhds.congr'
      filter_upwards [hl] with u hu
      simp only [F, indicator, hEquiv, hu]
    · apply tendsto_const_nhds.congr'
      filter_upwards [hr] with u hu
      simp only [F, indicator, hEquiv, hu]
  exact ⟨hlimit _ (hfin.mono fun p ht => (hp p ht).1),
    hlimit _ (hfin.mono fun p ht => (hp p ht).2)⟩

private def badOscillation (f : ℝ → ℝ) (ε : ℝ) : Set ℝ :=
  {x | ¬ ∀ᶠ y in 𝓝 x, dist (f y) (f x) < ε}

private theorem eventually_not_badOscillation {f : ℝ → ℝ} {x ε : ℝ}
    (hε : 0 < ε) {s : Set ℝ} (hs : IsOpen s) {L : ℝ}
    (hL : Tendsto f (𝓝[s] x) (𝓝 L)) :
    ∀ᶠ y in 𝓝[s] x, y ∉ badOscillation f ε := by
  obtain ⟨U, hU, hUopen, hx⟩ := mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp
      (hL.eventually (Metric.ball_mem_nhds L (half_pos hε))))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hUopen.mem_nhds hx), self_mem_nhdsWithin]
    with y hyU hys
  change ¬ ¬ _
  push Not
  filter_upwards [(hUopen.inter hs).mem_nhds ⟨hyU, hys⟩] with z hz
  have hy : dist (f y) L < ε / 2 := hU hyU hys
  have hz' : dist (f z) L < ε / 2 := hU hz.1 hz.2
  exact (dist_triangle_right _ _ _).trans_lt (by linarith)

theorem countable_discontinuities_of_oneSided {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, (∃ l, Tendsto f (𝓝[<] x) (𝓝 l)) ∧ ∃ r, Tendsto f (𝓝[>] x) (𝓝 r)) :
    {x | ¬ ContinuousAt f x}.Countable := by
  have hcount (ε : ℝ) (hε : 0 < ε) : (badOscillation f ε).Countable := by
    apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    refine isDiscrete_iff_nhdsNE.mpr fun x _ => (disjoint_principal_right.mpr ?_).eq_bot
    change ∀ᶠ y in 𝓝[≠] x, y ∉ badOscillation f ε
    obtain ⟨⟨L, hL⟩, R, hR⟩ := hf x
    rw [← nhdsLT_sup_nhdsGT, eventually_sup]
    exact ⟨eventually_not_badOscillation hε isOpen_Iio hL,
      eventually_not_badOscillation hε isOpen_Ioi hR⟩
  apply (countable_iUnion fun n : ℕ => hcount (1 / ((n : ℝ) + 1)) (by positivity)).mono
  intro x hx
  simp only [mem_ofPred_eq, ContinuousAt, Metric.tendsto_nhds, not_forall] at hx
  obtain ⟨ε, hε, hb⟩ := hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact mem_iUnion.mpr ⟨n, fun h => hb (h.mono fun _ hy => hy.trans hn)⟩

/-- The expected overshoot tail is continuous at Lebesgue-almost every level. -/
theorem ae_continuousAt_overshootTailKernel {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (hdrift : ∀ᵐ w ∂μ, Tendsto (y w) atTop atTop)
    {z : ℝ} (hz : 0 < z) :
    ∀ᵐ x ∂(volume : Measure ℝ), ContinuousAt (overshootTailKernel μ y z) x :=
  ((countable_discontinuities_of_oneSided (overshootTailKernel_oneSided hy hdrift hz)).ae_notMem
    volume).mono (fun _ hx => not_not.mp hx)

end GrowthFragmentationMartingales.N17
