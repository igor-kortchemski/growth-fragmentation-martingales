/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.TiltedCutoff
public import GrowthFragmentationMartingales.Proofs.T68R.RetainedLabels
public import Mathlib.MeasureTheory.Measure.Continuity

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical Topology BoundedContinuousFunction

namespace GrowthFragmentationMartingales.T68R

/-- A countable family finite above a fixed positive level on a bounded
time interval has a vanishing probability of a large entry at high depth. -/
theorem tendsto_measure_deep_large_of_ae_finite
    {Ω J : Type*} [MeasurableSpace Ω] [Countable J]
    {μ : Measure Ω} [IsFiniteMeasure μ] (depth : J → ℕ)
    (x : Ω → J → ℝ≥0 → ℝ) (T : ℝ≥0) (b : ℝ)
    (hm : ∀ j t, Measurable (fun w => x w j t))
    (hrc : ∀ᵐ w ∂μ, ∀ j t, ContinuousWithinAt (x w j) (Ioi t) t)
    (hfinite : ∀ᵐ w ∂μ, {j | ∃ t ≤ T, b < x w j t}.Finite) :
    Tendsto (fun D : ℕ => μ {w | ∃ j, D < depth j ∧ ∃ t ≤ T, b < x w j t})
      atTop (𝓝 0) := by
  let S (D : ℕ) := {w : Ω | ∃ j, D < depth j ∧
    ∃ r : ℚ, b < x w j (min (r : ℝ).toNNReal T)}
  have hS (D : ℕ) : MeasurableSet (S D) := by
    have he : S D = ⋃ j : J, ⋃ r : ℚ,
        {w | D < depth j ∧ b < x w j (min (r : ℝ).toNNReal T)} := by
      ext w
      simp only [S, Set.mem_ofPred_eq, mem_iUnion]
      exact ⟨fun ⟨j, hj, r, hr⟩ => ⟨j, r, hj, hr⟩, fun ⟨j, r, hj, hr⟩ => ⟨j, hj, r, hr⟩⟩
    rw [he]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun r =>
      (MeasurableSet.const _).inter (measurableSet_lt measurable_const (hm _ _))
  have he (D : ℕ) :
      {w | ∃ j, D < depth j ∧ ∃ t ≤ T, b < x w j t} =ᵐ[μ] S D := by
    filter_upwards [hrc] with w hw
    apply propext
    constructor
    · rintro ⟨j, hj, t, ht, hbt⟩
      by_cases hT : t = T
      · obtain ⟨r, hr⟩ := exists_rat_gt (T : ℝ)
        have hle : T ≤ (r : ℝ).toNNReal :=
          NNReal.le_toNNReal_of_coe_le hr.le
        exact ⟨j, hj, r, by rw [min_eq_right hle, ← hT]; exact hbt⟩
      · obtain ⟨v, htv, hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
          ((hw j t).tendsto (Ioi_mem_nhds hbt))
        obtain ⟨r, _, htr, hrv⟩ :=
          (NNReal.lt_iff_exists_rat_btwn _ _).mp (lt_min htv (lt_of_le_of_ne ht hT))
        exact ⟨j, hj, r, by
          rw [min_eq_left (hrv.le.trans (min_le_right _ _))]
          exact hv ⟨htr, hrv.trans_le (min_le_left _ _)⟩⟩
    · rintro ⟨j, hj, r, hr⟩
      exact ⟨j, hj, _, min_le_right _ _, hr⟩
  have han : Antitone S := fun D E hDE _ ⟨j, hj, r, hr⟩ =>
    ⟨j, hDE.trans_lt hj, r, hr⟩
  have hnull : μ (⋂ D, S D) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hfinite] with w hw
    intro h
    let F := hw.toFinset
    obtain ⟨j, hj, r, hr⟩ := mem_iInter.mp h (F.sup depth)
    have hjF : j ∈ F := hw.mem_toFinset.mpr ⟨_, min_le_right _ _, hr⟩
    exact hj.not_ge (Finset.le_sup hjF)
  have H := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hS n).nullMeasurableSet) han
    ⟨0, measure_ne_top _ _⟩
  rw [hnull] at H
  exact H.congr (fun D => (measure_congr (he D)).symm)

private theorem rankFamily_cutoffAddresses_eq {p : ℝ} (D : ℕ) {z : List Bool → ℝ}
    (h : ∀ u, D < u.length → z u ≤ 0) :
    rankFamily p (fun u : cutoffAddresses D => z u.val) = rankFamily p z := by
  symm
  apply rankFamily_eq_of_injective_zero_extension _ Subtype.val Subtype.coe_injective
  intro u hu
  exact h u (lt_of_not_ge (fun hle => hu ⟨⟨u, (mem_cutoffAddresses_iff D).mpr hle⟩, rfl⟩))

/-- If no positive address exceeds the chosen depth, ranking the
finite restriction gives the entire actual retained map readout. -/
theorem rankFamily_retainedLabelPathAt_at_depth (θ : ℝ) (hp : 1 ≤ θ + 3 / 2)
    (cutoff ℓ D : ℕ) (m : BMap) (t : ℝ≥0)
    (h : ∀ u : List Bool, D < u.length → retainedLabelPathAt θ cutoff ℓ m t u ≤ 0) :
    rankFamily (θ + 3 / 2) (fun u : cutoffAddresses D => retainedLabelPathAt θ cutoff ℓ m t u.val) =
      frozenRankedBallPathAt θ cutoff ℓ m t := by
  rw [← rankFamily_retainedLabelPathAt θ hp]
  exact rankFamily_cutoffAddresses_eq D h

/-- Rank a reciprocal-cutoff restriction. -/
theorem rankFamily_retainedLabelPath_at_depth (θ : ℝ) (hp : 1 ≤ θ + 3 / 2)
    (k ℓ D : ℕ) (m : BMap) (t : ℝ≥0)
    (h : ∀ u : List Bool, D < u.length → retainedLabelPath θ k ℓ m t u ≤ 0) :
    rankFamily (θ + 3 / 2) (fun u : cutoffAddresses D => retainedLabelPath θ k ℓ m t u.val) =
      frozenRankedBallPath θ k ℓ m t :=
  rankFamily_retainedLabelPathAt_at_depth θ hp (ℓ / (k + 1)) ℓ D m t h

theorem retainedLabelPathAt_nonneg (θ : ℝ) (cutoff ℓ : ℕ) (m : BMap) (t : ℝ≥0) (u : List Bool) :
    0 ≤ retainedLabelPathAt θ cutoff ℓ m t u := by
  unfold retainedLabelPathAt retainedLabelAt
  split
  · dsimp only
    split
    · positivity
    · exact le_rfl
  · exact le_rfl

/-- Nonnegativity at a reciprocal cutoff. -/
theorem retainedLabelPath_nonneg (θ : ℝ) (k ℓ : ℕ) (m : BMap) (t : ℝ≥0) (u : List Bool) :
    0 ≤ retainedLabelPath θ k ℓ m t u :=
  retainedLabelPathAt_nonneg θ (ℓ / (k + 1)) ℓ m t u

/-- Every settled observation is captured by a finite depth, pathwise.
The same depth need not work at later observations. -/
theorem exists_depth_support_retainedLabelPathAt (θ : ℝ) (cutoff ℓ : ℕ) (m : BMap) (t : ℝ≥0) :
    ∃ D : ℕ, ∀ u : List Bool, D < u.length → retainedLabelPathAt θ cutoff ℓ m t u = 0 := by
  unfold retainedLabelPathAt retainedLabelAt
  split
  · rename_i h
    let n := Nat.find h
    refine ⟨n, fun u hu => ?_⟩
    dsimp only
    split
    · rename_i hslot
      obtain ⟨i, hi⟩ := hslot
      have hentry : ((retainedAddresses T68.layerAlgorithm m cutoff n)[i.val].1, some u) ∈
          retainedAddresses T68.layerAlgorithm m cutoff n := by
        rw [← hi, Prod.mk.eta]
        exact List.getElem_mem i.isLt
      have H := retainedAddresses_depth_le_split_count _ _ _ _ _ _ hentry
      have hn := Finset.card_filter_le (Finset.range n) (LargeSplitAt T68.layerAlgorithm m cutoff)
      rw [Finset.card_range] at hn
      exact (hu.not_ge (H.trans hn)).elim
    · rfl
  · exact ⟨0, fun _ _ => rfl⟩

/-- Finite support at a reciprocal cutoff. -/
theorem exists_depth_support_retainedLabelPath (θ : ℝ) (k ℓ : ℕ) (m : BMap) (t : ℝ≥0) :
    ∃ D : ℕ, ∀ u : List Bool, D < u.length → retainedLabelPath θ k ℓ m t u = 0 :=
  exists_depth_support_retainedLabelPathAt θ (ℓ / (k + 1)) ℓ m t

/-- The ranked frozen-ancestry path is measurable and càdlàg on the
approximant support used by both unpointed map laws. -/
theorem aePath_frozenRankedBallAt_of_approximants {μ : Measure BMap} {ℓ : ℕ}
    (hs : ∀ᵐ m ∂μ, P63.HasFiniteApproximants m ∧ m.perimeter = 2 * ℓ)
    (θ : ℝ) (hp : 1 ≤ θ + 3 / 2) (cutoff : ℕ) :
    AEPath μ (frozenRankedBallPathAt θ cutoff ℓ) := by
  constructor
  · intro t
    let Y (D : ℕ) (m : BMap) := rankFamily (θ + 3 / 2)
      (fun u : cutoffAddresses D => max 0 (retainedLabelPathAt θ cutoff ℓ m t u.val))
    refine aemeasurable_of_tendsto_metrizable_ae atTop (f := Y) (fun D => ?_) ?_
    · exact (continuous_rankFamily_posPart (J := cutoffAddresses D) hp).measurable.comp_aemeasurable
        ((aePath_retainedLabelPathAt_finite hs θ cutoff (cutoffAddresses D)).1 t)
    · refine ae_of_all _ fun m => tendsto_const_nhds.congr' ?_
      obtain ⟨D, hD⟩ := exists_depth_support_retainedLabelPathAt θ cutoff ℓ m t
      filter_upwards [eventually_ge_atTop D] with E hE
      unfold Y
      simp_rw [max_eq_right (retainedLabelPathAt_nonneg θ cutoff ℓ m t _)]
      exact (rankFamily_retainedLabelPathAt_at_depth θ hp cutoff ℓ E m t fun u hu =>
        (hD u (hE.trans_lt hu)).le).symm
  · exact ae_of_all _ fun m =>
      K4Clocks.isCadlag_natFloorPath _ (Real.rpow_nonneg (Nat.cast_nonneg ℓ) _)
        (fun r => frozenRankAt (θ + 3 / 2) ℓ cutoff r m)

/-- Path regularity at a reciprocal cutoff. -/
theorem aePath_frozenRankedBall_of_approximants {μ : Measure BMap} {ℓ : ℕ}
    (hs : ∀ᵐ m ∂μ, P63.HasFiniteApproximants m ∧ m.perimeter = 2 * ℓ)
    (θ : ℝ) (hp : 1 ≤ θ + 3 / 2) (k : ℕ) :
    AEPath μ (frozenRankedBallPath θ k ℓ) :=
  aePath_frozenRankedBallAt_of_approximants hs θ hp (ℓ / (k + 1))

/-- A late address is detected by a countable union of observable
first-settled coordinates. -/
theorem nullMeasurableSet_deep_retained {μ : Measure BMap} {ℓ : ℕ}
    (hs : ∀ᵐ m ∂μ, P63.HasFiniteApproximants m ∧ m.perimeter = 2 * ℓ)
    (θ : ℝ) (k D : ℕ) (T : ℝ≥0) :
    NullMeasurableSet {m | ∃ u : List Bool, D < u.length ∧
      ∃ t ≤ T, 0 < retainedLabelPath θ k ℓ m t u} μ := by
  let R := ⌊(ℓ : ℝ) ^ (θ - 1) * T⌋₊
  let E (u : List Bool) (r : ℕ) := {m : BMap | 0 < retainedLabelAt ℓ (ℓ / (k + 1)) r m u}
  have he : {m | ∃ u : List Bool, D < u.length ∧ ∃ t ≤ T, 0 < retainedLabelPath θ k ℓ m t u} =
      ⋃ u : List Bool, ⋃ r : ℕ, if D < u.length ∧ r ≤ R then E u r else ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨u, hu, t, ht, h⟩
      let r := ⌊(ℓ : ℝ) ^ (θ - 1) * t⌋₊
      have hr : r ≤ R := Nat.floor_mono
        (mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg (Nat.cast_nonneg ℓ) _))
      exact ⟨u, r, by rw [ite_eq_left ⟨hu, hr⟩]; exact h⟩
    · rintro ⟨u, r, h⟩
      split at h
      · rename_i hD
        change 0 < retainedLabelAt ℓ (ℓ / (k + 1)) r m u at h
        let a := ((ℓ : ℝ) ^ (θ - 1)).toNNReal
        have ha : (a : ℝ) = (ℓ : ℝ) ^ (θ - 1) :=
          Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg ℓ) _)
        have hR : R = ⌊a * T⌋₊ := by
          change ⌊(ℓ : ℝ) ^ (θ - 1) * T⌋₊ = _
          rw [← ha, ← NNReal.coe_mul]
          rfl
        by_cases haz : a = 0
        · rw [haz, zero_mul, Nat.floor_zero] at hR
          have hr : r = 0 := Nat.eq_zero_of_le_zero (hR ▸ hD.2)
          refine ⟨u, hD.1, 0, bot_le, ?_⟩
          simpa only [retainedLabelPath, retainedLabelPathAt, NNReal.coe_zero, mul_zero, Nat.floor_zero, hr] using h
        · refine ⟨u, hD.1, (r : ℝ≥0) / a, ?_, ?_⟩
          · have hh : (r : ℝ≥0) ≤ a * T := (Nat.cast_le.mpr (hR ▸ hD.2)).trans
              (Nat.floor_le (zero_le : 0 ≤ a * T))
            exact (div_le_iff₀ (pos_of_ne_zero haz)).mpr (hh.trans_eq (mul_comm _ _))
          · unfold retainedLabelPath retainedLabelPathAt
            rw [← ha, ← NNReal.coe_mul, mul_comm, div_mul_cancel₀ _ haz]
            rw [NNReal.coe_natCast, Nat.floor_natCast]
            exact h
      · exact h.elim
  rw [he]
  refine NullMeasurableSet.iUnion fun u => NullMeasurableSet.iUnion fun r => ?_
  split
  · exact nullMeasurableSet_lt aemeasurable_const (aemeasurable_retainedLabelAt hs _ _ _)
  · exact MeasurableSet.empty.nullMeasurableSet

private noncomputable def clippedIndicatorTest : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => max 0 (min 1 x)) (by fun_prop) 1 (by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _))

private theorem integral_clippedIndicator {V : Type*} [MeasurableSpace V]
    {ρ : Measure V} {S : Set V} (hs : NullMeasurableSet S ρ) :
    ∫ w, clippedIndicatorTest (S.indicator (fun _ => (1 : ℝ)) w) ∂ρ = (ρ S).toReal := by
  calc
    _ = ∫ w, S.indicator (fun _ => (1 : ℝ)) w ∂ρ := by
      apply integral_congr_ae
      exact ae_of_all _ fun w => by
        by_cases hw : w ∈ S <;> simp [clippedIndicatorTest, hw]
    _ = _ := by
      rw [integral_indicator₀ hs, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]

private theorem tendsto_measure_of_joint_indicators
    {W Ω E : Type*} [MeasurableSpace W] [MeasurableSpace Ω] [PseudoMetricSpace E] [MeasurableSpace E]
    {μ : ℕ → Measure W} {ν : Measure Ω} [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    {B : ℕ → Set W} {C : Set Ω}
    (hB : ∀ n, NullMeasurableSet (B n) (μ n)) (hC : NullMeasurableSet C ν)
    {Y : ℕ → W → ℝ≥0 → E} {Z : Ω → ℝ≥0 → E}
    (h : TendstoInLawJoint atTop μ Y (fun n => (B n).indicator (fun _ => (1 : ℝ)))
      ν Z (C.indicator (fun _ => (1 : ℝ)))) :
    Tendsto (fun n => μ n (B n)) atTop (𝓝 (ν C)) := by
  have H := h.tendsto_integral_mark clippedIndicatorTest
  rw [integral_clippedIndicator hC] at H
  have H' := H.congr (fun n => integral_clippedIndicator (hB n))
  have Hv : Tendsto (fun n => ENNReal.ofReal ((μ n (B n)).toReal)) atTop
      (𝓝 (ENNReal.ofReal ((ν C).toReal))) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp H'
  simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using Hv

/-- Separate bounds on the two depth tails suffice to pass from
finite-depth path convergence to the full retained path. -/
theorem tendstoInLaw_of_depthTruncations
    {W Ω E : Type*} [MeasurableSpace W] [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    {μ : ℕ → Measure W} {ν : Measure Ω} [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    {Y : ℕ → W → ℝ≥0 → E} {Z : Ω → ℝ≥0 → E}
    (hY : ∀ n, AEPath (μ n) (Y n)) (hZ : AEPath ν Z)
    {Y' : ℕ → ℕ → W → ℝ≥0 → E} {Z' : ℕ → Ω → ℝ≥0 → E}
    (B : ℕ → ℝ≥0 → ℕ → Set W) (C : ℕ → ℝ≥0 → Set Ω)
    (hYeq : ∀ D T n, ∀ᵐ w ∂μ n, w ∉ B D T n → ∀ t ≤ T, Y' D n w t = Y n w t)
    (hZeq : ∀ D T, ∀ᵐ w ∂ν, w ∉ C D T → ∀ t ≤ T, Z' D w t = Z w t)
    (hmapTail : ∀ T, Tendsto (fun D => limsup (fun n => μ n (B D T n)) atTop) atTop (𝓝 0))
    (hcellTail : ∀ T, Tendsto (fun D => ν (C D T)) atTop (𝓝 0))
    (h : ∀ D, TendstoInLaw atTop μ (Y' D) ν (Z' D)) :
    TendstoInLaw atTop μ Y ν Z := by
  refine tendstoInLawJoint_of_approx (m := atTop) hY (fun _ => aemeasurable_const)
    hZ aemeasurable_const h ?_ ?_ ?_ ?_
  · intro T η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hmapTail T)
      (fun _ => zero_le) fun D => ?_
    refine limsup_le_limsup (Eventually.of_forall fun n => measure_mono_ae ?_)
    filter_upwards [hYeq D T n] with w hw ⟨t, ht, hdist⟩
    by_contra hb
    rw [hw hb t ht, dist_self] at hdist
    exact hη.not_gt hdist
  · intro η hη
    simp [hη.not_gt]
  · intro T η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcellTail T)
      (fun _ => zero_le) (fun D => measure_mono_ae ?_)
    filter_upwards [hZeq D T] with w hw ⟨t, ht, hdist⟩
    by_contra hc
    rw [hw hc t ht, dist_self] at hdist
    exact hη.not_gt hdist
  · intro η hη
    simp [hη.not_gt]

/-- Finite-depth joint convergence with an overflow indicator suffices
for the full path limit. Its limiting overflow tail controls the
discarded branches on both probability spaces. -/
theorem tendstoInLaw_of_depthTruncations_with_overflow
    {W Ω E : Type*} [MeasurableSpace W] [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    {μ : ℕ → Measure W} {ν : Measure Ω} [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    {Y : ℕ → W → ℝ≥0 → E} {Z : Ω → ℝ≥0 → E}
    (hY : ∀ n, AEPath (μ n) (Y n)) (hZ : AEPath ν Z)
    {Y' : ℕ → ℕ → W → ℝ≥0 → E} {Z' : ℕ → Ω → ℝ≥0 → E}
    (B : ℕ → ℝ≥0 → ℕ → Set W) (C : ℕ → ℝ≥0 → Set Ω)
    (hB : ∀ D T n, NullMeasurableSet (B D T n) (μ n))
    (hC : ∀ D T, NullMeasurableSet (C D T) ν)
    (hYeq : ∀ D T n, ∀ᵐ w ∂μ n, w ∉ B D T n → ∀ t ≤ T, Y' D n w t = Y n w t)
    (hZeq : ∀ D T, ∀ᵐ w ∂ν, w ∉ C D T → ∀ t ≤ T, Z' D w t = Z w t)
    (htail : ∀ T, Tendsto (fun D => ν (C D T)) atTop (𝓝 0))
    (h : ∀ D T, TendstoInLawJoint atTop μ (Y' D)
      (fun n => (B D T n).indicator (fun _ => (1 : ℝ))) ν (Z' D)
      ((C D T).indicator (fun _ => (1 : ℝ)))) :
    TendstoInLaw atTop μ Y ν Z := by
  refine tendstoInLaw_of_depthTruncations hY hZ B C hYeq hZeq ?_ htail
    (fun D => (h D 0).tendstoInLaw)
  intro T
  have he (D : ℕ) : limsup (fun n => μ n (B D T n)) atTop = ν (C D T) :=
    (tendsto_measure_of_joint_indicators (hB D T) (hC D T) (h D T)).limsup_eq
  simpa only [he] using htail T

/-- Once a finite-depth coupling on binary addresses is available,
the ranked limit needs only tightness of the two depth tails. This
applies to a pointed observation through the underlying map. -/
theorem tendstoInLaw_frozenRankedBallAt_of_retained_depths
    {W Ω : Type*} [MeasurableSpace W] [MeasurableSpace Ω]
    {μ : ℕ → Measure W} {ν : Measure Ω} [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (θ : ℝ) (hp : 1 ≤ θ + 3 / 2) (K : ℕ → ℕ) (m : W → BMap)
    {z : Ω → ℝ≥0 → List Bool → ℝ} (hz : ∀ᵐ w ∂ν, ∀ t u, 0 ≤ z w t u)
    (hY : ∀ n, AEPath (μ n) (fun w => frozenRankedBallPathAt θ (K (n + 1)) (n + 1) (m w)))
    (hZ : AEPath ν (fun w t => rankFamily (θ + 3 / 2) (z w t)))
    (hmapTail : ∀ T : ℝ≥0, Tendsto (fun D : ℕ => limsup (fun n => μ n
      {w | ∃ u : List Bool, D < u.length ∧ ∃ t ≤ T, 0 < retainedLabelPathAt θ (K (n + 1)) (n + 1) (m w) t u})
      atTop) atTop (𝓝 0))
    (hcellTail : ∀ T : ℝ≥0, Tendsto (fun D : ℕ => ν
      {w | ∃ u : List Bool, D < u.length ∧ ∃ t ≤ T, 0 < z w t u}) atTop (𝓝 0))
    (h : ∀ D : ℕ, TendstoInLaw atTop μ
      (fun n w t (u : cutoffAddresses D) => retainedLabelPathAt θ (K (n + 1)) (n + 1) (m w) t u.val)
      ν (fun w t (u : cutoffAddresses D) => z w t u.val)) :
    TendstoInLaw atTop μ (fun n w => frozenRankedBallPathAt θ (K (n + 1)) (n + 1) (m w)) ν
      (fun w t => rankFamily (θ + 3 / 2) (z w t)) := by
  refine tendstoInLaw_of_depthTruncations hY hZ
    (Y' := fun D n w t => rankFamily (θ + 3 / 2)
      (fun u : cutoffAddresses D => retainedLabelPathAt θ (K (n + 1)) (n + 1) (m w) t u.val))
    (Z' := fun D w t => rankFamily (θ + 3 / 2) (fun u : cutoffAddresses D => z w t u.val))
    _ _ ?_ ?_ hmapTail hcellTail (fun D => ?_)
  · exact fun D T n => ae_of_all _ fun w hw t ht =>
      rankFamily_retainedLabelPathAt_at_depth θ hp (K (n + 1)) (n + 1) D (m w) t fun u hu =>
        le_of_not_gt fun hpos => hw ⟨u, hu, t, ht, hpos⟩
  · exact fun D T => ae_of_all _ fun w hw t ht =>
      rankFamily_cutoffAddresses_eq D fun u hu =>
        le_of_not_gt fun hpos => hw ⟨u, hu, t, ht, hpos⟩
  · exact tendstoInLaw_rankFamily_finite hp (h D)
      (fun n => ae_of_all _ fun w t u => retainedLabelPathAt_nonneg θ (K (n + 1)) (n + 1) (m w) t u.val)
      (hz.mono fun w hw t u => hw t u.val)

/-- The finite-depth reduction at reciprocal cutoffs. -/
theorem tendstoInLaw_frozenRankedBall_of_retained_depths
    {W Ω : Type*} [MeasurableSpace W] [MeasurableSpace Ω]
    {μ : ℕ → Measure W} {ν : Measure Ω} [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (θ : ℝ) (hp : 1 ≤ θ + 3 / 2) (k : ℕ) (m : W → BMap)
    {z : Ω → ℝ≥0 → List Bool → ℝ} (hz : ∀ᵐ w ∂ν, ∀ t u, 0 ≤ z w t u)
    (hY : ∀ n, AEPath (μ n) (fun w => frozenRankedBallPath θ k (n + 1) (m w)))
    (hZ : AEPath ν (fun w t => rankFamily (θ + 3 / 2) (z w t)))
    (hmapTail : ∀ T : ℝ≥0, Tendsto (fun D : ℕ => limsup (fun n => μ n
      {w | ∃ u : List Bool, D < u.length ∧ ∃ t ≤ T, 0 < retainedLabelPath θ k (n + 1) (m w) t u})
      atTop) atTop (𝓝 0))
    (hcellTail : ∀ T : ℝ≥0, Tendsto (fun D : ℕ => ν
      {w | ∃ u : List Bool, D < u.length ∧ ∃ t ≤ T, 0 < z w t u}) atTop (𝓝 0))
    (h : ∀ D : ℕ, TendstoInLaw atTop μ
      (fun n w t (u : cutoffAddresses D) => retainedLabelPath θ k (n + 1) (m w) t u.val)
      ν (fun w t (u : cutoffAddresses D) => z w t u.val)) :
    TendstoInLaw atTop μ (fun n w => frozenRankedBallPath θ k (n + 1) (m w)) ν
      (fun w t => rankFamily (θ + 3 / 2) (z w t)) :=
  tendstoInLaw_frozenRankedBallAt_of_retained_depths θ hp (fun ℓ => ℓ / (k + 1)) m hz hY hZ hmapTail hcellTail h

end GrowthFragmentationMartingales.T68R
