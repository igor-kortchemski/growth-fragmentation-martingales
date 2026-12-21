/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StableGridLimit
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace GrowthFragmentationMartingales.P52

noncomputable def uniformWidth (T : ℝ≥0) (n : ℕ) : ℝ≥0 := T / (n + 1 : ℕ)

@[expose] noncomputable def uniformTime (T : ℝ≥0) (n i : ℕ) : ℝ≥0 := i * uniformWidth T n

theorem uniformWidth_pos {T : ℝ≥0} (hT : 0 < T) (n : ℕ) :
    0 < uniformWidth T n := div_pos hT (by exact_mod_cast Nat.succ_pos n)

theorem uniformTime_mono (T : ℝ≥0) (n : ℕ) : Monotone (uniformTime T n) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) zero_le

@[simp] theorem uniformTime_zero (T : ℝ≥0) (n : ℕ) : uniformTime T n 0 = 0 := by
  simp [uniformTime]

@[simp] theorem uniformTime_end (T : ℝ≥0) (n : ℕ) : uniformTime T n (n + 1) = T := by
  unfold uniformTime uniformWidth
  have hn : (↑(n + 1) : ℝ≥0) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [mul_div_assoc', mul_div_cancel_left₀ _ hn]

theorem uniformTime_succ (T : ℝ≥0) (n i : ℕ) :
    uniformTime T n (i + 1) = uniformTime T n i + uniformWidth T n := by
  simp [uniformTime, Nat.cast_add, add_mul]

theorem uniformTime_sub (T : ℝ≥0) (n i : ℕ) :
    uniformTime T n (i + 1) - uniformTime T n i = uniformWidth T n := by
  rw [uniformTime_succ, add_tsub_cancel_left]

theorem tendsto_uniformWidth (T : ℝ≥0) :
    Tendsto (fun n => (uniformWidth T n : ℝ)) atTop (𝓝 0) := by
  simp only [uniformWidth, NNReal.coe_div, Nat.cast_add, Nat.cast_one]
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

@[expose] noncomputable def uniformCeil (T : ℝ≥0) (n : ℕ) (s : ℝ) : ℕ :=
  ⌈s / (uniformWidth T n : ℝ)⌉₊

theorem lt_uniformCeil_iff {T : ℝ≥0} (hT : 0 < T) (n i : ℕ) (s : ℝ) :
    i < uniformCeil T n s ↔ (uniformTime T n i : ℝ) < s := by
  have hpos : 0 < (uniformWidth T n : ℝ) := by exact_mod_cast uniformWidth_pos hT n
  rw [uniformCeil, Nat.lt_ceil, lt_div_iff₀ hpos]
  simp [uniformTime]

theorem uniformTime_ceil_bounds {T : ℝ≥0} (hT : 0 < T) (n : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    s ≤ (uniformTime T n (uniformCeil T n s) : ℝ) ∧
      (uniformTime T n (uniformCeil T n s) : ℝ) < s + uniformWidth T n := by
  let d : ℝ := uniformWidth T n
  have hd : 0 < d := by exact_mod_cast uniformWidth_pos hT n
  rw [show (uniformTime T n (uniformCeil T n s) : ℝ) = ⌈s / d⌉₊ * d by simp [uniformTime, uniformCeil, d]]
  constructor
  · exact (div_le_iff₀ hd).mp (Nat.le_ceil _)
  · have hh := (Nat.ceil_lt_add_one (div_nonneg hs hd.le)).trans_le (le_refl _)
    calc
      _ < (s / d + 1) * d := mul_lt_mul_of_pos_right hh hd
      _ = _ := by field_simp [hd.ne']; rfl

theorem tendsto_uniformTime_ceil {T : ℝ≥0} (hT : 0 < T) (s : ℝ≥0) :
    Tendsto (fun n => uniformTime T n (uniformCeil T n s)) atTop (𝓝[≥] s) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
  · apply NNReal.tendsto_coe.mp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using tendsto_const_nhds.add (tendsto_uniformWidth T))
      (fun n => (uniformTime_ceil_bounds hT n s.coe_nonneg).1)
      (fun n => (uniformTime_ceil_bounds hT n s.coe_nonneg).2.le)
  · exact_mod_cast (uniformTime_ceil_bounds hT n s.coe_nonneg).1

private theorem uniformCeil_eq_on_interval {T : ℝ≥0} (hT : 0 < T) (n i : ℕ)
    {s : ℝ} (hs : s ∈ Ioc (uniformTime T n i : ℝ) (uniformTime T n (i + 1) : ℝ)) :
    uniformCeil T n s = i + 1 := by
  exact le_antisymm (le_of_not_gt (fun h => (not_lt_of_ge hs.2)
    ((lt_uniformCeil_iff hT n (i + 1) s).mp h)))
    (Nat.succ_le_of_lt ((lt_uniformCeil_iff hT n i s).mpr hs.1))

/-- Uniform left sums converge for a measurable bounded right-continuous function.
Right endpoints provide the dominated convergence approximation. -/
theorem tendsto_uniform_left_sum (T : ℝ≥0) (hT : 0 < T) {g : ℝ≥0 → ℝ}
    (hg : Measurable g) (hr : IsRightContinuous g)
    {M : ℝ} (hM : ∀ t, ‖g t‖ ≤ M) :
    Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), (uniformWidth T n : ℝ) * g (uniformTime T n i))
      atTop (𝓝 (∫ t in Ioc (0 : ℝ) (T : ℝ), g t.toNNReal)) := by
  let G (n : ℕ) (t : ℝ) := g (uniformTime T n (uniformCeil T n t))
  have hm (n : ℕ) : Measurable (G n) :=
    hg.comp ((measurable_of_countable (uniformTime T n)).comp (Nat.measurable_ceil.comp
      (measurable_id.div_const (uniformWidth T n : ℝ))))
  have hlim : Tendsto (fun n => ∫ t in Ioc (0 : ℝ) (T : ℝ), G n t) atTop
      (𝓝 (∫ t in Ioc (0 : ℝ) (T : ℝ), g t.toNNReal)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      (Eventually.of_forall fun n => (hm n).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun t => hM _) (integrable_const _) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have ht' : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1.le
    have hr' := (continuousWithinAt_Ioi_iff_Ici.mp (hr t.toNNReal)).tendsto.comp
      (tendsto_uniformTime_ceil hT t.toNNReal)
    simpa only [Function.comp_def, G, ht'] using hr'
  have he (n : ℕ) : (∫ t in Ioc (0 : ℝ) (T : ℝ), G n t) =
      ∑ i ∈ Finset.range (n + 1), (uniformWidth T n : ℝ) * g (uniformTime T n (i + 1)) := by
    let v (i : ℕ) : ℝ := uniformTime T n i
    have hv (i : ℕ) : v i ≤ v (i + 1) := by exact_mod_cast uniformTime_mono T n (Nat.le_succ i)
    have hI (i : ℕ) : IntervalIntegrable (G n) volume (v i) (v (i + 1)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hv i)).mpr
        ((integrable_const M).mono' (hm n).aestronglyMeasurable (ae_of_all _ fun _ => hM _))
    have hadd := intervalIntegral.sum_integral_adjacent_intervals
      (a := v) (n := n + 1) (fun i _ => hI i)
    have hzero : v 0 = 0 := by simp [v]
    have hend : v (n + 1) = T := by simp [v]
    rw [hzero, hend, intervalIntegral.integral_of_le T.coe_nonneg] at hadd
    rw [← hadd]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_of_le (hv i),
      setIntegral_congr_fun measurableSet_Ioc (fun t ht =>
        congrArg (fun k => g (uniformTime T n k)) (uniformCeil_eq_on_interval hT n i ht)),
      setIntegral_const, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hv i)), smul_eq_mul]
    have hv' : v (i + 1) - v i = uniformWidth T n := by
      simp [v, uniformTime_succ, NNReal.coe_add]
    rw [hv']
  have hd : Tendsto (fun n => (uniformWidth T n : ℝ) * (g 0 - g T)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_uniformWidth T).mul tendsto_const_nhds
  have hshift (n : ℕ) :
      ∑ i ∈ Finset.range (n + 1), (uniformWidth T n : ℝ) * g (uniformTime T n i) =
        (∫ t in Ioc (0 : ℝ) (T : ℝ), G n t) + (uniformWidth T n : ℝ) * (g 0 - g T) := by
    rw [he, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    have hh := Finset.sum_range_sub (fun i => g (uniformTime T n i)) (n + 1)
    rw [Finset.sum_sub_distrib, uniformTime_zero, uniformTime_end] at hh
    congr 1
    linarith
  simpa only [← hshift, add_zero] using hlim.add hd

end GrowthFragmentationMartingales.P52
