/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Spine
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

/-- Distance from the zero population is measurable on the coordinate space. -/
theorem measurable_lqDist_zero (q : ℝ) : Measurable (fun a : ℕ → ℝ => lqDist q a 0) := by
  let f (a : ℕ → ℝ) (i : ℕ) := (|a i| ^ q).toNNReal
  have he (a : ℕ → ℝ) : lqDist q a 0 =
      ((∑' i, (f a i : ℝ≥0∞)).toReal) ^ min 1 (1 / q) := by
    have hcast (i : ℕ) : (f a i : ℝ) = |a i| ^ q :=
      Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _)
    have h := ENNReal.tsum_toReal_eq (f := fun i => (f a i : ℝ≥0∞)) (fun _ => ENNReal.coe_ne_top)
    have ht : (∑' i, (f a i : ℝ≥0∞)).toReal = ∑' i, (f a i : ℝ) := by simpa only [ENNReal.coe_toReal] using h
    rw [ht]
    simp only [lqDist, Pi.zero_apply, sub_zero, hcast]
  simp_rw [he]
  refine ((Measurable.tsum fun i => ?_).ennreal_toReal).pow_const _
  change Measurable (fun a : ℕ → ℝ => ENNReal.ofReal (|a i| ^ q))
  have hm : Measurable (fun a : ℕ → ℝ => |a i|) := continuous_abs.measurable.comp (measurable_pi_apply i)
  exact (hm.pow_const q).ennreal_ofReal

theorem lqDist_zero_nonneg (q : ℝ) (a : ℕ → ℝ) : 0 ≤ lqDist q a 0 := by
  unfold lqDist
  exact Real.rpow_nonneg (tsum_nonneg fun i => Real.rpow_nonneg (abs_nonneg _) _) _

private theorem abs_rpow_sub_le_of_le_one {q : ℝ} (hq : 0 ≤ q) (h₁ : q ≤ 1) (a b : ℝ) :
    |a| ^ q ≤ |b| ^ q + |a - b| ^ q := by
  calc
    _ ≤ (|b| + |a - b|) ^ q := Real.rpow_le_rpow (abs_nonneg _) (by
      have hh := abs_add_le b (a - b)
      simpa only [add_sub_cancel] using hh) hq
    _ ≤ _ := Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hq h₁

/-- The distance from zero is 1-Lipschitz on the summable sequences, for
either branch of the exponent in the definition of `lqDist`. -/
theorem abs_lqDist_zero_sub_le {q : ℝ} (hq : 0 < q) {a b : ℕ → ℝ}
    (ha : Summable fun i => |a i| ^ q) (hb : Summable fun i => |b i| ^ q) :
    |lqDist q a 0 - lqDist q b 0| ≤ lqDist q a b := by
  rcases le_or_gt q 1 with hq₁ | hq₁
  · have hs : Summable (fun i => |a i - b i| ^ q) := by
      apply Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (abs_nonneg _) _) _ (ha.add hb)
      intro i
      calc
        _ ≤ (|a i| + |b i|) ^ q :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) hq.le
        _ ≤ _ := Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hq.le hq₁
    have hAB : (∑' i, |a i| ^ q) ≤ (∑' i, |b i| ^ q) + ∑' i, |a i - b i| ^ q := by
      rw [← hb.tsum_add hs]
      exact ha.tsum_le_tsum (fun i => abs_rpow_sub_le_of_le_one hq.le hq₁ _ _) (hb.add hs)
    have hBA : (∑' i, |b i| ^ q) ≤ (∑' i, |a i| ^ q) + ∑' i, |a i - b i| ^ q := by
      rw [← ha.tsum_add hs]
      exact hb.tsum_le_tsum (fun i => by
        simpa only [abs_sub_comm (b i) (a i)] using abs_rpow_sub_le_of_le_one hq.le hq₁ (b i) (a i))
        (ha.add hs)
    have he : min 1 (1 / q) = 1 := min_eq_left ((le_div_iff₀ hq).mpr (by simpa only [one_mul] using hq₁))
    simp only [lqDist, Pi.zero_apply, sub_zero, he, Real.rpow_one]
    rw [abs_le]
    constructor <;> linarith
  · let p := ENNReal.ofReal q
    have hp : p.toReal = q := ENNReal.toReal_ofReal hq.le
    let _ : Fact (1 ≤ p) := ⟨by
      change 1 ≤ ENNReal.ofReal q
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hq₁.le⟩
    let A : lp (fun _ : ℕ => ℝ) p := ⟨a, memℓp_gen (by simpa only [hp, Real.norm_eq_abs] using ha)⟩
    let B : lp (fun _ : ℕ => ℝ) p := ⟨b, memℓp_gen (by simpa only [hp, Real.norm_eq_abs] using hb)⟩
    have hmin : min 1 (1 / q) = 1 / q :=
      min_eq_right ((div_le_iff₀ hq).mpr (by simpa using hq₁.le))
    have hp₀ : 0 < p.toReal := hp ▸ hq
    have h := abs_norm_sub_norm_le A B
    rw [lp.norm_eq_tsum_rpow hp₀, lp.norm_eq_tsum_rpow hp₀, lp.norm_eq_tsum_rpow hp₀, hp] at h
    simpa only [lqDist, hmin, Pi.zero_apply, sub_zero, Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply]
      using h

/-- Bounded Lipschitz test of the size of the observation consisting of one
ranked population. It is positive at every observation and small on large powers. -/
noncomputable def populationPowerTest (q : ℝ) (a : Fin 1 → ℕ → ℝ) : ℝ :=
  1 / (1 + lqDist q (a 0) 0)

theorem measurable_populationPowerTest (q : ℝ) : Measurable (populationPowerTest q) :=
  measurable_const.div (measurable_const.add ((measurable_lqDist_zero q).comp (measurable_pi_apply 0)))

theorem populationPowerTest_pos (q : ℝ) (a : Fin 1 → ℕ → ℝ) : 0 < populationPowerTest q a := by
  change 0 < 1 / (1 + lqDist q (a 0) 0)
  exact one_div_pos.mpr (by linarith [lqDist_zero_nonneg q (a 0)])

theorem populationPowerTest_le_one (q : ℝ) (a : Fin 1 → ℕ → ℝ) : populationPowerTest q a ≤ 1 := by
  unfold populationPowerTest
  have h := lqDist_zero_nonneg q (a 0)
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem populationPowerTest_lipschitz {q : ℝ} (hq : 0 < q) (a b : Fin 1 → ℕ → ℝ)
    (ha : ∀ i, Summable fun n => |a i n| ^ q) (hb : ∀ i, Summable fun n => |b i n| ^ q) :
    |populationPowerTest q a - populationPowerTest q b| ≤ ⨆ i, lqDist q (a i) (b i) := by
  let u := lqDist q (a 0) 0
  let v := lqDist q (b 0) 0
  have hu : 0 ≤ u := lqDist_zero_nonneg _ _
  have hv : 0 ≤ v := lqDist_zero_nonneg _ _
  have h₁ : 0 < 1 + u := by linarith
  have h₂ : 0 < 1 + v := by linarith
  have hprod : 1 ≤ (1 + u) * (1 + v) := by nlinarith [mul_nonneg hu hv]
  have he : 1 / (1 + u) - 1 / (1 + v) = (v - u) / ((1 + u) * (1 + v)) := by
    field_simp [h₁.ne', h₂.ne']
    ring
  change |1 / (1 + u) - 1 / (1 + v)| ≤ _
  rw [he, abs_div, abs_of_pos (mul_pos h₁ h₂), abs_sub_comm v u]
  calc
    _ ≤ |u - v| := (div_le_iff₀ (mul_pos h₁ h₂)).mpr (by
      conv_lhs => rw [← mul_one |u - v|]
      exact mul_le_mul_of_nonneg_left hprod (abs_nonneg _))
    _ ≤ lqDist q (a 0) (b 0) := abs_lqDist_zero_sub_le hq (ha 0) (hb 0)
    _ ≤ _ := le_ciSup (Set.finite_range (fun i : Fin 1 => lqDist q (a i) (b i))).bddAbove 0

end GrowthFragmentationMartingales.N28
