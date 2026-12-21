/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StablePowerTaylor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ZeroAtInfty
open BGW.Probability.Levy

namespace GrowthFragmentationMartingales.P52

noncomputable def stableTestJump (q : ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  stablePowerTest q n (x + y) - stablePowerTest q n x -
    (Icc (-1 : ℝ) 1).indicator (fun z => deriv (stablePowerTest q n) x * z) y

private theorem measurable_stableTestJump (q : ℝ) (n : ℕ) (x : ℝ) :
    Measurable (stableTestJump q n x) :=
  (((stablePowerTest q n).continuous.measurable.comp (measurable_id.const_add x)).sub
    measurable_const).sub ((measurable_id.const_mul _).indicator measurableSet_Icc)

private theorem measurable_compensatedKilledPower (q x : ℝ) :
    Measurable (compensatedKilledPower q x) := by
  have hm : Measurable (killedPower q) := (measurable_const.max measurable_id).pow_const _
  exact ((hm.comp (measurable_id.const_add x)).sub measurable_const).sub
    ((measurable_id.const_mul _).indicator measurableSet_Icc)

/-- An integrable envelope for the cutoff jump integrands on each positive half-line. -/
theorem stableTestJump_envelope {M : Measure ℝ} {q a : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (ha : 0 < a) (hm : Integrable (fun y : ℝ => min 1 (y ^ 2)) M)
    (ht : ∀ d > 0, IntegrableOn (fun y : ℝ => 1 + |y| ^ q) {y | d < |y|} M) :
    ∃ G : ℝ → ℝ, Integrable G M ∧ (∀ y, 0 ≤ G y) ∧
      ∀ᶠ n in atTop, ∀ x ≥ a, ∀ y, ‖stableTestJump q n x y‖ ≤ (1 + killedPower q x) * G y := by
  obtain ⟨K, hK, hb⟩ := stablePowerTest_small_jump_bound hq.2 ha
  obtain ⟨B, hB, htail⟩ := stablePowerTest_jump_tail_bound hq ha
  let d := min (a / 2) 1
  have hd : 0 < d := lt_min (half_pos ha) zero_lt_one
  let E := {y : ℝ | d < |y|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const continuous_abs.measurable
  let G (y : ℝ) := K * min 1 (y ^ 2) + E.indicator (fun z => B * (1 + |z| ^ q)) y
  have hi : Integrable G M := (hm.const_mul K).add
    ((integrable_indicator_iff hE).2 ((ht d hd).const_mul B))
  have hn (y : ℝ) : 0 ≤ G y :=
    add_nonneg (mul_nonneg hK.le (le_min zero_le_one (sq_nonneg _)))
      (indicator_nonneg (fun z _ => mul_nonneg hB.le (by positivity)) _)
  refine ⟨G, hi, hn, ?_⟩
  filter_upwards [hb, htail] with n hn₁ hn₂ x hx y
  have hp : 0 ≤ killedPower q x := Real.rpow_nonneg (le_max_left _ _) _
  by_cases hy : y ∈ E
  · have hh := hn₂ x hx y
    change ‖stableTestJump q n x y‖ ≤ _ at hh
    refine hh.trans ?_
    have h₁ : B * (1 + killedPower q x + |y| ^ q) ≤
        (1 + killedPower q x) * (B * (1 + |y| ^ q)) := by
      nlinarith [mul_nonneg (mul_nonneg hp (Real.rpow_nonneg (abs_nonneg y) q)) hB.le]
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    change _ ≤ K * min 1 (y ^ 2) + _
    rw [indicator_of_mem hy]
    exact le_add_of_nonneg_left (mul_nonneg hK.le (le_min zero_le_one (sq_nonneg _)))
  · have hy' : |y| ≤ d := le_of_not_gt hy
    have hu : |y| ≤ 1 := hy'.trans (min_le_right _ _)
    have hsq : y ^ 2 ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
    rw [stableTestJump, indicator_of_mem (show y ∈ Icc (-1 : ℝ) 1 from abs_le.mp hu)]
    have hh := hn₁ x hx y (hy'.trans (min_le_left _ _))
    refine hh.trans ?_
    change K * y ^ 2 ≤ _ * (K * min 1 (y ^ 2) + E.indicator _ y)
    rw [min_eq_right hsq, indicator_of_notMem hy, add_zero]
    exact le_mul_of_one_le_left (mul_nonneg hK.le (sq_nonneg _)) (by linarith)

theorem integrable_compensatedKilledPower_of_tail {M : Measure ℝ} {q x : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) (hx : 0 < x)
    (hm : Integrable (fun y : ℝ => min 1 (y ^ 2)) M)
    (ht : ∀ d > 0, IntegrableOn (fun y : ℝ => 1 + |y| ^ q) {y | d < |y|} M) :
    Integrable (compensatedKilledPower q x) M := by
  obtain ⟨G, hG, _, hb⟩ := stableTestJump_envelope hq hx hm ht
  apply (hG.const_mul (1 + killedPower q x)).mono' (measurable_compensatedKilledPower q x).aestronglyMeasurable
  exact ae_of_all _ fun y => le_of_tendsto
    ((tendsto_compensatedStablePowerTest hq.1 hx y).norm)
    (hb.mono fun _ h => h x le_rfl y)

/-- For a pure-jump triple, the smooth generators converge to the compensated
power integral and are dominated by the polynomial weight used in Dynkin's formula. -/
theorem stablePowerTest_generator_limit (c : RealLevyTriple) (hc : IsValidRealLevyTriple c)
    (hσ : c.σ = 0) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (ht : ∀ d > 0, IntegrableOn (fun y : ℝ => 1 + |y| ^ q) {y | d < |y|} c.Pi) :
    (∀ x > 0, Tendsto (fun n => levyGenerator c (stablePowerTest q n) x) atTop
      (𝓝 (c.b * (q * x ^ (q - 1)) + ∫ y, compensatedKilledPower q x y ∂c.Pi))) ∧
    ∀ a > 0, ∃ B > 0, ∀ᶠ n in atTop, ∀ x > a,
      ‖levyGenerator c (stablePowerTest q n) x‖ ≤ B * (1 + killedPower q x) := by
  have he (n : ℕ) (x : ℝ) :
      levyGenerator c (stablePowerTest q n) x =
        c.b * deriv (stablePowerTest q n) x + ∫ y, stableTestJump q n x y ∂c.Pi := by
    simp [levyGenerator, hσ, stableTestJump]
  constructor
  · intro x hx
    obtain ⟨G, hG, _, hb⟩ := stableTestJump_envelope hq hx hc.2.2.2 ht
    have hI : Tendsto (fun n => ∫ y, stableTestJump q n x y ∂c.Pi) atTop
        (𝓝 (∫ y, compensatedKilledPower q x y ∂c.Pi)) :=
      tendsto_integral_filter_of_dominated_convergence (fun y => (1 + killedPower q x) * G y)
        (Eventually.of_forall fun n => (measurable_stableTestJump q n x).aestronglyMeasurable)
        (hb.mono fun n hn => ae_of_all _ (hn x le_rfl)) (hG.const_mul _)
        (ae_of_all _ (tendsto_compensatedStablePowerTest hq.1 hx))
    have hD : Tendsto (fun n => deriv (stablePowerTest q n) x) atTop (𝓝 (q * x ^ (q - 1))) := by
      refine tendsto_const_nhds.congr' ((stablePowerTest_eventuallyEq (q := q) hx).mono fun n hn => ?_)
      have hh : killedPower q =ᶠ[𝓝 x] fun y => y ^ q := by
        filter_upwards [lt_mem_nhds hx] with y hy
        simp only [killedPower, max_eq_right hy.le]
      change q * x ^ (q - 1) = deriv (stablePowerTest q n) x
      rw [hn.deriv_eq, hh.deriv_eq, Real.deriv_rpow_const]
    simpa only [he] using (hD.const_mul c.b).add hI
  · intro a ha
    obtain ⟨G, hG, hn, hb⟩ := stableTestJump_envelope hq ha hc.2.2.2 ht
    obtain ⟨K, hK, hd⟩ := stablePowerTest_deriv_bounds hq.2 ha
    let B := ‖c.b‖ * K + (∫ y, G y ∂c.Pi) + 1
    have h0 := integral_nonneg (f := G) hn (μ := c.Pi)
    refine ⟨B, by dsimp [B]; positivity, ?_⟩
    filter_upwards [hb, hd] with n hn₁ hn₂ x hx
    have hp : 0 ≤ killedPower q x := Real.rpow_nonneg (le_max_left _ _) _
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have hI := norm_integral_le_of_norm_le (hG.const_mul (1 + killedPower q x))
      (ae_of_all _ (hn₁ x hx.le))
    rw [integral_const_mul] at hI
    rw [norm_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hn₂ x hx.le).1 (norm_nonneg _)) hI).trans ?_
    rw [mul_comm B]
    dsimp only [B]
    rw [mul_add, mul_add]
    exact (add_le_add (le_mul_of_one_le_left (mul_nonneg (norm_nonneg c.b) hK.le)
      (by linarith)) le_rfl).trans (le_add_of_nonneg_right (by positivity))

end GrowthFragmentationMartingales.P52
