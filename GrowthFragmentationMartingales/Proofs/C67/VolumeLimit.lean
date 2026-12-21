/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.VolumeLaplace

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
open BGW.StableTrees.Attraction.LaplaceExpansion

namespace GrowthFragmentationMartingales.C67

theorem tendsto_one_sub_exp_neg_div :
    Tendsto (fun u : ℝ => (1 - Real.exp (-u)) / u) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun u : ℝ => 1 - Real.exp (-u)) 1 0 := by
    simpa [Pi.sub_def] using (hasDerivAt_const (0 : ℝ) (c := (1 : ℝ))).sub ((hasDerivAt_id (0 : ℝ)).neg.exp)
  simpa [div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right

/-- The pointed disk leaf-count transform has the positive stable Laplace
limit at the volume scale. The full vertex count differs by one. -/
theorem tendsto_mobileForest_transform {q : ℕ → ℝ≥0} {c γ θ z : ℝ}
    (hq : IsWeightClass q c γ θ) (hz : 0 < z) :
    let a := θ + 1 / 2
    let μ := P61.mobileOffspring q γ hq
    Tendsto (fun n : ℕ =>
      (P64.leafTransform μ (ENNReal.ofReal (Real.exp (-z / ((n : ℝ) + 1) ^ a)))).toReal ^
        (n + 1)) atTop
      (𝓝 (Real.exp (-((z * (μ 0).toReal / offspringLaplaceCoeff c a) ^ (1 / a))))) := by
  intro a μ
  let R (n : ℕ) := (n : ℝ) + 1
  let v (n : ℕ) := z / R n ^ a
  let s (n : ℕ) := ENNReal.ofReal (Real.exp (-v n))
  let T (n : ℕ) := (P64.leafTransform μ (s n)).toReal
  let u (n : ℕ) := -Real.log (T n)
  let K := offspringLaplaceCoeff c a
  let L (n : ℕ) := centeredLaplace (BGW.StableTrees.stepLaw μ) (u n) - 1
  have ha₁ : 1 < a := by dsimp [a]; linarith [hq.2.2.2.1]
  have ha₂ : a < 2 := by dsimp [a]; linarith [hq.2.2.2.2.1]
  have ha : 0 < a := by linarith
  have hK : 0 < K := offspringLaplaceCoeff_pos hq.2.1 ha₁ ha₂
  have hR₀ (n : ℕ) : 0 < R n := by unfold R; positivity
  have hRp (n : ℕ) : 0 < R n ^ a := Real.rpow_pos_of_pos (hR₀ n) a
  have hR : Tendsto R atTop atTop := by
    simpa [R, Nat.cast_add, Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hv₀ (n : ℕ) : 0 < v n := div_pos hz (hRp n)
  have hv : Tendsto v atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hv₀⟩
    exact tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop ha).comp hR)
  have hs₀ (n : ℕ) : 0 < s n := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hs₁ (n : ℕ) : s n < 1 := by
    change ENNReal.ofReal (Real.exp (-v n)) < 1
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hv₀ n)))
  have hs : Tendsto s atTop (𝓝 1) := by
    have hvlim := (tendsto_nhdsWithin_iff.mp hv).1
    simpa [s, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp hvlim.neg)
  have ht := P64.tendsto_leafTransform_one hq (fun n => (hs₁ n).le) hs
  have hT : Tendsto T atTop (𝓝 1) := by
    simpa [T, μ, Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
  have hT₀ (n : ℕ) : 0 < T n := ENNReal.toReal_pos
    (leafTransform_pos hq (hs₀ n)).ne'
    (ne_top_of_lt ((P64.leafTransform_lt_one hq (hs₁ n)).trans ENNReal.one_lt_top))
  have hT₁ (n : ℕ) : T n < 1 := by
    have hW := P64.leafTransform_lt_one hq (hs₁ n)
    simpa [T] using (ENNReal.toReal_lt_toReal
      (ne_top_of_lt (hW.trans ENNReal.one_lt_top)) ENNReal.one_ne_top).mpr hW
  have hu₀ (n : ℕ) : 0 < u n := neg_pos.mpr (Real.log_neg (hT₀ n) (hT₁ n))
  have hu : Tendsto u atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [u] using (hT.log one_ne_zero).neg,
      Eventually.of_forall hu₀⟩
  have hratio : Tendsto (fun n => L n / u n ^ a) atTop (𝓝 K) :=
    (tendsto_offspringLaplace_ratio hq).comp hu
  have hdeficit : Tendsto (fun n => R n ^ a * (1 - (s n).toReal)) atTop (𝓝 z) := by
    have hh := (tendsto_one_sub_exp_neg_div.comp hv).const_mul z
    rw [mul_one] at hh
    apply hh.congr
    intro n
    change z * ((1 - Real.exp (-v n)) / v n) = R n ^ a * (1 - (s n).toReal)
    rw [show s n = ENNReal.ofReal (Real.exp (-v n)) from rfl,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    unfold v
    field_simp [(hRp n).ne', hz.ne']
  have hnum := hdeficit.const_mul (μ 0).toReal
  have hden := hT.mul hratio
  rw [one_mul] at hden
  have hscaled : Tendsto (fun n => (R n * u n) ^ a) atTop
      (𝓝 (z * (μ 0).toReal / K)) := by
    rw [mul_comm z]
    apply (hnum.div hden hK.ne').congr'
    filter_upwards [hden.eventually_ne hK.ne'] with n hn
    have he := leafTransform_centeredLaplace_balance hq (hs₀ n) (hs₁ n)
    change T n * L n = (μ 0).toReal * (1 - (s n).toReal) at he
    change (μ 0).toReal * (R n ^ a * (1 - (s n).toReal)) / (T n * (L n / u n ^ a)) =
      (R n * u n) ^ a
    have hLn : L n ≠ 0 := fun hz => hn (by rw [hz, zero_div, mul_zero])
    rw [mul_left_comm, ← he, Real.mul_rpow (hR₀ n).le (hu₀ n).le]
    field_simp [(hT₀ n).ne', hLn, (Real.rpow_pos_of_pos (hu₀ n) a).ne']
  have hroot := hscaled.rpow_const (p := 1 / a) (Or.inr (one_div_nonneg.mpr ha.le))
  have hm : Tendsto (fun n => R n * u n) atTop (𝓝 ((z * (μ 0).toReal / K) ^ (1 / a))) := by
    apply hroot.congr
    intro n
    rw [← Real.rpow_mul (mul_nonneg (hR₀ n).le (hu₀ n).le),
      mul_one_div, div_self ha.ne', Real.rpow_one]
  have hfinal : Tendsto (fun n => T n ^ (n + 1)) atTop
      (𝓝 (Real.exp (-((z * (μ 0).toReal / K) ^ (1 / a))))) := by
    apply (Real.continuous_exp.continuousAt.tendsto.comp hm.neg).congr
    intro n
    change Real.exp (-(R n * u n)) = T n ^ (n + 1)
    change Real.exp (-(R n * -Real.log (T n))) = T n ^ (n + 1)
    rw [show -(R n * -Real.log (T n)) = Real.log (T n) * R n by ring,
      Real.exp_mul, Real.exp_log (hT₀ n), show R n = ((n + 1 : ℕ) : ℝ) by simp [R],
      Real.rpow_natCast]
  simpa [T, s, v, R, K, neg_div] using hfinal

end GrowthFragmentationMartingales.C67
