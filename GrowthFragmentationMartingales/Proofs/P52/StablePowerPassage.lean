/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StableBarrierLimit
public import GrowthFragmentationMartingales.Proofs.P52.StablePowerDomination
public import GrowthFragmentationMartingales.Proofs.P52.LiveHistory

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ZeroAtInfty
open BGW.StableTrees BGW.Probability.Feller BGW.Probability.Levy

namespace GrowthFragmentationMartingales.P52

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Path} {θ ρ C : ℝ}

set_option maxHeartbeats 850000 in
/-- The localized stable power balance follows from pointwise convergence and a
polynomial bound for the smooth generators on the live half-line. -/
theorem stable_power_barrier_of_generator_limit (hX : IsStableProcess θ ρ C X μ)
    (hC : 0 < C) (hphase : |θ * (1 / 2 - ρ)| < 1 / 2)
    (S : C0FellerSemigroup ℝ) (hS : ∀ t f x, S.op t f x = ∫ w, f (x + X w t) ∂μ)
    (A : C₀(ℝ, ℝ) → C₀(ℝ, ℝ)) (hA : IsGeneratorCoreOn S A levyCore)
    {q k a : ℝ} (hq : 0 < q) (hqθ : q < θ) (hk : 0 < k) (ha : a ∈ Ioo (0 : ℝ) 1)
    (T : ℝ≥0)
    (hlim : ∀ y > a, Tendsto (fun n => A (stablePowerTest q n) y) atTop (𝓝 (-k * y ^ (q - θ))))
    (hb : ∃ K > 0, ∀ᶠ n in atTop, ∀ y > a,
      ‖A (stablePowerTest q n) y‖ ≤ K * (1 + killedPower q y)) :
    let L := stableBarrierMoment hX a q T + ENNReal.ofReal k *
      (∫⁻ t in Ioc (0 : ℝ) (T : ℝ), stableBarrierMoment hX a (q - θ) t.toNNReal)
    L ≤ 1 ∧ 1 ≤ L + ENNReal.ofReal (a ^ q) := by
  let := hX.isProbabilityMeasure
  let τ := stableCappedPassage hX 1 a T
  let Y (w : Ω) := 1 + X w (τ w)
  let YT (w : Ω) := 1 + X w T
  let P (w : Ω) := killedPower q (Y w)
  let R (w : Ω) := (stableAlive hX (1 - a) T).indicator (fun z => killedPower q (YT z)) w
  have hmY : Measurable Y :=
    (measurable_stableValue_joint hX 1).comp ((measurable_stableCappedPassage hX 1 a T).prodMk measurable_id)
  have hcase := ae_stableCappedPassage_cases hX (hq.trans hqθ) hC hphase ha.2 T
  have hPR : ∀ᵐ w ∂μ, R w ≤ P w ∧ P w ≤ R w + a ^ q := by
    filter_upwards [hcase] with w hw
    rcases hw with ⟨hl, ht⟩ | ⟨hl, hy⟩
    · have he : Y w = YT w := by change 1 + X w (τ w) = _; rw [show τ w = T from ht]
      simp only [R, indicator_of_mem hl, P, he, le_refl, true_and]
      linarith [Real.rpow_nonneg ha.1.le q]
    · have hya : Y w ≤ a := hy
      simp only [R, indicator_of_notMem hl, P, zero_add]
      exact ⟨Real.rpow_nonneg (le_max_left _ _) _,
        Real.rpow_le_rpow (le_max_left _ _) (max_le ha.1.le hya) hq.le⟩
  have hR : Integrable R μ :=
    (integrable_stable_killedPower hX hC hq hqθ T).indicator (measurableSet_stableAlive hX (1 - a) T)
  have hPnonneg (w : Ω) : 0 ≤ P w := Real.rpow_nonneg (le_max_left _ _) _
  have hP : Integrable P μ := (hR.add (integrable_const (a ^ q))).mono'
    ((measurable_killedPower q).comp hmY).aestronglyMeasurable
    (hPR.mono fun w hw => by
      change ‖P w‖ ≤ R w + a ^ q
      rw [Real.norm_of_nonneg (hPnonneg w)]
      exact hw.2)
  have hterm : Tendsto (fun n => ∫ w, stablePowerTest q n (Y w) ∂μ) atTop (𝓝 (∫ w, P w ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence P
      (Eventually.of_forall fun n => ((stablePowerTest q n).continuous.measurable.comp hmY).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun w => ?_) hP
      (ae_of_all _ fun w => stablePowerTest_tendsto hq (Y w))
    obtain ⟨hn, hu⟩ := stablePowerTest_bounds q n (Y w)
    simpa only [Real.norm_of_nonneg hn] using hu
  let V := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  let E := {p : ℝ × Ω | p.2 ∈ stableAlive hX (1 - a) p.1.toNNReal}
  let Z (p : ℝ × Ω) := 1 + X p.2 p.1.toNNReal
  let D (p : ℝ × Ω) := E.indicator (fun p => k * Z p ^ (q - θ)) p
  let Dn (n : ℕ) (p : ℝ × Ω) := E.indicator (fun p => -(A (stablePowerTest q n)) (Z p)) p
  let mapTime (p : ℝ × Ω) : ℝ≥0 × Ω := (p.1.toNNReal, p.2)
  have hmap : Measurable mapTime :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  have hE : MeasurableSet E := hmap (measurable_stableAlive_joint hX (1 - a))
  have hZ : Measurable Z := (measurable_stableValue_joint hX 1).comp hmap
  have hny {p : ℝ × Ω} (hp : p ∈ E) : a < Z p := by
    have hh := stableAlive_size_pos hX (show p.2 ∈ stableAlive hX (1 - a) p.1.toNNReal from hp)
    change a < 1 + X p.2 p.1.toNNReal
    linarith
  have hDn (n : ℕ) : Measurable (Dn n) :=
    ((A (stablePowerTest q n)).continuous.measurable.comp hZ).neg.indicator hE
  have hD : Measurable D := ((hZ.pow_const _).const_mul k).indicator hE
  have hnD (p : ℝ × Ω) : 0 ≤ D p := by
    by_cases hp : p ∈ E
    · rw [show D p = _ from indicator_of_mem hp _]
      exact mul_nonneg hk.le (Real.rpow_nonneg ((ha.1.trans (hny hp)).le) _)
    · rw [show D p = _ from indicator_of_notMem hp _]
  have hpt (p : ℝ × Ω) : Tendsto (fun n => Dn n p) atTop (𝓝 (D p)) := by
    by_cases hp : p ∈ E
    · have he (n : ℕ) : Dn n p = -(A (stablePowerTest q n)) (Z p) := indicator_of_mem hp _
      rw [show D p = _ from indicator_of_mem hp _]
      simp only [he]
      simpa only [neg_mul, neg_neg] using (hlim (Z p) (hny hp)).neg
    · have he (n : ℕ) : Dn n p = 0 := indicator_of_notMem hp _
      simp only [he, show D p = 0 from indicator_of_notMem hp _]
      exact tendsto_const_nhds
  obtain ⟨B, hB, hbound⟩ := hb
  have hdom : Integrable (fun p => B * (1 + killedPower q (Z p))) (V.prod μ) :=
    ((integrable_const 1).add (integrable_stable_killedPower_time hX hC hq hqθ T)).const_mul _
  have hdb : ∀ᶠ n in atTop, ∀ p : ℝ × Ω, ‖Dn n p‖ ≤ B * (1 + killedPower q (Z p)) := by
    filter_upwards [hbound] with n hn p
    by_cases hp : p ∈ E
    · rw [show Dn n p = _ from indicator_of_mem hp _, norm_neg]
      exact hn _ (hny hp)
    · rw [show Dn n p = 0 from indicator_of_notMem hp _, norm_zero]
      have hp0 : 0 ≤ killedPower q (Z p) := Real.rpow_nonneg (le_max_left _ _) _
      exact mul_nonneg hB.le (by linarith)
  have hdi : Integrable D (V.prod μ) := hdom.mono' hD.aestronglyMeasurable
    (ae_of_all _ fun p => le_of_tendsto (hpt p |>.norm) (hdb.mono fun _ h => h p))
  have hDint : Tendsto (fun n => ∫ p, Dn n p ∂(V.prod μ)) atTop (𝓝 (∫ p, D p ∂(V.prod μ))) :=
    tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun n => (hDn n).aestronglyMeasurable)
      (hdb.mono fun _ h => ae_of_all _ h) hdom (ae_of_all _ hpt)
  have hd (n : ℕ) : (∫ w, stablePowerTest q n (Y w) ∂μ) + (∫ p, Dn n p ∂(V.prod μ)) =
      stablePowerTest q n 1 := by
    have hdi' : Integrable (Dn n) (V.prod μ) :=
      (integrable_const ‖A (stablePowerTest q n)‖).mono' (hDn n).aestronglyMeasurable
        (ae_of_all _ fun p => by
          by_cases hp : p ∈ E
          · rw [show Dn n p = _ from indicator_of_mem hp _, norm_neg]
            exact (A (stablePowerTest q n)).toBCF.norm_coe_le_norm _
          · rw [show Dn n p = 0 from indicator_of_notMem hp _, norm_zero]
            exact norm_nonneg _)
    have he (t : ℝ) : ∫ w, Dn n (t,w) ∂μ =
        -(∫ w in stableAlive hX (1 - a) t.toNNReal, A (stablePowerTest q n) (1 + X w t.toNNReal) ∂μ) := by
      change (∫ w, (stableAlive hX (1 - a) t.toNNReal).indicator
        (fun w => -(A (stablePowerTest q n)) (1 + X w t.toNNReal)) w ∂μ) = _
      rw [integral_indicator (measurableSet_stableAlive hX (1 - a) _), integral_neg]
    rw [integral_prod _ hdi']
    simp_rw [he]
    rw [integral_neg, stable_continuous_dynkin hX (hq.trans hqθ) hC hphase S hS A hA
      (stablePowerTest_mem_core q n) ha.2 T]
    ring
  have heq : (∫ w, P w ∂μ) + (∫ p, D p ∂(V.prod μ)) = 1 := by
    refine tendsto_nhds_unique ((hterm.add hDint).congr hd) ?_
    simpa only [killedPower, max_eq_right zero_le_one, Real.one_rpow] using stablePowerTest_tendsto hq 1
  have hRreal : ENNReal.ofReal (∫ w, R w ∂μ) = stableBarrierMoment hX a q T := by
    rw [ofReal_integral_eq_lintegral_ofReal hR (ae_of_all _ fun w =>
      indicator_nonneg (fun _ _ => Real.rpow_nonneg (le_max_left _ _) _) _)]
    unfold stableBarrierMoment
    rw [← lintegral_indicator (measurableSet_stableAlive hX (1 - a) T)]
    apply lintegral_congr
    intro w
    by_cases hw : w ∈ stableAlive hX (1 - a) T
    · have hpos : 0 ≤ YT w := by
        have hh := stableAlive_size_pos hX hw
        dsimp [YT]
        linarith [ha.1]
      simp only [R, indicator_of_mem hw, killedPower, max_eq_right hpos]
      rfl
    · simp only [R, indicator_of_notMem hw, ENNReal.ofReal_zero]
  have hDreal : ENNReal.ofReal (∫ p, D p ∂(V.prod μ)) = ENNReal.ofReal k *
      (∫⁻ t in Ioc (0 : ℝ) (T : ℝ), stableBarrierMoment hX a (q - θ) t.toNNReal) := by
    have hm : Measurable (fun t : ℝ => stableBarrierMoment hX a (q - θ) t.toNNReal) :=
      (measurable_stableBarrierMoment hX _ _).comp measurable_real_toNNReal
    rw [ofReal_integral_eq_lintegral_ofReal hdi (ae_of_all _ hnD), lintegral_prod _ hD.ennreal_ofReal.aemeasurable,
      ← lintegral_const_mul _ hm]
    apply lintegral_congr
    intro t
    unfold stableBarrierMoment
    rw [← lintegral_indicator (measurableSet_stableAlive hX (1 - a) _),
      ← lintegral_const_mul _ (((((hX.measurable t.toNNReal).const_add 1).pow_const _).ennreal_ofReal).indicator
        (measurableSet_stableAlive hX (1 - a) _))]
    apply lintegral_congr
    intro w
    by_cases hw : w ∈ stableAlive hX (1 - a) t.toNNReal
    · rw [show D (t,w) = _ from indicator_of_mem (show (t,w) ∈ E from hw) _,
        indicator_of_mem hw, ENNReal.ofReal_mul hk.le]
    · rw [show D (t,w) = _ from indicator_of_notMem (show (t,w) ∉ E from hw) _,
        indicator_of_notMem hw, ENNReal.ofReal_zero, mul_zero]
  have hlow := integral_mono_ae hR hP (hPR.mono fun _ h => h.1)
  have hupp := integral_mono_ae hP (hR.add (integrable_const (a ^ q))) (hPR.mono fun _ h => h.2)
  change (∫ w, P w ∂μ) ≤ ∫ w, R w + a ^ q ∂μ at hupp
  rw [integral_add hR (integrable_const _), integral_const] at hupp
  simp at hupp
  have hRn : 0 ≤ ∫ w, R w ∂μ := integral_nonneg fun _ => indicator_nonneg
    (fun _ _ => Real.rpow_nonneg (le_max_left _ _) _) _
  have hDn' : 0 ≤ ∫ p, D p ∂(V.prod μ) := integral_nonneg hnD
  dsimp only
  rw [← hRreal, ← hDreal, ← ENNReal.ofReal_add hRn hDn']
  refine ⟨?_, ?_⟩
  · rw [← ENNReal.ofReal_one, ← heq]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [← ENNReal.ofReal_add (add_nonneg hRn hDn') (Real.rpow_nonneg ha.1.le _),
      ← ENNReal.ofReal_one, ← heq]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The remaining analytic input for the unweighted stopped power balance is convergence
of the smooth generators on positive half-lines, with a polynomial domination. -/
theorem stable_power_balance_of_generator_limit (hX : IsStableProcess θ ρ C X μ)
    (hC : 0 < C) (hphase : |θ * (1 / 2 - ρ)| < 1 / 2)
    (S : C0FellerSemigroup ℝ) (hS : ∀ t f x, S.op t f x = ∫ w, f (x + X w t) ∂μ)
    (A : C₀(ℝ, ℝ) → C₀(ℝ, ℝ)) (hA : IsGeneratorCoreOn S A levyCore)
    {q k : ℝ} (hq : 0 < q) (hqθ : q < θ) (hk : 0 < k)
    (hlim : ∀ y > 0, Tendsto (fun n => A (stablePowerTest q n) y) atTop (𝓝 (-k * y ^ (q - θ))))
    (hb : ∀ a > 0, ∃ K > 0, ∀ᶠ n in atTop, ∀ y > a,
      ‖A (stablePowerTest q n) y‖ ≤ K * (1 + killedPower q y))
    (T : ℝ≥0) :
    powerMoment q (stableWeightedLaw hX 0 T 1) + ENNReal.ofReal k *
        (∫⁻ t in Icc (0 : ℝ) (T : ℝ),
          powerMoment (q - θ) (stableWeightedLaw hX 0 t.toNNReal 1)) = 1 :=
  stable_power_balance_of_barriers hX hq T (fun a ha =>
    stable_power_barrier_of_generator_limit hX hC hphase S hS A hA hq hqθ hk ha T
      (fun y hy => hlim y (ha.1.trans hy)) (hb a ha.1))

end GrowthFragmentationMartingales.P52
