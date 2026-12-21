/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StableContinuousDynkin
public import GrowthFragmentationMartingales.Proofs.P52.StableOccupationBridge

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open BGW.StableTrees

namespace GrowthFragmentationMartingales.P52

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Path} {θ ρ C : ℝ}

/-- The terminal stable power moment before passage below the lower barrier. -/
@[expose] noncomputable def stableBarrierMoment (hX : IsStableProcess θ ρ C X μ)
    (a q : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ w in stableAlive hX (1 - a) t, ENNReal.ofReal ((1 + X w t) ^ q) ∂μ

theorem measurable_stableBarrierMoment (hX : IsStableProcess θ ρ C X μ) (a q : ℝ) :
    Measurable (stableBarrierMoment hX a q) := by
  let := hX.isProbabilityMeasure
  let J (p : ℝ≥0 × Ω) := ENNReal.ofReal ((1 + X p.2 p.1) ^ q)
  have hJ : Measurable J := ((measurable_stableValue_joint hX 1).pow_const q).ennreal_ofReal
  let E := {p : ℝ≥0 × Ω | p.2 ∈ stableAlive hX (1 - a) p.1}
  have he (t : ℝ≥0) :
      stableBarrierMoment hX a q t = ∫⁻ w, E.indicator J (t, w) ∂μ := by
    rw [stableBarrierMoment, ← lintegral_indicator (measurableSet_stableAlive hX (1 - a) t)]
    rfl
  rw [funext he]
  exact (hJ.indicator (measurable_stableAlive_joint hX (1 - a))).lintegral_prod_right'

theorem stableBarrierMoment_antitone (hX : IsStableProcess θ ρ C X μ) (q : ℝ) (t : ℝ≥0) :
    Antitone (fun a => stableBarrierMoment hX a q t) := by
  intro a b hab
  apply lintegral_mono_set
  intro w hw
  change 0 < 1 - b + runningInfLoc (stableCadlagPath hX w) t at hw
  change 0 < 1 - a + runningInfLoc (stableCadlagPath hX w) t
  linarith

private noncomputable def barrierSequence (n : ℕ) : ℝ := ((n : ℝ) + 2)⁻¹

private theorem barrierSequence_mem (n : ℕ) : barrierSequence n ∈ Ioo (0 : ℝ) 1 :=
  ⟨by unfold barrierSequence; positivity, by
    unfold barrierSequence
    exact inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

private theorem tendsto_barrierSequence : Tendsto barrierSequence atTop (𝓝 0) := by
  unfold barrierSequence
  exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop

private theorem barrierSequence_anti : Antitone barrierSequence := by
  intro i j hij
  unfold barrierSequence
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)

private theorem iSup_stableBarrierMoment (hX : IsStableProcess θ ρ C X μ) (q : ℝ) (t : ℝ≥0) :
    (⨆ n, stableBarrierMoment hX (barrierSequence n) q t) =
      powerMoment q (stableWeightedLaw hX 0 t 1) := by
  classical
  let E (a : ℝ) := stableAlive hX (1 - a) t
  let F (w : Ω) := ENNReal.ofReal ((1 + X w t) ^ q)
  have he : (⋃ n, E (barrierSequence n)) = stableAlive hX 1 t := by
    ext w
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      change 0 < 1 - barrierSequence n + runningInfLoc (stableCadlagPath hX w) t at hn
      change 0 < 1 + runningInfLoc (stableCadlagPath hX w) t
      linarith [(barrierSequence_mem n).1]
    · intro hw
      have hw' : 0 < 1 + runningInfLoc (stableCadlagPath hX w) t := hw
      obtain ⟨n, hn⟩ := ((tendsto_barrierSequence.eventually (gt_mem_nhds hw')).exists)
      refine ⟨n, ?_⟩
      change 0 < 1 - barrierSequence n + runningInfLoc (stableCadlagPath hX w) t
      linarith
  have hm : Monotone (fun n => E (barrierSequence n)) := by
    intro i j hij w hw
    change 0 < 1 - barrierSequence i + runningInfLoc (stableCadlagPath hX w) t at hw
    change 0 < 1 - barrierSequence j + runningInfLoc (stableCadlagPath hX w) t
    linarith [barrierSequence_anti hij]
  rw [powerMoment, lintegral_stableKilledLaw hX t 1 (by fun_prop), ← he]
  exact (setLIntegral_iUnion_of_directed F hm.directed_le).symm

set_option maxHeartbeats 500000 in
/-- An occupation identity stopped at positive barriers with an error bounded by the
payoff at the barrier gives the full killed moment balance as the barrier tends to zero. -/
theorem stable_power_balance_of_barriers (hX : IsStableProcess θ ρ C X μ) {q k : ℝ}
    (hq : 0 < q) (T : ℝ≥0)
    (hbar : ∀ a ∈ Ioo (0 : ℝ) 1,
      let L := stableBarrierMoment hX a q T + ENNReal.ofReal k *
        (∫⁻ t in Ioc (0 : ℝ) (T : ℝ), stableBarrierMoment hX a (q - θ) t.toNNReal)
      L ≤ 1 ∧ 1 ≤ L + ENNReal.ofReal (a ^ q)) :
    powerMoment q (stableWeightedLaw hX 0 T 1) + ENNReal.ofReal k *
        (∫⁻ t in Icc (0 : ℝ) (T : ℝ),
          powerMoment (q - θ) (stableWeightedLaw hX 0 t.toNNReal 1)) = 1 := by
  let m (n : ℕ) := stableBarrierMoment hX (barrierSequence n) q T
  let V (n : ℕ) := ∫⁻ t in Ioc (0 : ℝ) (T : ℝ),
    stableBarrierMoment hX (barrierSequence n) (q - θ) t.toNNReal
  let L (n : ℕ) := m n + ENNReal.ofReal k * V n
  have hm : Monotone m := fun _ _ h => stableBarrierMoment_antitone hX q T (barrierSequence_anti h)
  have hV : Monotone V := fun _ _ h => lintegral_mono fun _ =>
    stableBarrierMoment_antitone hX _ _ (barrierSequence_anti h)
  have hlim₀ := tendsto_atTop_iSup hm
  have hlim₁ := tendsto_atTop_iSup hV
  have hlim := hlim₀.add (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal k) hlim₁ (Or.inr ENNReal.ofReal_ne_top))
  have hs : (⨆ n, V n) = ∫⁻ t in Ioc (0 : ℝ) (T : ℝ),
      powerMoment (q - θ) (stableWeightedLaw hX 0 t.toNNReal 1) := by
    let F (n : ℕ) (t : ℝ) := stableBarrierMoment hX (barrierSequence n) (q - θ) t.toNNReal
    have hmF (n : ℕ) : Measurable (F n) :=
      (measurable_stableBarrierMoment hX _ _).comp measurable_real_toNNReal
    have hmono : Monotone F := fun _ _ hij _ =>
      stableBarrierMoment_antitone hX _ _ (barrierSequence_anti hij)
    calc
      _ = ∫⁻ t in Ioc (0 : ℝ) (T : ℝ), ⨆ n, F n t :=
        (lintegral_iSup hmF hmono).symm
      _ = _ := lintegral_congr fun t => iSup_stableBarrierMoment hX _ t.toNNReal
  have hL : Tendsto L atTop (𝓝 (powerMoment q (stableWeightedLaw hX 0 T 1) +
      ENNReal.ofReal k * (∫⁻ t in Ioc (0 : ℝ) (T : ℝ),
        powerMoment (q - θ) (stableWeightedLaw hX 0 t.toNNReal 1)))) := by
    have hm' : (⨆ n, m n) = powerMoment q (stableWeightedLaw hX 0 T 1) :=
      iSup_stableBarrierMoment hX q T
    rw [← hm', ← hs]
    exact hlim
  have hz : Tendsto (fun n => ENNReal.ofReal (barrierSequence n ^ q)) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ => r ^ q) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr hq.le)
    simpa only [Function.comp_def, Real.zero_rpow hq.ne', ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hc.tendsto.comp tendsto_barrierSequence)
  have hcc : volume.restrict (Icc (0 : ℝ) (T : ℝ)) = volume.restrict (Ioc 0 (T : ℝ)) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  rw [hcc]
  apply le_antisymm
  · exact le_of_tendsto hL (Eventually.of_forall fun n => (hbar _ (barrierSequence_mem n)).1)
  · have hh := ge_of_tendsto (hL.add hz)
      (Eventually.of_forall fun n => (hbar _ (barrierSequence_mem n)).2)
    rwa [add_zero] at hh

end GrowthFragmentationMartingales.P52
