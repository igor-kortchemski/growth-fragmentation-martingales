/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.MapStop
public import GrowthFragmentationMartingales.Proofs.T68.UnboundedInverse
public import GrowthFragmentationMartingales.Proofs.T68.ClockEndpoint

public section

open Filter Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.K4InverseSampling
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.T68W

open T68 T68R

private theorem tendsto_normalized_cutoff_thresholds {p : ℕ → ℕ}
    (hp : ∀ n, 0 < p n) (hpInf : Tendsto p atTop atTop) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n => (perimeterCutoff b (p n) : ℝ) / p n) atTop (𝓝 b) ∧
      Tendsto (fun n => ((perimeterCutoff b (p n) : ℝ) + 1) / p n) atTop (𝓝 b) := by
  have hpR : Tendsto (fun n => (p n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hpInf
  have hsmall : Tendsto (fun n => (1 : ℝ) / p n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hpR
  have h₁ (n : ℕ) : (perimeterCutoff b (p n) : ℝ) / p n ≤ b :=
    (div_le_iff₀ (Nat.cast_pos.mpr (hp n))).mpr (perimeterCutoff_le hb.le _)
  have h₂ (n : ℕ) : b ≤ ((perimeterCutoff b (p n) : ℝ) + 1) / p n :=
    (le_div_iff₀ (Nat.cast_pos.mpr (hp n))).mpr (Nat.lt_floor_add_one _).le
  have H (n : ℕ) :
      ((perimeterCutoff b (p n) : ℝ) + 1) / p n = (perimeterCutoff b (p n) : ℝ) / p n + 1 / p n :=
    add_div _ _ _
  have hlo : Tendsto (fun n => b - (1 : ℝ) / p n) atTop (𝓝 b) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := b)).sub hsmall
  have hhi : Tendsto (fun n => b + (1 : ℝ) / p n) atTop (𝓝 b) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := b)).add hsmall
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds ?_ h₁,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi h₂ ?_⟩
  · intro n
    linarith [h₂ n, H n]
  · intro n
    linarith [h₁ n, H n]

/-- The locally retained tagged coordinate, tested at every peeling
step and then evaluated on the layer clock. -/
@[expose] noncomputable def taggedStoppedLayerPath (θ b : ℝ) (p : ℕ)
    (h u : ℕ → ℕ) : Path :=
  sampledPath ((p : ℝ)^(θ-1)).toNNReal h
    (stoppedMeshValues (((perimeterCutoff b p : ℝ)+1) / p) ((perimeterCutoff b p : ℝ) / p)
      (fun i => (u i : ℝ) / p))

/-- The stopped tagged readout converges along moving integer cutoffs.
The drop test includes one half-perimeter for the glued edge. -/
theorem j1Tendsto_taggedStoppedMesh_at_moving_cutoffs
    {θ : ℝ} (hθ : 1 < θ) {p : ℕ → ℕ} (hp : ∀ n, 0 < p n) (hpInf : Tendsto p atTop atTop)
    {qtime speed : ℝ≥0} (ha : 0 < qtime) (hv : 0 < speed)
    {y : Path} {ζ : ℝ≥0∞} (hy : IsCadlag y)
    {u : ℕ → ℕ → ℝ} {h : ℕ → ℕ → ℕ} (hm : ∀ n, Monotone (h n))
    {b : ℝ} (hb : 0 < b) {K : ℕ → ℕ}
    (hK : Tendsto (fun n => (K n : ℝ) / p n) atTop (𝓝 b)) :
    let a n := ((p n : ℝ) * (p n : ℝ) ^ (θ-1)).toNNReal
    let Δ n := ((p n : ℝ) ^ (θ-1)).toNNReal
    let τ := lampertiTotal (-θ) y ζ / (qtime : ℝ≥0∞)
    let B := lampertiTotal (1-θ) y ζ / (speed : ℝ≥0∞)
    let X t := cellProcess (-θ) 1 y ζ (qtime*t)
    let Z t := cellProcess (1-θ) 1 y ζ (speed*t)
    IsCadlag X → RegularWatchCutoff b X → b < X 0 →
    J1Tendsto (fun n => meshPath (a n) (u n)) X →
    (∀ T ∈ beforeAbsorption τ,
      TendstoUniformlyOn (fun n => meshPath (a n) (fun i => (h n i : ℝ≥0) / Δ n))
        (calibratedHeight θ y qtime speed) atTop (Iic T)) →
    (B < ⊤ → SmallAfterEntrance u ∧ SmallBeforeAbsorption τ X) →
    J1Tendsto (fun n => sampledPath (Δ n) (h n)
      (stoppedMeshValues (((K n : ℝ) + 1) / p n)
        ((K n : ℝ) / p n) (u n)))
      (fun t : ℝ≥0 => if (t : ℝ≥0∞) < watchRetainedStop b b Z then Z t else 0) := by
  intro a Δ τ B X Z hX hreg hstart hu hclock htail
  obtain ⟨hcont,hmono,hzero⟩ := calibratedHeight_regular (θ := θ) (ζ := ζ) hy ha hv
  have hend := calibratedHeight_endpoint (θ := θ) (ζ := ζ) hy ha hv
  have hp0 (n : ℕ) : 0 < (p n : ℝ) := Nat.cast_pos.mpr (hp n)
  have he (n : ℕ) : (p n : ℝ) * (p n : ℝ) ^ (θ-1) = (p n : ℝ) ^ θ := by
    conv_rhs => rw [show θ = 1 + (θ-1) by ring,Real.rpow_add (hp0 n),Real.rpow_one]
  have haInf : Tendsto a atTop atTop := by
    simpa only [a,he,Function.comp_def] using Real.tendsto_toNNReal_atTop.comp
      ((tendsto_rpow_atTop (by linarith : 0 < θ)).comp (tendsto_natCast_atTop_atTop.comp hpInf))
  have hΔ : Tendsto Δ atTop atTop := Real.tendsto_toNNReal_atTop.comp
    ((tendsto_rpow_atTop (sub_pos.mpr hθ)).comp (tendsto_natCast_atTop_atTop.comp hpInf))
  have hap (n : ℕ) : 0 < a n := Real.toNNReal_pos.mpr
    (mul_pos (hp0 n) (Real.rpow_pos_of_pos (hp0 n) _))
  let d n := ((K n : ℝ) + 1) / p n
  let v n := (K n : ℝ) / p n
  have hdp (n : ℕ) : 0 < d n := div_pos (by positivity) (Nat.cast_pos.mpr (hp n))
  have hv' : Tendsto v atTop (𝓝 b) := hK
  have hd' : Tendsto d atTop (𝓝 b) := by
    have H := hK.add ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hpInf)
    simpa only [d, add_div, add_zero, Function.comp_def] using H
  let Y (t : ℝ≥0) := if (t : ℝ≥0∞) < watchRetainedStop b b X then X t else 0
  let clock := calibratedHeight θ y qtime speed
  have hJ : J1Tendsto (fun n => sampledPath (Δ n) (h n) (stoppedMeshValues (d n) (v n) (u n)))
      (inverseClockPath τ clock Y) := by
    by_cases hB : B < ⊤
    · exact j1Tendsto_sampledPath_stoppedMeshValues haInf hΔ hap hm hX hu hclock hcont hzero hmono hend
        (htail hB).1 (fun h => (htail h).2) hb hreg hstart hdp hd' hv'
    · have hG := j1Tendsto_erased_at_watchRetainedStop (f := fun n => meshPath (a n) (u n))
        (fun n => K4Clocks.isCadlag_natFloorPath (a n : ℝ) (a n).2 (u n)) hX hu hb hreg hstart hd' hv'
      have hY : J1Tendsto (fun n => meshPath (a n) (stoppedMeshValues (d n) (v n) (u n))) Y := by
        simpa only [meshPath_stoppedMeshValues,hap,hdp] using hG
      have hend' : IsClockEndpoint τ ⊤ clock := (top_unique (le_of_not_gt hB)) ▸ hend
      exact j1Tendsto_inverseSampling_unbounded haInf hΔ hm (isCadlag_eraseAt hX _) hY
        hclock hcont hzero hmono hend'
  have hZX : IsCadlag (inverseClockPath τ clock X) :=
    isCadlag_inverseClockPath hX hend hcont hzero hmono (fun h => (htail h).2)
  have he := inverseClockPath_watchRetainedStop hmono hcont hzero hX hZX hb
  have hz : inverseClockPath τ clock X = Z :=
    inverseClockPath_calibratedHeight (θ := θ) (ζ := ζ) hy ha hv
  change inverseClockPath τ clock Y =
    (fun t : ℝ≥0 => if (t : ℝ≥0∞) < watchRetainedStop b b (inverseClockPath τ clock X)
      then inverseClockPath τ clock X t else 0) at he
  rw [hz] at he
  rwa [he] at hJ

/-- The same stopped mesh readout applies to the infinite and pointed
tagged watches. Only a finite height lifetime requires an entrance tail. -/
theorem j1Tendsto_taggedStoppedMesh_of_calibratedHeight
    {θ : ℝ} (hθ : 1 < θ) {p : ℕ → ℕ} (hp : ∀ n, 0 < p n) (hpInf : Tendsto p atTop atTop)
    {qtime speed : ℝ≥0} (ha : 0 < qtime) (hv : 0 < speed)
    {y : Path} {ζ : ℝ≥0∞} (hy : IsCadlag y)
    {u : ℕ → ℕ → ℝ} {h : ℕ → ℕ → ℕ} (hm : ∀ n, Monotone (h n))
    {b : ℝ} (hb : 0 < b) :
    let a n := ((p n : ℝ) * (p n : ℝ) ^ (θ-1)).toNNReal
    let Δ n := ((p n : ℝ) ^ (θ-1)).toNNReal
    let τ := lampertiTotal (-θ) y ζ / (qtime : ℝ≥0∞)
    let B := lampertiTotal (1-θ) y ζ / (speed : ℝ≥0∞)
    let X t := cellProcess (-θ) 1 y ζ (qtime*t)
    let Z t := cellProcess (1-θ) 1 y ζ (speed*t)
    IsCadlag X → RegularWatchCutoff b X → b < X 0 →
    J1Tendsto (fun n => meshPath (a n) (u n)) X →
    (∀ T ∈ beforeAbsorption τ,
      TendstoUniformlyOn (fun n => meshPath (a n) (fun i => (h n i : ℝ≥0) / Δ n))
        (calibratedHeight θ y qtime speed) atTop (Iic T)) →
    (B < ⊤ → SmallAfterEntrance u ∧ SmallBeforeAbsorption τ X) →
    J1Tendsto (fun n => sampledPath (Δ n) (h n)
      (stoppedMeshValues (((perimeterCutoff b (p n) : ℝ) + 1) / p n)
        ((perimeterCutoff b (p n) : ℝ) / p n) (u n)))
      (fun t : ℝ≥0 => if (t : ℝ≥0∞) < watchRetainedStop b b Z then Z t else 0) := by
  obtain ⟨hK, _⟩ := tendsto_normalized_cutoff_thresholds hp hpInf hb
  exact j1Tendsto_taggedStoppedMesh_at_moving_cutoffs hθ hp hpInf ha hv hy hm hb hK

end GrowthFragmentationMartingales.T68W
