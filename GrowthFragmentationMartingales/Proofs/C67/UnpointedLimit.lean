/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.ReciprocalLimit
public import GrowthFragmentationMartingales.Proofs.C67.StableBias
public import GrowthFragmentationMartingales.Proofs.C67.VolumeMean

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.C67

/-- Ordinary disk volume law at the normalization of Corollary 6.7 (`cor:area`). -/
noncomputable def normalizedVolume {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (n : ℕ) : ProbabilityMeasure ℝ :=
  let : IsProbabilityMeasure (boltzmannLaw q (n + 1)) :=
    (weightClassNondegenerate_proof q c γ θ hq (n + 1) (Nat.succ_pos n)).2.2.2.1
  ⟨(boltzmannLaw q (n + 1)).map
    (fun p => (Nat.card p.Vertex : ℝ) /
      (diskVolumeScale c γ θ * ((n : ℝ) + 1) ^ (θ + 1 / 2))), inferInstance⟩

private theorem ae_positive_vertex_count (q : ℕ → ℝ≥0) (ℓ : ℕ) :
    ∀ᵐ m ∂boltzmannLaw q ℓ, 0 < Nat.card m.Vertex := by
  filter_upwards [P64.ae_finiteDart_boltzmannLaw q ℓ] with m hm
  let : Finite m.Dart := hm
  let : Finite m.Vertex := inferInstanceAs (Finite (Quotient _))
  let : Nonempty m.Vertex := ⟨m.origin m.root⟩
  exact Nat.card_pos

private theorem unpointed_eq_inverse_bias_raw {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    boltzmannLaw q ℓ =
      (Measure.map PMap.map (pointedBoltzmannLaw q ℓ)).withDensity
        (fun m => ENNReal.ofReal (fDown q γ ℓ / Nat.card m.Vertex)) := by
  let D := ENNReal.ofReal (fDown q γ ℓ)
  let μ := boltzmannLaw q ℓ
  let ν := Measure.map PMap.map (pointedBoltzmannLaw q ℓ)
  let V (m : BMap) : ℝ≥0∞ := (Nat.card m.Vertex : ℝ≥0∞)
  let W (m : BMap) := ENNReal.ofReal (fDown q γ ℓ / Nat.card m.Vertex)
  have hD₀ : D ≠ 0 := (ENNReal.ofReal_pos.mpr (P63.fDown_pos hq hℓ)).ne'
  have hDfin : D ≠ ⊤ := ENNReal.ofReal_ne_top
  have hV : Measurable V := (measurable_of_countable _).comp P64.measurable_card_vertex
  have hW : Measurable W :=
    (measurable_of_countable (fun k : ℕ => ENNReal.ofReal (fDown q γ ℓ / k))).comp
      P64.measurable_card_vertex
  have hν : μ.withDensity V = D • ν := by
    ext S hS
    rw [withDensity_apply V hS, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (show Measurable PMap.map from fun _ _ => trivial) hS]
    exact P64.lintegral_card_vertex_eq_pointed hq hℓ hS
  have hcancel : μ.withDensity (V * W) = D • μ := by
    rw [← withDensity_const]
    apply withDensity_congr_ae
    filter_upwards [ae_positive_vertex_count q ℓ] with m hm
    dsimp [V, W, D]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    have hm' : (Nat.card m.Vertex : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
  have hraw : D • ν.withDensity W = D • μ := by
    rw [← withDensity_smul_measure, ← hν, ← withDensity_mul μ hV hW, hcancel]
  have h := congrArg (D⁻¹ • ·) hraw
  rw [smul_smul, smul_smul, ENNReal.inv_mul_cancel hD₀ hDfin, one_smul, one_smul] at h
  exact h.symm

private theorem withDensity_map_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {V : α → β} (hV : Measurable V) {f : β → ℝ≥0∞} (hf : Measurable f) :
    (μ.map V).withDensity f = (μ.withDensity (f ∘ V)).map V := by
  ext S hS
  rw [withDensity_apply f hS, Measure.map_apply hV hS, withDensity_apply _ (hV hS),
    ← lintegral_indicator hS, ← lintegral_indicator (hV hS),
    lintegral_map (hf.indicator hS) hV]
  rfl

theorem normalizedVolume_eq_reciprocalBias {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (n : ℕ) :
    (normalizedVolume hq n : Measure ℝ) =
      reciprocalBias (normalizedPointedVolume hq n)
        (fDown q γ (n + 1) / (diskVolumeScale c γ θ * ((n : ℝ) + 1) ^ (θ + 1 / 2))) := by
  let d := diskVolumeScale c γ θ * ((n : ℝ) + 1) ^ (θ + 1 / 2)
  let V (p : BMap) := (Nat.card p.Vertex : ℝ) / d
  let μ := boltzmannLaw q (n + 1)
  let ν := pointedBoltzmannLaw q (n + 1)
  have hV : Measurable V := (measurable_of_countable (fun k : ℕ => (k : ℝ) / d)).comp
    P64.measurable_card_vertex
  have hmap : Measurable PMap.map := fun _ _ => trivial
  have hd : 0 < d := by
    have := diskVolumeScale_pos hq
    unfold d
    positivity
  change μ.map V = reciprocalBias (ν.map (V ∘ PMap.map)) (fDown q γ (n + 1) / d)
  rw [← Measure.map_map hV hmap, reciprocalBias, withDensity_map_comp _ hV (by fun_prop)]
  change (boltzmannLaw q (n + 1)).map V = _
  rw [unpointed_eq_inverse_bias_raw hq (Nat.succ_pos n)]
  congr 1
  congr 1
  funext p
  change ENNReal.ofReal (fDown q γ (n + 1) / (Nat.card p.Vertex : ℝ)) =
    ENNReal.ofReal (fDown q γ (n + 1) / d / ((Nat.card p.Vertex : ℝ) / d))
  rw [div_div_div_cancel_right₀ hd.ne']

private theorem ae_normalizedPointedVolume_pos {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (n : ℕ) : ∀ᵐ x ∂(normalizedPointedVolume hq n : Measure ℝ), 0 < x := by
  have hd : 0 < diskVolumeScale c γ θ * ((n : ℝ) + 1) ^ (θ + 1 / 2) := by
    have := diskVolumeScale_pos hq
    positivity
  let V (p : PMap) := (Nat.card p.map.Vertex : ℝ) /
    (diskVolumeScale c γ θ * ((n : ℝ) + 1) ^ (θ + 1 / 2))
  have hV : Measurable V := fun _ _ => trivial
  change ∀ᵐ x ∂(pointedBoltzmannLaw q (n + 1)).map V, 0 < x
  rw [ae_map_iff hV.aemeasurable measurableSet_Ioi]
  have hc : ∀ᵐ p ∂pointedBoltzmannLaw q (n + 1), 0 < Nat.card p.map.Vertex := by
    rw [ae_iff]
    simpa only [not_lt, nonpos_iff_eq_zero, Nat.cast_zero, zero_mul, ENNReal.zero_div] using
      pointedBoltzmann_vertex_count q (n + 1) 0
  exact hc.mono fun p hp => div_pos (by exact_mod_cast hp) hd

/-- Ordinary disk volume converges weakly to the reciprocal-biased stable law
in `eq:volumeconv`. -/
theorem tendsto_normalizedVolume {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ρ : Measure ℝ} (hρ : IsPositiveStable (1 / (θ + 1 / 2)) ρ) :
    ∃ P : ProbabilityMeasure ℝ, (P : Measure ℝ) = reciprocalBias ρ 1 ∧
      Tendsto (normalizedVolume hq) atTop (𝓝 P) := by
  let := hρ.1
  have hβ : 0 < 1 / (θ + 1 / 2) := one_div_pos.mpr (by linarith [hq.2.2.2.1])
  have hmass : IsProbabilityMeasure (reciprocalBias ρ 1) := by
    constructor
    rw [reciprocalBias, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_stable_reciprocal hβ hρ
  let P : ProbabilityMeasure ℝ := ⟨_, hmass⟩
  refine ⟨P, rfl, tendsto_reciprocalBias (tendsto_normalizedPointedVolume hq hρ) ?_ ?_
    (ae_normalizedPointedVolume_pos hq) ?_ (normalizedVolume_eq_reciprocalBias hq) rfl⟩
  · have h := (tendsto_fDown_div_volumeScale hq).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
  · intro n
    exact div_nonneg (P63.fDown_pos hq (Nat.succ_pos n)).le
      (mul_nonneg (diskVolumeScale_pos hq).le (Real.rpow_nonneg (by positivity) _))
  · change ∀ᵐ x ∂ρ, 0 < x
    rw [ae_iff]
    simpa only [not_lt, Iic] using hρ.2.1

end GrowthFragmentationMartingales.C67
