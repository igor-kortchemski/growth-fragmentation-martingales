/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StablePotential
public import GrowthFragmentationMartingales.Proofs.P52.OccupationLimit
public import GrowthFragmentationMartingales.Proofs.P52.KilledCharacteristics

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P52

/-- The finite-time stopped power equation for the killed stable law at unit start. -/
@[expose] def HasStableStoppedPowerBalance {γ h : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → Path} (hX : IsStableProcess (γ + h) (γ / (γ + h)) 1 X μ) : Prop :=
  ∀ q ∈ Ioo (0 : ℝ) h, ∀ T : ℝ≥0, powerMoment q (stableWeightedLaw hX 0 T 1) +
    ENNReal.ofReal (-stableKilledExponent (γ + h) h q) *
      (∫⁻ t in Icc (0 : ℝ) (T : ℝ),
        powerMoment (q - (γ + h)) (stableWeightedLaw hX 0 t.toNNReal 1)) = 1

/-- Lemma 3.4 (L1) identifies the stable law from the stopped power balance and
the Gamma exponent of the killed driver. -/
theorem stableKilledLaw_eq_liveLaw_of_stopped_power_of_psi {γ h : ℝ}
    (hγ : 0 < γ) (hh : h ∈ Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Path}
    (hX : IsStableProcess (γ + h) (γ / (γ + h)) 1 X μ)
    {Ωd : Type} [MeasurableSpace Ωd] {ν : Measure Ωd} {ξ : Ωd → Path} {ζ : Ωd → ℝ≥0∞}
    {c : Characteristics} (hξ : IsDriver c ξ ζ ν)
    (hΨ : ∀ q ∈ Ioc (0 : ℝ) h, c.Psi q = (stableKilledExponent (γ + h) h q : EReal))
    (hbalance : HasStableStoppedPowerBalance hX)
    (t : ℝ≥0) {x : ℝ} (hx : 0 < x) :
    stableWeightedLaw hX 0 t x = N14.liveLaw (-(γ + h)) ν ξ ζ t x := by
  have hn : ∀ q ∈ Ioo (0 : ℝ) h, c.Psi q < 0 := by
    intro q hq
    rw [hΨ _ ⟨hq.1, hq.2.le⟩, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    exact stableKilledExponent_neg hγ hh.2 hq
  have hroot : c.Psi h = 0 := by
    rw [hΨ _ ⟨hh.1, le_rfl⟩]
    simp [stableKilledExponent]
  refine stableKilledLaw_eq_liveLaw_of_mellin hX hξ
    ⟨h / 2, half_pos hh.1, hn _ ⟨half_pos hh.1, by linarith [hh.1]⟩⟩ ?_ t hx
  intro q hq hneg
  have hql : q < h := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, hroot] at hneg
      exact (lt_irrefl (0 : EReal)) hneg
    · exact (lt_irrefl (0 : EReal)) (hroot ▸ N14.psi_neg_of_pos_lt hξ hh.1 hlt hneg)
  have he := hΨ q ⟨hq, hql.le⟩
  have ha : 0 < -stableKilledExponent (γ + h) h q := by
    refine neg_pos.mpr (EReal.coe_lt_coe_iff.mp ?_)
    rwa [← he]
  obtain ⟨v, hqv, hvh⟩ := exists_between hql
  have hvb (T : ℝ≥0) : powerMoment v (stableWeightedLaw hX 0 T 1) ≤ 1 :=
    le_self_add.trans_eq (hbalance v ⟨hq.trans hqv, hvh⟩ T)
  have hocc := power_occupation_of_stopped_balance ha hqv (add_pos hγ hh.1)
    (fun s => stableWeightedLaw_nonpos hX 0 s 1) hvb (hbalance q ⟨hq, hql⟩)
  change (∫⁻ t in Ici (0 : ℝ), powerMoment (q - (γ + h)) (stableWeightedLaw hX 0 t.toNNReal 1)) = _
  rw [hocc, he, EReal.toReal_coe, div_neg, neg_div]

/-- Lemma 3.4 (L1) identifies the stable law from the stopped power balance for
the unweighted process. The positive powers strictly below the upper root
supply both the occupation identity and the uniform higher-moment bound. -/
theorem stableKilledLaw_eq_liveLaw_of_stopped_power {γ h : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Path}
    (hX : IsStableProcess (γ + h) (γ / (γ + h)) 1 X μ)
    {Ωd : Type} [MeasurableSpace Ωd] {ν : Measure Ωd} {ξ : Ωd → Path} {ζ : Ωd → ℝ≥0∞}
    (hξ : IsDriver (stableLogCharacteristics hγ hh (zero_mem_stableLogTilt hh)) ξ ζ ν)
    (hbalance : ∀ q ∈ Ioo (0 : ℝ) h, ∀ T : ℝ≥0, powerMoment q (stableWeightedLaw hX 0 T 1) +
      ENNReal.ofReal (-stableKilledExponent (γ + h) h q) *
        (∫⁻ t in Icc (0 : ℝ) (T : ℝ),
          powerMoment (q - (γ + h)) (stableWeightedLaw hX 0 t.toNNReal 1)) = 1)
    (t : ℝ≥0) {x : ℝ} (hx : 0 < x) :
    stableWeightedLaw hX 0 t x = N14.liveLaw (-(γ + h)) ν ξ ζ t x := by
  apply stableKilledLaw_eq_liveLaw_of_stopped_power_of_psi hγ.1 hh hX hξ _ hbalance t hx
  intro q hq
  simpa only [zero_add] using stableLogCharacteristics_psi hγ hh (zero_mem_stableLogTilt hh)
    hq.1.le (by linarith [hq.2, hγ.1])

end GrowthFragmentationMartingales.P52
