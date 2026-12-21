/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StableEndpoint
public import GrowthFragmentationMartingales.Proofs.P52.StableOccupationBridge
public import GrowthFragmentationMartingales.Proofs.P52.HTransform
public import GrowthFragmentationMartingales.Proofs.ExistsCellDriving

public section

open MeasureTheory Set
open scoped NNReal

namespace GrowthFragmentationMartingales.P52

private theorem stableKilledExponent_lowerSpine (θ q : ℝ) :
    stableKilledExponent θ (1 / 2) (-1 / 2 + q) = lowerSpineExponent θ q := by
  unfold stableKilledExponent lowerSpineExponent
  rw [← kappaTheta_lower_shift, kappaTheta,
    show Real.pi * (-1 / 2 + q - 1 / 2) = Real.pi * q - Real.pi by ring,
    Real.sin_sub_pi,
    show Real.pi * (θ + 1 / 2 + q - θ) = Real.pi * q + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two,
    show θ - (-1 / 2 + q) = 1 + 2 * θ - (θ + 1 / 2 + q) by ring,
    show 1 + (-1 / 2 + q) = θ + 1 / 2 + q - θ by ring]
  ring

/-- Stable conditioning follows from the stopped power balance once both drivers
have the Gamma exponent at their respective power parameters. -/
theorem isLampertiStableWith_of_stopped_power {γ h e : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1)
    (hh : h ∈ Ioo (0 : ℝ) 1) (he : e < γ + h) {c₀ c₁ : Characteristics}
    (hΨ₀ : ∀ q ≥ 0, q < γ + h → c₀.Psi q = (stableKilledExponent (γ + h) h q : EReal))
    (hΨ₁ : ∀ q ≥ 0, e + q < γ + h → c₁.Psi q = (stableKilledExponent (γ + h) h (e + q) : EReal))
    (hbalance : ∀ (Ω : Type) [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Path}
      (hX : IsStableProcess (γ + h) (γ / (γ + h)) 1 X μ), HasStableStoppedPowerBalance hX) :
    c₁.IsLampertiStableWith (γ + h) (γ / (γ + h)) e 1 := by
  intro Ω _ μ X hX Ω₁ _ ν₁ η ζ₁ hη x hx
  obtain ⟨Ω₀, mΩ₀, ν₀, ξ, ζ₀, hξ⟩ := exists_driver c₀
  let := mΩ₀
  have hθ : 0 < γ + h := add_pos hγ.1 hh.1
  have hphase : |(γ + h) * (1 / 2 - γ / (γ + h))| < 1 / 2 := by
    rw [show (γ + h) * (1 / 2 - γ / (γ + h)) = (h - γ) / 2 by field_simp [hθ.ne']; ring]
    exact abs_lt.mpr ⟨by linarith [hγ.2, hh.1], by linarith [hγ.1, hh.2]⟩
  have hrows (t : ℝ≥0) (y : ℝ) (hy : 0 < y) :
      stableWeightedLaw hX 0 t y = N14.liveLaw (-(γ + h)) ν₀ ξ ζ₀ t y :=
    stableKilledLaw_eq_liveLaw_of_stopped_power_of_psi hγ.1 hh hX hξ
      (fun q hq => hΨ₀ q hq.1.le (by linarith [hq.2, hγ.1])) (hbalance Ω hX) t hy
  exact isHTransform_of_unweighted_rows hX hθ zero_lt_one hphase hξ hη hrows hθ he hΨ₀ hΨ₁ hx

/-- The outstanding process input for Proposition 5.2 is the unweighted stopped power balance.
This implication includes both stable spine laws with the same unit time constant. -/
theorem proposition5_2_of_stopped_power
    (hbalance : ∀ γ h : ℝ, γ ∈ Ioc (0 : ℝ) 1 → h ∈ Ioc (0 : ℝ) (1 / 2) →
      ∀ (Ω : Type) [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Path}
        (hX : IsStableProcess (γ + h) (γ / (γ + h)) 1 X μ), HasStableStoppedPowerBalance hX) :
    Proposition5_2 := by
  apply proposition5_2_iff_stable_identifications.mpr
  constructor
  · intro γ h hγ hh hhalf
    let c₀ := stableLogCharacteristics hγ hh (zero_mem_stableLogTilt hh)
    have hF (q : ℝ) (hq : 0 ≤ q) (hqh : q < γ + h) :
        c₀.Psi q = (stableKilledExponent (γ + h) h q : EReal) := by
      simpa only [zero_add] using stableLogCharacteristics_psi hγ hh (zero_mem_stableLogTilt hh)
        hq (by simpa only [zero_add] using hqh)
    have hc : upperHyperCharacteristics hγ hh = stableLogCharacteristics hγ hh
        (show h ∈ Icc (h - 1) h from ⟨by linarith, le_rfl⟩) := by
      symm
      refine eq_upperHyperCharacteristics hγ hh fun q hq => ?_
      rw [stableLogCharacteristics_psi hγ hh _ hq.1.le (by linarith [hq.2]),
        show γ = γ + h - h by ring, hyperPhi_eq_stableKilledExponent, add_comm q h]
      congr 2
      ring
    refine ⟨1, zero_lt_one, ?_⟩
    rw [hc]
    exact isLampertiStableWith_of_stopped_power ⟨hγ.1, hγ.2.le⟩ hh (by linarith [hγ.1]) hF
      (fun _ => stableLogCharacteristics_psi hγ hh _) (hbalance γ h ⟨hγ.1, hγ.2.le⟩ ⟨hh.1, hhalf⟩)
  · intro θ hθ
    let γ := θ - 1 / 2
    have hγ : γ ∈ Ioc (0 : ℝ) 1 := ⟨by dsimp [γ]; linarith [hθ.1], by dsimp [γ]; linarith [hθ.2]⟩
    have hh : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
    have hs : θ = γ + 1 / 2 := by dsimp [γ]; ring
    have hρ : 1 - 1 / (2 * θ) = γ / (γ + 1 / 2) := by
      rw [← hs]
      dsimp [γ]
      field_simp [show θ ≠ 0 by linarith [hθ.1]]
    have hfinish {c₀ cp cm : Characteristics}
        (h₀ : ∀ q ≥ 0, q < γ + 1 / 2 →
          c₀.Psi q = (stableKilledExponent (γ + 1 / 2) (1 / 2) q : EReal))
        (hp : ∀ q ≥ 0, 1 / 2 + q < γ + 1 / 2 →
          cp.Psi q = (stableKilledExponent (γ + 1 / 2) (1 / 2) (1 / 2 + q) : EReal))
        (hm : ∀ q ≥ 0, -1 / 2 + q < γ + 1 / 2 →
          cm.Psi q = (stableKilledExponent (γ + 1 / 2) (1 / 2) (-1 / 2 + q) : EReal)) :
        ∃ (C : ℝ) (cp cm : Characteristics), 0 < C ∧
          (∀ q ∈ Ioo 0 (θ - 1 / 2), cp.Psi q = (hyperPhi 1 (θ - 1 / 2) (1 / 2) q : EReal)) ∧
          (∀ q ∈ Ioo 0 (θ + 1 / 2), cm.Psi q = (lowerSpineExponent θ q : EReal)) ∧
          cp.IsLampertiStableWith θ (1 - 1 / (2 * θ)) (1 / 2) C ∧
          cm.IsLampertiStableWith θ (1 - 1 / (2 * θ)) (-1 / 2) C := by
      refine ⟨1, cp, cm, zero_lt_one, ?_, ?_, ?_, ?_⟩
      · intro q hq
        have hqγ : q < γ := hq.2
        rw [hp q hq.1.le (by linarith), ← hs, hyperPhi_eq_stableKilledExponent, add_comm q]
      · intro q hq
        rw [hm q hq.1.le (by linarith [hq.2]), ← hs, stableKilledExponent_lowerSpine]
      · rw [hρ, hs]
        exact isLampertiStableWith_of_stopped_power hγ hh (by linarith [hγ.1]) h₀ hp
          (hbalance γ _ hγ (by norm_num))
      · rw [hρ, hs]
        exact isLampertiStableWith_of_stopped_power hγ hh (by linarith [hγ.1]) h₀ hm
          (hbalance γ _ hγ (by norm_num))
    by_cases hγ' : γ < 1
    · have hγI : γ ∈ Ioo (0 : ℝ) 1 := ⟨hγ.1, hγ'⟩
      have ep : (1 / 2 : ℝ) ∈ Icc (1 / 2 - 1) (1 / 2) := by norm_num
      have em : (-1 / 2 : ℝ) ∈ Icc (1 / 2 - 1) (1 / 2) := by norm_num
      refine hfinish (c₀ := stableLogCharacteristics hγI hh (zero_mem_stableLogTilt hh))
        (cp := stableLogCharacteristics hγI hh ep) (cm := stableLogCharacteristics hγI hh em) ?_ ?_ ?_
      · intro q hq hq'
        simpa only [zero_add] using stableLogCharacteristics_psi hγI hh (zero_mem_stableLogTilt hh)
          hq (by simpa only [zero_add] using hq')
      · exact fun _ => stableLogCharacteristics_psi hγI hh ep
      · exact fun _ => stableLogCharacteristics_psi hγI hh em
    · have hg : γ = 1 := le_antisymm hγ.2 (le_of_not_gt hγ')
      have hsum : γ + 1 / 2 = 3 / 2 := by rw [hg]; norm_num
      have e₀ : (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
      have ep : (1 / 2 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
      have em : (-1 / 2 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
      refine hfinish (c₀ := stableEndpointCharacteristics e₀)
        (cp := stableEndpointCharacteristics ep) (cm := stableEndpointCharacteristics em) ?_ ?_ ?_
      · rw [hsum]
        intro q hq hq'
        simpa only [zero_add] using stableEndpointCharacteristics_psi e₀ hq
          (by simpa only [zero_add] using hq')
      · rw [hsum]
        exact fun _ => stableEndpointCharacteristics_psi ep
      · rw [hsum]
        exact fun _ => stableEndpointCharacteristics_psi em

end GrowthFragmentationMartingales.P52
