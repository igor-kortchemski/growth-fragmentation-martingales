/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.Lamperti
public import GrowthFragmentationMartingales.Proofs.T51.RepresentationMeasure
public import GrowthFragmentationMartingales.Proofs.KappaTheta.AtOne

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

open T51 N2Shift

/-- A shift inside the finite cumulant window has the characteristics of the
constructed exponential tilt. -/
theorem shift_data_of_cumulant_window {θ w : ℝ} {cL cp : Characteristics}
    (hL : IsKappaThetaCell θ cL) (hw₀ : 0 ≤ w) (hw : w ∈ Ioo θ (2 * θ + 1))
    (hshift : cp.IsShiftOf cL w) :
    cp.sigmaSq = cL.sigmaSq ∧ cp.levy = tiltedLevy cL w ∧
      cp.drift = shiftedDrift cL w := by
  let r := (2 * θ + 1 - w) / 2
  have hr : 0 < r := by dsimp [r]; linarith [hw.2]
  have hqwin {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ r) : q + w ∈ Ioo θ (2 * θ + 1) := by
    constructor
    · linarith [hw.1]
    · dsimp [r] at hq₁
      linarith [hw.2]
  have hκ : cL.kappa w ≤ 0 := by
    have hz := hshift 0 le_rfl
    rw [zero_add, psi_zero] at hz
    rw [← hz, ← EReal.coe_neg, EReal.coe_nonpos]
    exact neg_nonpos.mpr (by positivity)
  have he : ∃ t : ℝ, 0 < t ∧ largeMoment cL (t + w) ≠ ⊤ := by
    refine ⟨r, hr, largeMoment_ne_top_of_kappa_ne_top ?_⟩
    rw [hL.2.2 _ (hqwin hr.le le_rfl)]
    exact EReal.coe_ne_top _
  obtain ⟨d, hσ, hlevy, hd, heq⟩ := exists_shifted_characteristics cL hw₀ hκ he
  have hcp : cp = d := by
    apply psi_eqOn_injective cp d (a := r / 2) (b := r) (by linarith) (by linarith)
    · intro q hq
      have hq₀ : 0 ≤ q := by linarith [hq.1]
      rw [hshift q hq₀, hL.2.2 _ (hqwin hq₀ hq.2.le)]
      exact EReal.coe_ne_top _
    · intro q hq
      have hq₀ : 0 ≤ q := by linarith [hq.1]
      rw [hshift q hq₀, heq q hq₀, add_comm]
  exact ⟨hcp ▸ hσ, hcp ▸ hlevy, hcp ▸ hd⟩

/-- The locally largest support and the finite cumulant window identify the
full cell characteristics. -/
theorem kappaThetaCell_unique {θ : ℝ} (hθ : 1 / 2 < θ) {c₁ c₂ : Characteristics}
    (h₁ : IsKappaThetaCell θ c₁) (h₂ : IsKappaThetaCell θ c₂) : c₁ = c₂ := by
  let w := θ + 1 / 2
  let r := (2 * θ + 1 - w) / 2
  have hw : w ∈ Ioo θ (2 * θ + 1) := by dsimp [w]; constructor <;> linarith
  have hw₀ : 0 ≤ w := by dsimp [w]; linarith
  have hr : 0 < r := by dsimp [r]; linarith [hw.2]
  have hqwin {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ r) : w + q ∈ Ioo θ (2 * θ + 1) := by
    constructor
    · linarith [hw.1]
    · dsimp [r] at hq₁
      linarith [hw.2]
  have he {ch : Characteristics} (hch : IsKappaThetaCell θ ch) :
      ∃ t : ℝ, 0 < t ∧ largeMoment ch (t + w) ≠ ⊤ := by
    refine ⟨r, hr, largeMoment_ne_top_of_kappa_ne_top ?_⟩
    rw [add_comm, hch.2.2 _ (hqwin hr.le le_rfl)]
    exact EReal.coe_ne_top _
  have hroot {ch : Characteristics} (hch : IsKappaThetaCell θ ch) : ch.kappa w ≤ 0 := by
    obtain ⟨_, hl⟩ := P52.roots_of_kappaTheta hθ hch.2.2
    exact hl.2.2.1.le
  obtain ⟨d₁, _, _, _, hd₁⟩ := exists_shifted_characteristics c₁ hw₀ (hroot h₁) (he h₁)
  obtain ⟨d₂, _, _, _, hd₂⟩ := exists_shifted_characteristics c₂ hw₀ (hroot h₂) (he h₂)
  have hd : d₁ = d₂ := by
    apply psi_eqOn_injective d₁ d₂ (a := r / 2) (b := r) (by linarith) (by linarith)
    · intro q hq
      have hq₀ : 0 ≤ q := by linarith [hq.1]
      rw [hd₁ q hq₀, h₁.2.2 _ (hqwin hq₀ hq.2.le)]
      exact EReal.coe_ne_top _
    · intro q hq
      have hq₀ : 0 ≤ q := by linarith [hq.1]
      rw [hd₁ q hq₀, hd₂ q hq₀, h₁.2.2 _ (hqwin hq₀ hq.2.le), h₂.2.2 _ (hqwin hq₀ hq.2.le)]
  obtain ⟨t, ht, hm⟩ := d₁.exists_exp_moment
  exact rep_unique hw₀ ht hm ⟨h₁.2.1, fun q hq => (hd₁ q hq).symm⟩
    ⟨h₂.2.1, fun q hq => hd.symm ▸ (hd₂ q hq).symm⟩

/-- The locally largest cell has the canonical jump measure and zero
Gaussian component throughout the weight class. -/
theorem kappaThetaCell_data {θ : ℝ} (hθ : θ ∈ Ioo (1 / 2 : ℝ) (3 / 2)) {cL : Characteristics}
    (hL : IsKappaThetaCell θ cL) :
    cL.sigmaSq = 0 ∧ cL.levy = KappaTheta.levyMeasure θ := by
  by_cases h : θ = 1
  · subst θ
    rw [kappaThetaCell_unique hθ.1 hL KappaTheta.isKappaThetaCell_one]
    exact ⟨rfl, rfl⟩
  · rw [kappaThetaCell_unique hθ.1 hL
      (KappaTheta.isKappaThetaCell_of_ne_one ⟨hθ.1, hθ.2.le⟩ h)]
    exact ⟨rfl, rfl⟩

/-- The two Cramér shifts have no Gaussian component or killing, and their
remaining parameters are the exponential shift of the largest cell. -/
theorem kappaTheta_shifts_data {θ : ℝ} (hθ : θ ∈ Ioo (1 / 2 : ℝ) (3 / 2))
    {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ + 3 / 2)) (hm : cm.IsShiftOf cL (θ + 1 / 2)) :
    (cp.sigmaSq = 0 ∧ cp.killing = 0 ∧ cp.levy = tiltedLevy cL (θ + 3 / 2) ∧
      cp.drift = shiftedDrift cL (θ + 3 / 2)) ∧
    (cm.sigmaSq = 0 ∧ cm.killing = 0 ∧ cm.levy = tiltedLevy cL (θ + 1 / 2) ∧
      cm.drift = shiftedDrift cL (θ + 1 / 2)) := by
  obtain ⟨hp₀, hm₀⟩ := shifted_killing_eq_zero hθ.1 hL hp hm
  obtain ⟨hσ, _⟩ := kappaThetaCell_data hθ hL
  obtain ⟨hs, hl, hd⟩ := shift_data_of_cumulant_window hL (by linarith [hθ.1])
    ⟨by linarith, by linarith [hθ.1]⟩ hp
  obtain ⟨hs', hl', hd'⟩ := shift_data_of_cumulant_window hL (by linarith [hθ.1])
    ⟨by linarith, by linarith [hθ.1]⟩ hm
  exact ⟨⟨hs.trans hσ, hp₀, hl, hd⟩, ⟨hs'.trans hσ, hm₀, hl', hd'⟩⟩

end GrowthFragmentationMartingales.P66
