/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.CandidateCumulant
public import GrowthFragmentationMartingales.Proofs.P52.IndexOne

public section

open Set
open scoped NNReal

namespace GrowthFragmentationMartingales.P52

/-- For β̂ = 1 and γ̂ ≤ 1/2, the cell constructed from the two compensated
Beta branches gives the locally largest representation at the claimed shift. -/
theorem exists_rep_of_beta_one {θ h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (hh' : h ≤ 1 / 2)
    (hγ : θ - h ∈ Ioo (0 : ℝ) 1) {c : Characteristics}
    (hΨ : ∀ q ∈ Ioo 0 (θ - h), c.Psi q = (hyperPhi 1 (θ - h) h q : EReal)) :
    ∃ cL : Characteristics, c.IsLocallyLargestRep (1 + θ + h) cL ∧
      (cL.killing : ℝ) = 2 * Real.cos (Real.pi * h) * Real.Gamma (2 * θ) / Real.Gamma θ := by
  by_cases hone : θ = 1
  · subst θ
    simpa only [one_add_one_eq_two, mul_one, Real.Gamma_one, Real.Gamma_ofNat_eq_factorial,
      Nat.factorial_one, Nat.cast_one, div_one] using exists_rep_at_index_one hh.1 hh' hΨ
  · have hθ : 0 < θ := by linarith [hh.1, hγ.1]
    have htwo : θ < 2 := by linarith [hh.2, hγ.2]
    let k : ℝ≥0 := ⟨_, (killing_sign hθ hh).1.mpr hh'⟩
    let cL := candidateCharacteristics hθ htwo hh hγ (candidateDrift θ h) k
    refine ⟨cL, ?_, rfl⟩
    apply isLocallyLargestRep_of_kappa_eq_recenter hh.1 (sub_pos.mp hγ.1) hΨ
    · exact candidateLevy_Iio_bound θ h
    · intro q hq
      rw [candidate_kappa hθ htwo hone hh hγ hq]
      change ((hyperPhi 1 (θ - h) h (q - (1 + θ + h)) + (k : ℝ) - k : ℝ) : EReal) = _
      rw [add_sub_cancel_right]

/-- At the classified shift, uniqueness identifies the killing and the zero-killing
cumulant of any locally largest representation. -/
theorem rep_data_of_beta_one_at_shift {θ h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (hh' : h ≤ 1 / 2)
    (hγ : θ - h ∈ Ioo (0 : ℝ) 1) {c cL : Characteristics}
    (hΨ : ∀ q ∈ Ioo 0 (θ - h), c.Psi q = (hyperPhi 1 (θ - h) h q : EReal))
    (hrep : c.IsLocallyLargestRep (1 + θ + h) cL) :
    (cL.killing : ℝ) = 2 * Real.cos (Real.pi * h) * Real.Gamma (2 * θ) / Real.Gamma θ ∧
    (cL.killing = 0 ↔ h = 1 / 2) ∧
    (cL.killing = 0 → ∀ q ∈ Ioo θ (2 * θ + 1), cL.kappa q = (kappaTheta θ q : EReal)) := by
  obtain ⟨dL, hd, hk⟩ := exists_rep_of_beta_one hh hh' hγ hΨ
  obtain ⟨r, hr, hm⟩ := c.exists_exp_moment
  have hw : 0 ≤ 1 + θ + h := by linarith [hγ.1, hh.1]
  have hk' : (cL.killing : ℝ) = 2 * Real.cos (Real.pi * h) * Real.Gamma (2 * θ) / Real.Gamma θ :=
    T51.rep_unique hw hr hm hrep hd ▸ hk
  have hzero : cL.killing = 0 ↔ h = 1 / 2 := by
    rw [← NNReal.coe_eq_zero, hk']
    exact (killing_sign (by linarith [hγ.1, hh.1]) hh).2
  refine ⟨hk', hzero, fun hz => ?_⟩
  have heq := hzero.mp hz
  subst h
  have hw' : 1 + θ + 1 / 2 = θ - 1 / 2 + 1 / 2 + 3 / 2 := by ring
  have hθ' : θ - 1 / 2 + 1 / 2 = θ := by ring
  rw [hw'] at hrep
  have he := (isKappaThetaCell_of_rep_at_half hγ hΨ hrep).2.2
  rwa [hθ'] at he

end GrowthFragmentationMartingales.P52
