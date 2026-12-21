/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.BetaOne

public section

open Set
open scoped NNReal

namespace GrowthFragmentationMartingales.P52

private def extraKilling (c : Characteristics) (k : ℝ≥0) : Characteristics :=
  { c with killing := c.killing + k }

private theorem psi_extraKilling (c : Characteristics) (k : ℝ≥0) (q : ℝ) :
    (extraKilling c k).Psi q = ((-(k : ℝ) : ℝ) : EReal) + c.Psi q := by
  unfold Characteristics.Psi extraKilling
  rw [← add_assoc, ← EReal.coe_add, NNReal.coe_add]
  congr 2
  ring

private theorem kappa_extraKilling (c : Characteristics) (k : ℝ≥0) (q : ℝ) :
    (extraKilling c k).kappa q = ((-(k : ℝ) : ℝ) : EReal) + c.kappa q := by
  unfold Characteristics.kappa
  rw [psi_extraKilling, add_assoc]
  rfl

/-- At the classified shift, the existence of a locally largest representation for β̂ = 1
forces the nonnegative sign of the killing coefficient. -/
theorem gammah_le_half_of_rep_at_shift {θ h : ℝ}
    (hh : h ∈ Ioo (0 : ℝ) 1) (hγ : θ - h ∈ Ioo (0 : ℝ) 1) {c cL : Characteristics}
    (hΨ : ∀ q ∈ Ioo 0 (θ - h), c.Psi q = (hyperPhi 1 (θ - h) h q : EReal))
    (hrep : c.IsLocallyLargestRep (1 + θ + h) cL) :
    h ≤ 1 / 2 := by
  by_contra! hhi
  have hθ : 0 < θ := by linarith [hh.1, hγ.1]
  have htwo : θ < 2 := by linarith [hh.2, hγ.2]
  let K := 2 * Real.cos (Real.pi * h) * Real.Gamma (2 * θ) / Real.Gamma θ
  have hK : K < 0 := lt_of_not_ge (fun h => hhi.not_ge ((killing_sign hθ hh).1.mp h))
  let k : ℝ≥0 := ⟨-K, neg_nonneg.mpr hK.le⟩
  have hk : -(k : ℝ) = K := neg_neg _
  have hs : ∃ dL : Characteristics, dL.killing = 0 ∧ dL.levy (Iio (-Real.log 2)) = 0 ∧
      ∀ q ∈ Ioo θ (2 * θ + 1), dL.kappa q =
        ((hyperPhi 1 (θ - h) h (q - (1 + θ + h)) + K : ℝ) : EReal) := by
    by_cases hone : θ = 1
    · subst θ
      obtain ⟨dL, hsupport, hd, hκ⟩ := exists_index_one_candidate hh 0
      refine ⟨dL, hd, hsupport, fun q hq => ?_⟩
      have hq' : q ∈ Ioo (1 : ℝ) 3 := by norm_num at hq ⊢; exact hq
      simpa only [K, one_add_one_eq_two, Real.Gamma_ofNat_eq_factorial, Nat.factorial_one,
        Nat.cast_one, Real.Gamma_one, mul_one, div_one, NNReal.coe_zero, sub_zero] using hκ q hq'
    · exact ⟨candidateCharacteristics hθ htwo hh hγ (candidateDrift θ h) 0,
        rfl, candidateLevy_Iio_bound θ h, fun q hq => by
          simpa only [K, NNReal.coe_zero, sub_zero] using candidate_kappa hθ htwo hone hh hγ hq 0⟩
  obtain ⟨dL, hd, hs, hκ⟩ := hs
  have hdrep : (extraKilling c k).IsLocallyLargestRep (1 + θ + h) dL := by
    apply isLocallyLargestRep_of_kappa_eq_recenter_add hK.le hh.1 (sub_pos.mp hγ.1) _ hs hκ
    intro q hq
    rw [psi_extraKilling, hΨ q hq, hk, ← EReal.coe_add, add_comm K]
  have hcrep : (extraKilling c k).IsLocallyLargestRep (1 + θ + h) (extraKilling cL k) :=
    ⟨hrep.1, fun q hq => by rw [kappa_extraKilling, psi_extraKilling, hrep.2 q hq]⟩
  obtain ⟨r, hr, hm⟩ := (extraKilling c k).exists_exp_moment
  have he := T51.rep_unique (show 0 ≤ 1 + θ + h by linarith [hh.1]) hr hm hcrep hdrep
  have hkill : cL.killing + k = 0 := congrArg Characteristics.killing he |>.trans hd
  have hk₀ : (k : ℝ) = 0 := NNReal.coe_eq_zero.mpr (add_eq_zero.mp hkill).2
  linarith

end GrowthFragmentationMartingales.P52
