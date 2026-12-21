/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.Roots
public import GrowthFragmentationMartingales.Proofs.P52.Exponent
public import GrowthFragmentationMartingales.Proofs.ExistsShift
public import GrowthFragmentationMartingales.Proofs.T51.RepresentationMeasure

public section

open Set

namespace GrowthFragmentationMartingales.P52

/-- A cell with the recentered hypergeometric cumulant on its moment interval gives a
representation on all nonnegative moments, by uniqueness of the shifted characteristics. -/
theorem isLocallyLargestRep_of_kappa_eq_recenter_add {θ h v : ℝ} (hv : v ≤ 0) (hh : 0 < h)
    (hγ : h < θ) {c cL : Characteristics}
    (hΨ : ∀ q ∈ Ioo 0 (θ - h), c.Psi q = ((hyperPhi 1 (θ - h) h q + v : ℝ) : EReal))
    (hs : cL.levy (Iio (-Real.log 2)) = 0)
    (hκ : ∀ q ∈ Ioo θ (2 * θ + 1),
      cL.kappa q = ((hyperPhi 1 (θ - h) h (q - (1 + θ + h)) + v : ℝ) : EReal)) :
    c.IsLocallyLargestRep (1 + θ + h) cL := by
  let w := 1 + θ + h
  have hw : 0 < w := by dsimp [w]; linarith
  have hκw : cL.kappa w ≤ 0 := by
    rw [hκ w ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩]
    change ((hyperPhi 1 (θ - h) h (w - w) + v : ℝ) : EReal) ≤ 0
    simpa [hyperPhi_one_eq_sin] using (EReal.coe_le_coe_iff.mpr hv : (v : EReal) ≤ (0 : ℝ))
  have hr : ∃ r : ℝ, 0 < r ∧ N2Shift.largeMoment cL (r + w) ≠ ⊤ := by
    refine ⟨(θ - h) / 2, by linarith, N2Shift.largeMoment_ne_top_of_kappa_ne_top ?_⟩
    rw [hκ _ ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩]
    exact EReal.coe_ne_top _
  obtain ⟨cp, _, _, _, hp⟩ := T51.exists_shifted_characteristics cL hw.le hκw hr
  have hinterval {q : ℝ} (hq : q ∈ Ioo ((θ - h) / 2) (θ - h)) : q ∈ Ioo 0 (θ - h) :=
    ⟨lt_trans (by linarith) hq.1, hq.2⟩
  have heq : c = cp := by
    apply T51.psi_eqOn_injective c cp (a := (θ - h) / 2) (b := θ - h) (by linarith) (by linarith)
    · intro q hq
      rw [hΨ q (hinterval hq)]
      exact EReal.coe_ne_top _
    · intro q hq
      have hq' := hinterval hq
      have hmem : q + w ∈ Ioo θ (2 * θ + 1) := by
        dsimp [w]
        exact ⟨by linarith [hq'.1], by linarith [hq'.2]⟩
      rw [hΨ q hq', hp q hq'.1.le, add_comm w q, hκ _ hmem]
      rw [show q + w - (1 + θ + h) = q by dsimp [w]; ring]
  exact ⟨hs, fun q hq => by rw [heq, hp q hq]⟩

/-- A cell with the recentered hypergeometric cumulant on its moment interval gives a
representation on all nonnegative moments, by uniqueness of the shifted characteristics. -/
theorem isLocallyLargestRep_of_kappa_eq_recenter {θ h : ℝ} (hh : 0 < h)
    (hγ : h < θ) {c cL : Characteristics}
    (hΨ : ∀ q ∈ Ioo 0 (θ - h), c.Psi q = (hyperPhi 1 (θ - h) h q : EReal))
    (hs : cL.levy (Iio (-Real.log 2)) = 0)
    (hκ : ∀ q ∈ Ioo θ (2 * θ + 1),
      cL.kappa q = (hyperPhi 1 (θ - h) h (q - (1 + θ + h)) : EReal)) :
    c.IsLocallyLargestRep (1 + θ + h) cL := by
  apply isLocallyLargestRep_of_kappa_eq_recenter_add (v := 0) le_rfl hh hγ
  · simpa only [add_zero] using hΨ
  · exact hs
  · simpa only [add_zero] using hκ

/-- At γ̂ = 1/2, the cell with cumulant eq:kappatheta represents eq:phiplus. -/
theorem exists_rep_at_half {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {c : Characteristics}
    (hΨ : ∀ q ∈ Ioo 0 γ, c.Psi q = (hyperPhi 1 γ (1 / 2) q : EReal)) :
    ∃ cL : Characteristics, IsKappaThetaCell (γ + 1 / 2) cL ∧
      c.IsLocallyLargestRep (γ + 1 / 2 + 3 / 2) cL := by
  let θ := γ + 1 / 2
  have hθ : θ ∈ Ioc (1 / 2 : ℝ) (3 / 2) := ⟨by dsimp [θ]; linarith [hγ.1],
    by dsimp [θ]; linarith [hγ.2]⟩
  obtain ⟨cL, hcL⟩ := existsKappaThetaCell_proof θ hθ
  have he : θ - 1 / 2 = γ := by dsimp [θ]; ring
  refine ⟨cL, hcL, ?_⟩
  rw [show θ + 3 / 2 = 1 + θ + 1 / 2 by ring]
  refine isLocallyLargestRep_of_kappa_eq_recenter (by norm_num)
    hθ.1 (by rwa [he]) hcL.2.1 ?_
  intro q hq
  rw [hcL.2.2 q hq, ← kappaTheta_upper_shift]
  rw [show θ + 3 / 2 + (q - (1 + θ + 1 / 2)) = q by ring]

/-- At γ̂ = 1/2, any locally largest representation at the classified shift
has zero killing and cumulant eq:kappatheta. -/
theorem isKappaThetaCell_of_rep_at_half {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    {c cL : Characteristics}
    (hΨ : ∀ q ∈ Ioo 0 γ, c.Psi q = (hyperPhi 1 γ (1 / 2) q : EReal))
    (hrep : c.IsLocallyLargestRep (γ + 1 / 2 + 3 / 2) cL) :
    IsKappaThetaCell (γ + 1 / 2) cL := by
  obtain ⟨dL, hdL, hd⟩ := exists_rep_at_half hγ hΨ
  obtain ⟨r, hr, hm⟩ := c.exists_exp_moment
  have he := T51.rep_unique (by linarith [hγ.1]) hr hm hrep hd
  exact he.symm ▸ hdL

end GrowthFragmentationMartingales.P52
