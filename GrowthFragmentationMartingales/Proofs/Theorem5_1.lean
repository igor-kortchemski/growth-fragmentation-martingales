/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.T51.Candidate

/-!
# Proof plan for Theorem 5.1 (`thm:kappaphi`)

1. Identify the Lévy data from an open interval on which the Laplace exponents are finite.
   `psi_eqOn_injective (c d : Characteristics) {a b : ℝ} (ha : 0 < a) (hab : a < b)
     (hfinite : ∀ q ∈ Ioo a b, c.Psi q ≠ ⊤)
     (heq : Set.EqOn c.Psi d.Psi (Ioo a b)) : c = d`.
   Centered second differences give finite Laplace measures with the Gaussian atom at zero and
   the jump measure weighted by the exponential second difference. The weight is positive
   off zero, where it can be inverted. The remaining affine coefficients follow from two
   evaluations on the interval.
2. Shift the cumulant and identify the tilted data of a representation. For a finite
   `cL.kappa w`, when `c.sigmaSq = cL.sigmaSq` and `c.levy = tiltedLevy cL w`, the lemmas
   `psi_ne_top_iff_shifted_kappa` and `psi_toReal_shift_affine` give
   `c.Psi q ≠ ⊤ ↔ cL.kappa (w + q) ≠ ⊤` and, on this finite domain,
   `(c.Psi q).toReal = (cL.kappa (w + q)).toReal - (cL.kappa w).toReal -
      c.killing + (c.drift - shiftedDrift cL w) * q`.
   For an existing representation, `data_of_rep` applies step 1 to the constructed shift.
3. Invert the tilt and reconstruct the measure. For a reflection-invariant `ν` carried by
   `Ioo (0 : ℝ) 1`, `largestRatioMeasure_symmetrize` proves
   `ν = largestRatioMeasure ν + (largestRatioMeasure ν).map reflectRatio`. The open upper
   part is preserved and the midpoint atom is halved. Transfer through `Real.exp` and
   `Real.log`. Then `symmetry_and_measure_of_tilted` and `rep_unique` give the forward
   measure formulas and fixed-shift uniqueness, while `exists_candidate` supplies the
   measure and moment bounds for the converse.
4. Subtract the positive-jump contribution. With a finite daughter moment at `w`, prove
   `AnalyticOnNhd ℝ (negativePart cL) (Ioi (min w 2))` using the daughter Laplace transform
   and the compensated parent integral. The affine shift formula yields
   `Set.EqOn (c.fTest w) (testForm cL k b) (Ioo w (w + r))`. The identity theorem
   identifies the continuation, and `testForm_killingCombination` gives
   `15 * testForm cL k b 4 - 6 * testForm cL k b 5 - 10 * testForm cL k b 3 = k`.
   For the converse this certifies `0 ≤ k`. The extended shift identity then verifies
   the reconstructed representation at every nonnegative argument.
5. Apply `existsUnique_representation_iff` to the fixed-shift equivalence and uniqueness.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales

namespace T51

open N2Shift

private lemma exists_rep_of_passesTests {c : Characteristics} {w r : ℝ} (hw : 0 ≤ w)
    (hr : 0 < r) (hm : ∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (r * y)) ∂c.levy < ⊤)
    (ht : c.PassesTests w r) : ∃ cL, c.IsLocallyLargestRep w cL := by
  obtain ⟨hsym, F, hF, hFkill⟩ := ht
  obtain ⟨cL, hσ, hs, hbase, hlevy, hn, hl⟩ := exists_candidate c hw hr hm hsym
  have hwfin : cL.kappa w ≠ ⊤ := by
    refine (kappa_ne_top_iff cL w).mpr ⟨?_, hn⟩
    have hmono : largeMoment cL w ≤ largeMoment cL (r + w) := by
      unfold largeMoment
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := cL.levy) measurableSet_Ioi] with y hy
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith [mem_Ioi.mp hy]))) _)
    exact ne_of_lt (hmono.trans_lt hl.lt_top)
  let δ := c.drift - shiftedDrift cL w
  let k := (cL.killing : ℝ) + (cL.kappa w).toReal + c.killing + δ * w
  let b := cL.drift + δ
  have hC : c.AnalyticTest w r (testForm cL k b) := by
    refine ⟨analyticOnNhd_testForm cL hw hs hn k b, ?_⟩
    intro q hq
    have hq0 : 0 ≤ q - w := sub_nonneg.mpr hq.1.le
    have hf := psi_ne_top_of_exp_moment c (by linarith [hq.2] : q - w ≤ r) hm
    have hqfin := (psi_ne_top_iff_shifted_kappa hw hq0 hwfin hlevy.symm).mp hf
    have hshift := psi_toReal_shift_affine hw hq0 hwfin hσ.symm hlevy.symm hf
    rw [show w + (q - w) = q by ring] at hshift hqfin
    have hdecomp := kappa_toReal_eq_testForm_add cL (hw.trans hq.1.le)
      (largeMoment_ne_top_of_kappa_ne_top hqfin) (negativeMoment_ne_top_of_kappa_ne_top hqfin)
    change (c.Psi (q - w)).toReal -
      (∫ y in Ioi 0, cutoffKernel q y * Real.exp (-w * y) ∂c.levy) = _
    rw [← positivePart_eq_testIntegral hbase.symm q]
    unfold testForm at hdecomp ⊢
    dsimp only [k, b]
    change (c.Psi (q - w)).toReal = (cL.kappa q).toReal - (cL.kappa w).toReal -
      c.killing + δ * (q - w) at hshift
    linear_combination hshift + hdecomp
  have hk : 0 ≤ k := by
    have heq := analyticTest_eqOn hr hF hC
    have heq_at {q : ℝ} (hq : 2 < q) : F q = testForm cL k b q :=
      heq ((min_le_right w 2).trans_lt hq)
    rwa [heq_at (by norm_num : (2 : ℝ) < 4), heq_at (by norm_num : (2 : ℝ) < 5),
      heq_at (by norm_num : (2 : ℝ) < 3), testForm_killingCombination] at hFkill
  let d : Characteristics := {cL with drift := b, killing := ⟨k, hk⟩}
  refine ⟨d, hs, fun q hq => ?_⟩
  have hhL : largeMoment d (w + q) = largeMoment cL (w + q) := rfl
  have hhN : negativeMoment d (w + q) = negativeMoment cL (w + q) := rfl
  have htop : d.kappa (w + q) ≠ ⊤ ↔ c.Psi q ≠ ⊤ := by
    rw [kappa_ne_top_iff, hhL, hhN, ← kappa_ne_top_iff]
    exact (psi_ne_top_iff_shifted_kappa hw hq hwfin hlevy.symm).symm
  by_cases hf : c.Psi q = ⊤
  · rw [hf, not_ne_iff.mp (mt htop.mp (not_ne_iff.mpr hf))]
  have hfL := (psi_ne_top_iff_shifted_kappa hw hq hwfin hlevy.symm).mp hf
  have hdl := largeMoment_ne_top_of_kappa_ne_top hfL
  have hdn := negativeMoment_ne_top_of_kappa_ne_top hfL
  have hshift := psi_toReal_shift_affine hw hq hwfin hσ.symm hlevy.symm hf
  change (c.Psi q).toReal = (cL.kappa (w + q)).toReal - (cL.kappa w).toReal -
    c.killing + δ * q at hshift
  have hdReal := kappa_toReal d (w + q) (hhL ▸ hdl) (hhN ▸ hdn)
  have hcReal := kappa_toReal cL (w + q) hdl hdn
  rw [hhL, hhN] at hdReal
  change (d.kappa (w + q)).toReal = -k + cL.sigmaSq * (w + q) ^ 2 / 2 + b * (w + q) +
    (∫ y in Iic 1, smallIntegrand (w + q) y ∂cL.levy) +
    (largeMoment cL (w + q)).toReal + (negativeMoment cL (w + q)).toReal at hdReal
  have heq : (d.kappa (w + q)).toReal = (c.Psi q).toReal := by
    dsimp only [k, b] at hdReal
    linear_combination hdReal - hshift - hcReal
  rw [← EReal.coe_toReal (htop.mpr hf) (kappa_ne_bot d _),
    ← EReal.coe_toReal hf (psi_ne_bot c q), heq]

end T51

/-- The locally largest representation of the Laplace exponent, Theorem 5.1 (`thm:kappaphi`). -/
theorem theorem5_1_proof : Theorem5_1 := by
  intro c r hr hm
  have hiff (w : ℝ) (hw : 0 ≤ w) :
      (∃ cL, c.IsLocallyLargestRep w cL) ↔ c.PassesTests w r := by
    constructor
    · rintro ⟨cL, hrep⟩
      obtain ⟨_, hlevy, _⟩ := T51.data_of_rep hw hr hm hrep
      have hsym := (T51.symmetry_and_measure_of_tilted hrep.1 hlevy).1
      refine ⟨hsym, T51.testForm cL cL.killing cL.drift,
        T51.analyticTest_of_rep hw hr hm hrep, ?_⟩
      rw [T51.testForm_killingCombination]
      positivity
    · exact T51.exists_rep_of_passesTests hw hr hm
  have huniq (w : ℝ) (hw : 0 ≤ w) (c₁ c₂ : Characteristics)
      (h₁ : c.IsLocallyLargestRep w c₁) (h₂ : c.IsLocallyLargestRep w c₂) : c₁ = c₂ :=
    T51.rep_unique hw hr hm h₁ h₂
  refine ⟨?_, T51.existsUnique_representation_iff hiff huniq⟩
  intro w hw
  refine ⟨hiff w hw, huniq w hw, fun cL F hrep hF => ?_⟩
  obtain ⟨hσ, hlevy, _⟩ := T51.data_of_rep hw hr hm hrep
  obtain ⟨_, hrestrict, hatom⟩ := T51.symmetry_and_measure_of_tilted hrep.1 hlevy
  exact ⟨hσ.symm, hrestrict, hatom, T51.killing_of_rep hw hr hm hrep hF⟩

end GrowthFragmentationMartingales
