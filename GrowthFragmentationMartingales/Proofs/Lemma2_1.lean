/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.ExistsShift
public import GrowthFragmentationMartingales.Proofs.DriverLLN.Main

/-!
# Proof of `Lemma2_1`

The analytic part (`lemma2_1_analytic`) and the drift of the drivers of the shifted
characteristics (`driver_tendsto_atTop`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales

/-- The analytic conclusions of Lemma 2.1 (`Lphi+`): the explicit shifted characteristics, the
value at zero and the positive derivative at the origin. -/
theorem lemma2_1_analytic : ∀ (c : Characteristics) (ωp : ℝ), c.IsAdmissible ωp →
    ∃ c' : Characteristics, c'.killing = 0 ∧ c'.sigmaSq = c.sigmaSq ∧
      c'.levy = tiltedLevy c ωp ∧ c'.IsShiftOf c ωp ∧ c'.Psi 0 = 0 ∧
      (∃ d : ℝ, 0 < d ∧ HasDerivAt c.kappaReal d ωp ∧
        HasDerivWithinAt (fun q => (c'.Psi q).toReal) d (Ici 0) 0) := by
  intro c ωp hadm
  obtain ⟨hω, hfin, hκ, d, hd, hderiv⟩ := hadm.2
  have hinterval : ∃ r : ℝ, 0 < r ∧ ∀ q ∈ Icc ωp (ωp + r), c.kappa q ≠ ⊤ := by
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hfin
    refine ⟨(b - ωp) / 2, by linarith [hab.2], ?_⟩
    intro q hq
    apply hsub
    exact ⟨lt_of_lt_of_le hab.1 hq.1, by linarith [hq.2, hab.2]⟩
  obtain ⟨c', hk, hs, hl, hshift⟩ := exists_shift_tilted c ωp hω hκ hinterval
  refine ⟨c', hk, hs, hl, hshift, ?_, d, hd, hderiv, ?_⟩
  · have h := hshift 0 le_rfl
    rw [zero_add, hκ] at h
    exact h
  · have hderiv' : HasDerivAt c.kappaReal d (0 + ωp) := by simpa using hderiv
    have hdshift : HasDerivAt (fun q => c.kappaReal (q + ωp)) d 0 :=
      hderiv'.comp_add_const 0 ωp
    apply hdshift.hasDerivWithinAt.congr
    · intro q hq
      exact congrArg EReal.toReal (hshift q hq)
    · exact congrArg EReal.toReal (hshift 0 le_rfl)

/-- **Lemma 2.1** (`Lphi+`). -/
theorem lemma2_1_proof : Lemma2_1 := by
  intro c ωp hadm
  obtain ⟨c', hk, hs, hl, hshift, h0, d, hd, hderivκ, hderiv⟩ := lemma2_1_analytic c ωp hadm
  refine ⟨c', hk, hs, hl, hshift, h0, ⟨d, hd, hderivκ, hderiv⟩, ?_⟩
  intro Ω _ μ η ζ hη
  exact driver_tendsto_atTop c' hk h0 ⟨d, hd, hderiv⟩ μ η ζ hη

end GrowthFragmentationMartingales
