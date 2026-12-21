/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Shift.Identity

/-!
# Proof of `ExistsShift`

The explicit tilted characteristics of Lemma 2.1 (`Lphi+`), and the companion existence statement.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales

/-- The characteristics obtained by exponential tilting and by adding the transformed negative
jumps have exponent `q ↦ κ(q + ω)`. -/
theorem exists_shift_tilted (c : Characteristics) (ω : ℝ) (hω : 0 < ω)
    (hκ : c.kappa ω = 0)
    (hfin : ∃ r : ℝ, 0 < r ∧ ∀ q ∈ Icc ω (ω + r), c.kappa q ≠ ⊤) :
    ∃ c' : Characteristics, c'.killing = 0 ∧ c'.sigmaSq = c.sigmaSq ∧
      c'.levy = tiltedLevy c ω ∧ c'.IsShiftOf c ω := by
  obtain ⟨r, hr, hfin⟩ := hfin
  have hexp : ∃ r : ℝ, 0 < r ∧ N2Shift.largeMoment c (r + ω) ≠ ⊤ := by
    refine ⟨r, hr, N2Shift.largeMoment_ne_top_of_kappa_ne_top (hfin (r + ω) ?_)⟩
    exact ⟨by linarith, by linarith⟩
  refine ⟨N2Shift.shiftedCharacteristics c ω hω hκ hexp, rfl, rfl, rfl, ?_⟩
  intro q hq
  exact N2Shift.shiftedCharacteristics_isShiftOf c ω q hω hκ hexp hq

/-- The shifted characteristics exist (Lemma 2.1, `Lphi+`). -/
theorem existsShift_proof : ExistsShift := by
  intro c ω hω hκ hfin
  obtain ⟨c', _hk, _hs, _hl, hshift⟩ := exists_shift_tilted c ω hω hκ hfin
  exact ⟨c', hshift⟩

end GrowthFragmentationMartingales
