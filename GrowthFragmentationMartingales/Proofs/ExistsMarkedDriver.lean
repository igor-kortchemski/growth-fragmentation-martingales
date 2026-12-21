/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.T33.MarkedSpine

/-!
# Proof of `ExistsMarkedDriver`

1. `N20.exists_markedDriver_of_root` constructs a marked driver at a positive root with a
   finite positive exponential moment to its right.
2. `existsMarkedDriver_proof : ExistsMarkedDriver` supplies that moment at the upper and lower roots.
-/

public section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace GrowthFragmentationMartingales

/-- The construction depends only on the root and a finite exponential moment to its right. -/
theorem N20.exists_markedDriver_of_root {c : Characteristics} {w : ℝ}
    (hw : 0 < w) (hroot : c.kappa w = 0) (hneg : c.levy (Iio 0) ≠ 0)
    (hexp : ∃ r : ℝ, 0 < r ∧ N2Shift.largeMoment c (r + w) ≠ ⊤) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (η : Ω → Path) (N : Ω → ℝ≥0 → ℕ),
      IsMarkedDriver c w η N ν := by
  obtain ⟨Ω, mΩ, ν, η, ζ, hη⟩ :=
    exists_driver (N13.esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp)
  exact ⟨N13.SpineSample Ω, inferInstance, _, _, _, N13.isMarkedDriver_markedSpine hw hroot hneg hη⟩

/-- Marked spine drivers exist at the upper root and at any specified lower root. -/
theorem existsMarkedDriver_proof : ExistsMarkedDriver := by
  intro c wp w hc h
  rcases h with rfl | hm
  · obtain ⟨r, hr, hstrip⟩ := N13.exists_esscher_strip hc
    exact N20.exists_markedDriver_of_root hc.2.1 hc.2.2.2.1 hc.1
      ⟨r, hr, (N2Shift.psi_ne_top_iff c (r + w)).mp (hstrip r ⟨hr.le, le_rfl⟩)⟩
  · refine N20.exists_markedDriver_of_root hm.1 hm.2.2.1 hc.1 ⟨wp - w, sub_pos.mpr hm.2.1, ?_⟩
    rw [sub_add_cancel]
    exact N2Shift.largeMoment_ne_top_of_kappa_ne_top (hc.2.2.2.1.symm ▸ EReal.zero_ne_top)

end GrowthFragmentationMartingales
