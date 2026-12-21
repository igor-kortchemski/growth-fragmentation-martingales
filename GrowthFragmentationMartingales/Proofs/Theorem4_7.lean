/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.P46.AreaCylinder
public import GrowthFragmentationMartingales.Proofs.T42.PathSideProduct
public import GrowthFragmentationMartingales.Proofs.T47.TaggedLaw

/-!
# The lower-root spinal decomposition (Theorem 4.7, `T9`)

1. `N20.isTiltedLaw_of_isAreaTiltedLaw` converts the area tilt to the
   genealogical tilt at the lower root.
2. The interval between the two roots gives the finite right strip
   required by `N21.T47.markedDriver_pathLaw_eq` and
   `N21.T47.lintegral_taggedPath_eq_spinePath_of_root`. The latter
   uses the physical segment comparison from Theorem 4.2 (T2).
3. `N21.sideProduct_of_isTiltedLaw` gives the conditional P7 product
   at the lower root. Together these give
   `theorem4_7_proof : Theorem4_7`.
-/

public section

open Set

namespace GrowthFragmentationMartingales

/-- Theorem 4.7 (T9). -/
theorem theorem4_7_proof : Theorem4_7 := by
  intro c wp wm α had hlo Ω _ μ ξ ζ h A hA P hP Ω' _ ν η N hη
  have ht := N20.isTiltedLaw_of_isAreaTiltedLaw h had hlo hA hP (α := α)
  have hroot : c.IsRoot wm := ⟨hlo.1.le, hlo.2.2.1⟩
  have hr : 0 < wp - wm := sub_pos.mpr hlo.2.1
  have hstrip (a : ℝ) (ha : a ∈ Icc 0 (wp - wm)) : c.kappa (a + wm) ≠ ⊤ :=
    hlo.2.2.2.1 (a + wm) ⟨le_add_of_nonneg_left ha.1, by linarith [ha.2]⟩
  exact ⟨fun _ hG =>
    N21.T47.lintegral_taggedPath_eq_spinePath_of_root hlo.1 hroot.2 had.1 hr hstrip h ht hη hG,
    N21.sideProduct_of_isTiltedLaw one_pos hroot had.1 h ht⟩

end GrowthFragmentationMartingales
