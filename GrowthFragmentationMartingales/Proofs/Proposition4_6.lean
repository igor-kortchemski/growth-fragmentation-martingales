/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.P46.AreaCylinder
public import GrowthFragmentationMartingales.Proofs.Proposition4_1

/-!
# Proof of Proposition 4.6

* `N20.isTiltedLaw_of_isAreaTiltedLaw` identifies the genealogical cylinders of the
  area tilt at the lower root.
* `N20.lintegral_tagged_enrichedPast` applies Proposition 4.1's time cut and
  measurable-test extension at this root.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales

/-- Proposition 4.6 (`P3`). -/
theorem proposition4_6_proof : Proposition4_6 := by
  classical
  intro c wp q α x had hlo hx Ω mΩ μ ξ ζ h A hA P hP t f hf B hB
  have hq : c.IsRoot q := ⟨hlo.1.le, hlo.2.2.1⟩
  have ht := N20.isTiltedLaw_of_isAreaTiltedLaw h had hlo hA hP (α := α)
  have he := N20.lintegral_tagged_enrichedPast h hx hq had.1 ht t hf hB
  have hsum (w : Ω) :
      (∑' u, N20.cellMassTest α x q ξ ζ t f u w) = ∑' u : Ulam,
        if 0 < cellAt α x (ξ w) (ζ w) u t then
          ENNReal.ofReal (cellAt α x (ξ w) (ζ w) u t ^ q) * f (cellAt α x (ξ w) (ζ w) u t)
        else 0 := by
    apply tsum_congr
    intro u
    simp only [N20.cellMassTest, N20.liveTest, N20.birthWeight]
    split_ifs <;> simp [mul_comm]
  simpa only [N20.taggedSizeTest, N20.liveTest, hsum] using he.symm

end GrowthFragmentationMartingales
