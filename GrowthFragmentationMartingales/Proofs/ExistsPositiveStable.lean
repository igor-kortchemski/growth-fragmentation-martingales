/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.Stable.Subordinator

public section

open MeasureTheory

namespace GrowthFragmentationMartingales

/-- The probability law of the normalized positive stable variable. -/
theorem existsPositiveStable_proof : ExistsPositiveStable := by
  intro β hβ
  let g := Real.Gamma (1 + 1 / β)
  have hg : 0 < g := by
    exact Real.Gamma_pos_of_pos (by have := hβ.1; positivity)
  have ht := Real.rpow_pos_of_pos hg β
  obtain ⟨Q, hQ⟩ := N10.exists_subordinatorMarginal hβ.1 hβ.2 (g ^ β) ht.le
  refine ⟨Q, inferInstance, N10.subordinatorMarginal_Iic_zero hβ.1 ht Q hQ, ?_⟩
  intro s hs
  rcases hs.eq_or_lt with rfl | hs
  · simp [Real.zero_rpow hβ.1.ne']
  · simpa only [neg_mul, ← Real.mul_rpow hg.le hs.le] using (hQ s hs).2

end GrowthFragmentationMartingales
