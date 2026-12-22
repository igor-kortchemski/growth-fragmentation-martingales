/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Conditional
public import GrowthFragmentationMartingales.Proofs.S42.LabelSizeOfPath
public import GrowthFragmentationMartingales.Proofs.T42.PathSideProduct
public import GrowthFragmentationMartingales.Proofs.P46.AreaCylinder

/-!
# The conditional form of Theorems 4.2 and 4.7: proofs

The jump sizes are functions of the tagged path by `N28.exists_labelJumpSize_eq`; the identity
between means is `N21.sideProduct_of_isTiltedLaw`, at either root.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales

/-- The conditional form of the side-family law, under the tilted law at any root. -/
theorem sideFamiliesCondIndep_of_isTiltedLaw {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} {α x q : ℝ}
    (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (h : IsCellDriving c ξ ζ μ) {P : Measure (Ω × (ℕ → ℕ))}
    (hP : IsTiltedLaw α x ξ ζ μ q P) : SideFamiliesCondIndep α x ξ ζ μ P := by
  choose J hJ hJe using fun l : ℕ × ℕ => N28.exists_labelJumpSize_eq hq hneg h hP l.1 l.2
  refine ⟨J, hJ, hJe, fun S G hG H hH => ?_⟩
  rw [N21.sideProduct_of_isTiltedLaw hx hq hneg h hP S G hG H hH]
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.mpr hJe] with p hp
  simp only [hp]

/-- The conditional form of Theorem 4.2(ii). -/
theorem theorem4_2_conditional : Theorem4_2Conditional := by
  intro c wp α hc Ω _ μ ξ ζ h P hP
  exact sideFamiliesCondIndep_of_isTiltedLaw one_pos ⟨hc.2.1.le, hc.2.2.2.1⟩ hc.1 h hP

/-- The conditional form of Theorem 4.7(ii). -/
theorem theorem4_7_conditional : Theorem4_7Conditional := by
  intro c wp wm α hc hlo Ω _ μ ξ ζ h A hA P hP
  exact sideFamiliesCondIndep_of_isTiltedLaw one_pos ⟨hlo.1.le, hlo.2.2.1⟩ hc.1 h
    (N20.isTiltedLaw_of_isAreaTiltedLaw h hc hlo hA hP (α := α))

end GrowthFragmentationMartingales
