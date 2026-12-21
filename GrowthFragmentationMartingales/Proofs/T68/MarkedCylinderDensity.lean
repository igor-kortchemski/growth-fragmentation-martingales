/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.MarkedPathMass
public import GrowthFragmentationMartingales.Proofs.P66.InfiniteWatchCover

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68

/-- At the same terminal slot, the infinite and pointed cylinder
masses differ by the terminal-to-initial perimeter ratio. -/
theorem measure_infiniteMarkedCylinder_eq_pointed_mul
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {m : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm) {ℓ n : ℕ}
    (hp : m.perimeter = 2*ℓ) {U : Measure BMap} (hU : IsInfiniteBoltzmann q ℓ U)
    (j : Fin (A.explore m n).holes.length) :
    U (infiniteMarkedCylinder A n j) =
      ENNReal.ofReal (((A.explore m n).holes[j].length / 2 : ℕ) / (ℓ : ℝ)) *
        pointedBoltzmannLaw q ℓ (pointedVisibleCylinder A n j) := by
  let k := (A.explore m n).holes[j].length / 2
  have hℓ : 0 < ℓ := by have H := perimeter_pos m; omega
  have hk : 0 < k := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)) (List.getElem_mem j.isLt)
  let R := cylinderMass q ℓ A m n
  let e := ordinaryWeight q γ k / ordinaryWeight q γ ℓ
  have hpos (p : ℕ) (hp : 0 < p) : 0 < ordinaryWeight q γ p :=
    mul_pos (ENNReal.toReal_pos (partWfull_pos hq hp).ne' (partWfull_ne_top hq hp))
      (pow_pos hq.2.2.1 _)
  have he : 0 < e := div_pos (hpos k hk) (hpos ℓ hℓ)
  let S := R / ENNReal.ofReal e
  have hR : cylinderMass q ℓ A m n = S * ENNReal.ofReal e :=
    (ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr he).ne' ENNReal.ofReal_ne_top).symm
  rw [infiniteMarkedCylinder_endpoint hq A hp hU j S hR,
    measure_congr (ae_pointedVisibleCylinder_eq q ℓ A n j),
    pointedMarkedCylinder_endpoint hq A hp j S hR]
  change S * ENNReal.ofReal (hUp k / hUp ℓ) =
    ENNReal.ofReal ((k : ℝ) / ℓ) * (S * ENNReal.ofReal (hDown k / hDown ℓ))
  rw [mul_left_comm,← ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  congr 2
  have hl' : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  rw [P61.hUp_eq_two_mul_hDown,P61.hUp_eq_two_mul_hDown]
  field_simp [hl'.ne',(N12.hDown_pos ℓ).ne']

end GrowthFragmentationMartingales.T68
