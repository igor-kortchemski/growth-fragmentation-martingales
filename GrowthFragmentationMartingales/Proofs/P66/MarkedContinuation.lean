/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.OrdinaryContinuation
public import GrowthFragmentationMartingales.Proofs.T68.MarkedPathMass

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 GrowthFragmentationMartingales.T68 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P66

private theorem orientedRate_nonneg {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (s : OrientedStep) : 0 ≤ s.rate q γ := by
  have hγ := hq.2.2.1
  have hw (z : ℤ) : 0 ≤ stepLaw q γ z := by unfold stepLaw; split <;> positivity
  cases s with
  | discovery k => exact hw _
  | gluing k b => exact div_nonneg (hw _) (by norm_num)

/-- Factor the ordinary mass at the old cylinder by its perimeter ratio,
and carry the same factor into the new oriented cylinder. -/
theorem oriented_cylinder_factors {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {A : EdgePeelingAlgorithm} {m : BMap} [Finite m.Dart] {j ℓ p k : ℕ}
    (hℓ : m.perimeter = 2 * ℓ) {s : OrientedStep} (hs : RealizedLetter (m := m) A j p k s) :
    ∃ R : ℝ≥0∞,
      cylinderMass q ℓ A m j = R * ENNReal.ofReal (ordinaryWeight q γ p / ordinaryWeight q γ ℓ) ∧
      cylinderMass q ℓ A m (j + 1) = R * ENNReal.ofReal (s.rate q γ) *
        ENNReal.ofReal (ordinaryWeight q γ k / ordinaryWeight q γ ℓ) := by
  let W := ordinaryWeight q γ
  have hW (l : ℕ) : 0 < W l := tiltedPartition_pos hq l
  let a := ENNReal.ofReal (W p / W ℓ)
  let R := cylinderMass q ℓ A m j / a
  have hR : cylinderMass q ℓ A m j = R * a := by
    exact (ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr (div_pos (hW p) (hW ℓ))).ne'
      ENNReal.ofReal_ne_top).symm
  have hν := orientedRate_nonneg hq s
  refine ⟨R, hR, ?_⟩
  rw [hs.cylinder_ratio hq A hℓ, hR]
  change R * a * ENNReal.ofReal (s.rate q γ * (W k / W p)) =
    R * ENNReal.ofReal (s.rate q γ) * ENNReal.ofReal (W k / W ℓ)
  rw [ENNReal.ofReal_mul hν, mul_mul_mul_comm R a, mul_assoc,
    ← ENNReal.ofReal_mul (div_pos (hW p) (hW ℓ)).le]
  have he : W p / W ℓ * (W k / W p) = W k / W ℓ := by
    field_simp [(hW p).ne']
  rw [he, mul_assoc]

private theorem endpoint_ratio {D : ℕ → ℝ} {ℓ p k : ℕ} (hℓ : 0 < D ℓ) (hp : 0 < D p)
    (R : ℝ≥0∞) (r : ℝ) (hr : 0 ≤ r) :
    R * ENNReal.ofReal r * ENNReal.ofReal (D k / D ℓ) =
      (R * ENNReal.ofReal (D p / D ℓ)) * ENNReal.ofReal (r * (D k / D p)) := by
  have he : D p / D ℓ * (D k / D p) = D k / D ℓ := by field_simp [hp.ne']
  calc
    _ = (R * ENNReal.ofReal r) *
        (ENNReal.ofReal (D p / D ℓ) * ENNReal.ofReal (D k / D p)) := by
      rw [← ENNReal.ofReal_mul (div_pos hp hℓ).le, he]
    _ = _ := by rw [ENNReal.ofReal_mul hr]; ac_rfl

/-- A transition between two indexed infinite-mark cylinders is an
oriented walk step weighted by the ratio of `hUp`. -/
theorem infiniteMarkedCylinder_oriented_ratio
    {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {A : EdgePeelingAlgorithm} {m : BMap} [Finite m.Dart] {j ℓ p k : ℕ}
    (hℓ : m.perimeter = 2 * ℓ) {s : OrientedStep} (hs : RealizedLetter (m := m) A j p k s)
    (i : Fin (A.explore m j).holes.length) (i' : Fin (A.explore m (j + 1)).holes.length)
    (hi : (A.explore m j).holes[i].length / 2 = p)
    (hi' : (A.explore m (j + 1)).holes[i'].length / 2 = k)
    {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ) :
    μ (infiniteMarkedCylinder A (j + 1) i') =
      μ (infiniteMarkedCylinder A j i) * ENNReal.ofReal (s.rate q γ * (hUp k / hUp p)) := by
  obtain ⟨R, hR, hR'⟩ := oriented_cylinder_factors hq hℓ hs
  rw [infiniteMarkedCylinder_endpoint hq A hℓ hμ i R (by rwa [hi]),
    infiniteMarkedCylinder_endpoint hq A hℓ hμ i' (R * ENNReal.ofReal (s.rate q γ))
      (by rwa [hi']), hi, hi']
  apply endpoint_ratio
  · exact hUp_pos (by have := perimeter_pos m; omega)
  · exact hUp_pos (hi ▸ hole_halfPerimeter_pos
      (frontier_of_reachable (perimeter_pos m) (explore_reachable A m j)) (List.getElem_mem i.isLt))
  · exact orientedRate_nonneg hq s

/-- A transition between two indexed visible-mark cylinders is an
oriented walk step weighted by the ratio of `hDown`. -/
theorem pointedVisibleCylinder_oriented_ratio
    {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {A : EdgePeelingAlgorithm} {m : BMap} [Finite m.Dart] {j ℓ p k : ℕ}
    (hℓ : m.perimeter = 2 * ℓ) {s : OrientedStep} (hs : RealizedLetter (m := m) A j p k s)
    (i : Fin (A.explore m j).holes.length) (i' : Fin (A.explore m (j + 1)).holes.length)
    (hi : (A.explore m j).holes[i].length / 2 = p)
    (hi' : (A.explore m (j + 1)).holes[i'].length / 2 = k) :
    pointedBoltzmannLaw q ℓ (pointedVisibleCylinder A (j + 1) i') =
      pointedBoltzmannLaw q ℓ (pointedVisibleCylinder A j i) *
        ENNReal.ofReal (s.rate q γ * (hDown k / hDown p)) := by
  obtain ⟨R, hR, hR'⟩ := oriented_cylinder_factors hq hℓ hs
  rw [measure_congr (ae_pointedVisibleCylinder_eq q ℓ A (j + 1) i'),
    measure_congr (ae_pointedVisibleCylinder_eq q ℓ A j i),
    pointedMarkedCylinder_endpoint hq A hℓ i R (by rwa [hi]),
    pointedMarkedCylinder_endpoint hq A hℓ i' (R * ENNReal.ofReal (s.rate q γ))
      (by rwa [hi']), hi, hi']
  exact endpoint_ratio (N12.hDown_pos _) (N12.hDown_pos _) _ _ (orientedRate_nonneg hq s)

end GrowthFragmentationMartingales.P66
