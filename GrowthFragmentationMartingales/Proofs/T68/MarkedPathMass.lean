/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.InfiniteCylinder
public import GrowthFragmentationMartingales.Proofs.T68.PointedCylinder
public import GrowthFragmentationMartingales.Proofs.T68.PeelingRatios

public section

open MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68

private theorem tilted_endpoint (W₀ W₁ D₀ D₁ : ℝ)
    (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) (hD₀ : 0 < D₀) :
    ENNReal.ofReal (W₁ / W₀) * ENNReal.ofReal ((D₁ / W₁) / (D₀ / W₀)) =
      ENNReal.ofReal (D₁ / D₀) := by
  rw [← ENNReal.ofReal_mul (div_nonneg hW₁.le hW₀.le)]
  congr 1
  field_simp [hW₀.ne', hW₁.ne', hD₀.ne']

private theorem W_pos {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {k : ℕ} (hk : 0 < k) : 0 < ordinaryWeight q γ k :=
  mul_pos (ENNReal.toReal_pos (partWfull_pos hq hk).ne' (partWfull_ne_top hq hk))
    (pow_pos hq.2.2.1 _)

private theorem pointed_correction {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {p k : ℕ} (hp : 0 < p) (hk : 0 < k) :
    (partWfull q p / partWpt q p) * (partWpt q k / partWfull q k) =
      ENNReal.ofReal (fDown q γ k / fDown q γ p) := by
  have hp' := fDown_pos hq hp
  have hk' := fDown_pos hq hk
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (ENNReal.div_ne_top (partWfull_ne_top hq hp) (partWpt_pos hq hp).ne')
      (ENNReal.div_ne_top (partWpt_ne_top hq hk) (partWfull_pos hq hk).ne'))
    ENNReal.ofReal_ne_top).mp
  have hD (j : ℕ) (hj : 0 < j) : fDown q γ j =
      (partWpt q j).toReal / (partWfull q j).toReal := by
    have H := congrArg ENNReal.toReal (ofReal_fDown_eq hq hj)
    simpa only [ENNReal.toReal_ofReal (fDown_pos hq hj).le, ENNReal.toReal_div] using H
  rw [ENNReal.toReal_ofReal (div_nonneg hk'.le hp'.le), hD p hp, hD k hk]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div]
  field_simp [(ENNReal.toReal_pos (partWfull_pos hq hp).ne' (partWfull_ne_top hq hp)).ne',
    (ENNReal.toReal_pos (partWfull_pos hq hk).ne' (partWfull_ne_top hq hk)).ne',
    (ENNReal.toReal_pos (partWpt_pos hq hp).ne' (partWpt_ne_top hq hp)).ne']

/-- If the ordinary history cylinder is expressed as a reference-prefix factor
times its endpoint ratio, the indexed infinite-mark cylinder has the same
reference factor with the endpoint ratio of `hUp`. -/
theorem infiniteMarkedCylinder_endpoint {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {m : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm) {ℓ n : ℕ}
    (hp : m.perimeter = 2 * ℓ) {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ)
    (j : Fin (A.explore m n).holes.length) (R : ℝ≥0∞)
    (hR : cylinderMass q ℓ A m n =
      R * ENNReal.ofReal (ordinaryWeight q γ ((A.explore m n).holes[j].length / 2) /
        ordinaryWeight q γ ℓ)) :
    μ (infiniteMarkedCylinder A n j) =
      R * ENNReal.ofReal (hUp ((A.explore m n).holes[j].length / 2) / hUp ℓ) := by
  let k := (A.explore m n).holes[j].length / 2
  have hℓ : 0 < ℓ := by have H := perimeter_pos m; omega
  have hk : 0 < k := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)) (List.getElem_mem j.isLt)
  rw [measure_infiniteMarkedCylinder A n hq hp hμ j]
  change ENNReal.ofReal (fUp q γ k / fUp q γ ℓ) * cylinderMass q ℓ A m n = _
  rw [hR]
  unfold fUp
  change ENNReal.ofReal ((hUp k / ordinaryWeight q γ k) / (hUp ℓ / ordinaryWeight q γ ℓ)) *
      (R * ENNReal.ofReal (ordinaryWeight q γ k / ordinaryWeight q γ ℓ)) = _
  calc
    _ = R * (ENNReal.ofReal (ordinaryWeight q γ k / ordinaryWeight q γ ℓ) *
      ENNReal.ofReal ((hUp k / ordinaryWeight q γ k) / (hUp ℓ / ordinaryWeight q γ ℓ))) := by ring
    _ = _ := congrArg (R * ·) (tilted_endpoint _ _ _ _ (W_pos hq hℓ) (W_pos hq hk) (hUp_pos hℓ))

/-- The pointed analogue uses the endpoint ratio of `hDown`. -/
theorem pointedMarkedCylinder_endpoint {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {m : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm) {ℓ n : ℕ} (hp : m.perimeter = 2 * ℓ)
    (j : Fin (A.explore m n).holes.length) (R : ℝ≥0∞)
    (hR : cylinderMass q ℓ A m n =
      R * ENNReal.ofReal (ordinaryWeight q γ ((A.explore m n).holes[j].length / 2) /
        ordinaryWeight q γ ℓ)) :
    pointedBoltzmannLaw q ℓ
      {p | (A.explore m n).Same (A.explore p.map n) ∧ PointedInHole A n j Set.univ p ∧
        HolesFilledIn (A.explore p.map n) (fun _ => Set.univ) {j.val}} =
      R * ENNReal.ofReal (hDown ((A.explore m n).holes[j].length / 2) / hDown ℓ) := by
  let k := (A.explore m n).holes[j].length / 2
  have hℓ : 0 < ℓ := by have H := perimeter_pos m; omega
  have hk : 0 < k := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)) (List.getElem_mem j.isLt)
  rw [pointed_cylinderMass_eq_ordinary_mul hq A hp j, mul_assoc, pointed_correction hq hℓ hk, hR]
  unfold fDown
  change R * ENNReal.ofReal (ordinaryWeight q γ k / ordinaryWeight q γ ℓ) *
      ENNReal.ofReal ((hDown k / ordinaryWeight q γ k) / (hDown ℓ / ordinaryWeight q γ ℓ)) = _
  rw [mul_assoc, tilted_endpoint _ _ _ _ (W_pos hq hℓ) (W_pos hq hk) (N12.hDown_pos ℓ)]

end GrowthFragmentationMartingales.T68
