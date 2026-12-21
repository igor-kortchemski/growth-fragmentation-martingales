/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.RawSubtreeHistory

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

/-- All cells in a tree starting at a nonpositive size are in the cemetery. -/
theorem cell_eq_zero_of_nonpos {α x : ℝ} (hx : x ≤ 0) (ξ : Ulam → Path)
    (ζ : Ulam → ℝ≥0∞) (u : Ulam) : cell α x ξ ζ u = 0 := by
  induction u with
  | nil =>
    funext t
    simp [cell, cellProcess, not_lt.mpr hx]
  | cons j u ih =>
    have h : negJumpSize (0 : Path) j = 0 := by
      classical
      simp [negJumpSize, IsRankedNegJump, negJump]
    funext t
    simp [cell, ih, h, cellProcess]

/-- At fixed root, the initial generation of an assembled tree has constant
cell history as the chosen daughter sample varies. -/
theorem genFiltration_assembleSamples_zero_le {E : Type*} [MeasurableSpace E]
    (α x : ℝ) (ξ : E → Path) (ζ : E → ℝ≥0∞) (d : E) (D : ℕ → Ulam → E) (j : ℕ) :
    let Y (W : Ulam → E) := assembleTreeSamples d (fun k => if k = j then W else D k)
    genFiltration α x (fun W v => ξ (Y W v)) (fun W v => ζ (Y W v)) 0 ≤ ⊥ := by
  dsimp only
  apply iSup₂_le
  intro u hu
  have hn : u = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hu)
  subst u
  apply iSup_le
  intro t
  change MeasurableSpace.comap (fun _ : Ulam → E => cellProcess α x (ξ d) (ζ d) t) inferInstance ≤ ⊥
  exact measurable_const.comap_le

/-- The constant tilted tree kernel may be evaluated at any positive mass. -/
theorem tiltedTreeKernel_eq_at_one {E : Type} [MeasurableSpace E] {μ : Measure E}
    {ξ : E → Path} {ζ : E → ℝ≥0∞} {c : Characteristics} (hξ : IsDriver c ξ ζ μ)
    (α : ℝ) {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (z : PositiveMass) :
    tiltedTreeKernel hξ α hq hneg z = tiltedTreeKernel hξ α hq hneg ⟨1, one_pos⟩ := by
  unfold tiltedTreeKernel
  rw [Kernel.map_apply _ (measurable_flattenDriverRows.prodMap measurable_id),
    Kernel.map_apply _ (measurable_flattenDriverRows.prodMap measurable_id)]
  rfl

/-- With the mother and off-tag rows fixed, the birth-weighted tilted
subtree gives the next genealogical weight. This also covers the first
generation cylinder and missing daughters. -/
theorem lintegral_fixedMother_tilt {E : Type} [MeasurableSpace E]
    {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞} {c : Characteristics}
    (hξ : IsDriver c ξ ζ μ) {α x q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (d : E) (D : ℕ → Ulam → E) (j : ℕ) (u : Ulam) {F : (Ulam → E) → ℝ≥0∞} :
    let z := negJumpSize (cellProcess α x (ξ d) (ζ d)) j
    let Y (W : Ulam → E) := assembleTreeSamples d (fun k => if k = j then W else D k)
    Measurable[genFiltration α x (fun W v => ξ (Y W v)) (fun W v => ζ (Y W v)) u.length] F →
    N20.birthWeight q z * (∫⁻ p in {p | leafAncestor p.2 u.length = u}, F p.1
      ∂tiltedTreeKernel hξ α hq hneg ⟨1, one_pos⟩) =
      ∫⁻ W, N20.birthWeight q (cell α x (fun v => ξ (Y W v)) (fun v => ζ (Y W v)) (u ++ [j]) 0) *
        F W ∂(Measure.infinitePi fun _ : Ulam => μ) := by
  let := hξ.isProbabilityMeasure
  let := (isMarkovKernel_tiltedTreeKernel hξ α hq hneg).isProbabilityMeasure ⟨1, one_pos⟩
  intro z Y hF
  have he (W : Ulam → E) : cell α x (fun v => ξ (Y W v)) (fun v => ζ (Y W v)) (u ++ [j]) =
      cell α z (fun v => ξ (W v)) (fun v => ζ (W v)) u := by
    have hh := cell_assembleSamples_daughter ξ ζ α x d (fun k => if k = j then W else D k) j u
    simpa only [ite_true] using hh
  by_cases hz : 0 < z
  · cases u with
    | nil =>
      have hF' := hF.mono (genFiltration_assembleSamples_zero_le α x ξ ζ d D j) le_rfl
      obtain ⟨a, ha⟩ := eq_const_of_measurable_bot hF'
      have hset : {p : (Ulam → E) × (ℕ → ℕ) | leafAncestor p.2 ([] : Ulam).length = []} = univ := by
        ext p
        simp [leafAncestor_zero]
      rw [hset, Measure.restrict_univ, ha, lintegral_const, measure_univ, mul_one]
      have hI : (∫⁻ W, N20.birthWeight q (cell α x (fun v => ξ (Y W v))
          (fun v => ζ (Y W v)) ([] ++ [j]) 0) * a ∂(Measure.infinitePi fun _ : Ulam => μ)) =
          ∫⁻ _ : Ulam → E, N20.birthWeight q z * a ∂(Measure.infinitePi fun _ : Ulam => μ) := by
        apply lintegral_congr_ae
        filter_upwards [N20.ae_birthWeight_cell_zero (isCellDriving_iidTree hξ) α z q []] with W hW
        rw [he W, hW]
        rfl
      rw [hI, lintegral_const, measure_univ, mul_one]
    | cons k u =>
      have ht := lintegral_treeKernel_subtreeCylinder hξ hq hneg d D j (u := k :: u) rfl hz hF
      rw [tiltedTreeKernel_eq_at_one hξ α hq hneg ⟨z, hz⟩] at ht
      exact ht
  · have hh (W : Ulam → E) : cell α x (fun v => ξ (Y W v)) (fun v => ζ (Y W v)) (u ++ [j]) = 0 :=
      (he W).trans (cell_eq_zero_of_nonpos (le_of_not_gt hz) _ _ _)
    simp [N20.birthWeight, hz, hh]

end GrowthFragmentationMartingales.N21
