/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedSpineSeparation
public import GrowthFragmentationMartingales.Proofs.P46.AreaCylinder

public section

open MeasureTheory Set PlanarMapsGrowthFragmentations
open scoped NNReal ENNReal Classical

namespace GrowthFragmentationMartingales.T68W

open N6 N21 N28

private theorem kappaThetaCell_levy_Iic_neg_log_two {θ : ℝ} (hθ : θ ∈ Ioo (1/2 : ℝ) (3/2))
    {c : Characteristics} (hc : IsKappaThetaCell θ c) : c.levy (Iic (-Real.log 2)) = 0 := by
  let : NullSingletonClass c.levy := T68R.noAtoms_kappaThetaCell_levy hθ hc
  rw [show Iic (-Real.log 2) = Iio (-Real.log 2) ∪ {-Real.log 2} by
    ext z
    simp only [mem_Iic,mem_union,mem_Iio,mem_singleton_iff,le_iff_lt_or_eq]]
  have H := measure_union_le (μ := c.levy) (Iio (-Real.log 2)) {-Real.log 2}
  have h := (P66.kappaThetaCell_data hθ hc).2
  rw [h, KappaTheta.levyMeasure_Iio_neg_log_two,← h,measure_singleton,add_zero] at H
  exact nonpos_iff_eq_zero.mp H

private theorem spineLabel_negJump_pos {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} {n r j : ℕ}
    (hfin : ∀ k, birthTime α x y ζ (leafAncestor ℓ k) ≠ ⊤)
    (hr : labelDaughter α x y ζ ℓ n r = some j) :
    let f := cell α x y ζ (leafAncestor ℓ n)
    0 < negJump f (negJumpTime f j).toNNReal := by
  dsimp only
  have hh := hfin (n+1)
  rw [leafAncestor_succ,birthTime,ENNReal.add_ne_top] at hh
  have hj := ne_top_of_le_ne_top hh.2 (labelDaughter_some_spec hr).1
  obtain ⟨s,hs⟩ := negJumpTime_ne_top_iff.mp hj
  rw [negJumpTime_of_rank hs,ENNReal.toNNReal_coe]
  exact hs.1

/-- Under the upper tilt, each genuine spine label has the bit obtained
by comparing the visible tagged mass and the relinquished side mass. -/
theorem ae_upperTilted_spine_label_bit {θ : ℝ} (hθ : θ ∈ Ioo (1/2 : ℝ) (3/2))
    {c : Characteristics} (hc : IsKappaThetaCell θ c)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (h : IsCellDriving c ξ ζ μ)
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw (1-θ) 1 ξ ζ μ (θ+3/2) P) :
    ∀ᵐ w ∂P, ∀ n r j, labelDaughter (1-θ) 1 (ξ w.1) (ζ w.1) w.2 n r = some j →
      let f := fun t => (taggedPath (1-θ) 1 (ξ w.1) (ζ w.1) w.2 t).1
      let t := (labelBirthTime (1-θ) 1 (ξ w.1) (ζ w.1) w.2 n r).toNNReal
      f t ≠ drop f t ∧ decide (f t < drop f t) = decide (j = w.2 n) := by
  filter_upwards [ae_leafAncestor_birthTime_ne_top h hP,
    ae_tilted_strictDaughter h hP (kappaThetaCell_levy_Iic_neg_log_two hθ hc)] with w hfin hs
  intro n r j hr
  exact tagged_spine_label_bit (fun u => (h.isDriver u).cadlag w.1)
    (fun u => (h.isDriver u).zero w.1) hfin hr (hs _ _ (spineLabel_negJump_pos hfin hr))

/-- The area-tilted spine has the same binary identification, including
labels at which the mark switches to a newborn daughter. -/
theorem ae_areaTilted_spine_label_bit {θ : ℝ} (hθ : θ ∈ Ioo (1/2 : ℝ) (3/2))
    {c : Characteristics} (hc : IsKappaThetaCell θ c)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (h : IsCellDriving c ξ ζ μ)
    {Ar : Ω → Measure (ℕ → ℕ)}
    (hAr : ∀ᵐ w ∂μ, IsAreaMeasure (1-θ) 1 (ξ w) (ζ w) (θ+1/2) (Ar w))
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsAreaTiltedLaw 1 μ (θ+1/2) Ar P) :
    ∀ᵐ w ∂P, ∀ n r j, labelDaughter (1-θ) 1 (ξ w.1) (ζ w.1) w.2 n r = some j →
      let f := fun t => (taggedPath (1-θ) 1 (ξ w.1) (ζ w.1) w.2 t).1
      let t := (labelBirthTime (1-θ) 1 (ξ w.1) (ζ w.1) w.2 n r).toNNReal
      f t ≠ drop f t ∧ decide (f t < drop f t) = decide (j = w.2 n) := by
  obtain ⟨c',hc',ha,hl⟩ := P52.exists_admissible_kappaTheta_cell ⟨hθ.1,hθ.2.le⟩
  have he := P66.kappaThetaCell_unique hθ.1 hc hc'
  have ha' : c.IsAdmissible (θ+3/2) := he.symm ▸ ha
  have hl' : c.IsLowerRoot (θ+1/2) (θ+3/2) := he.symm ▸ hl
  have hTilt := N20.isTiltedLaw_of_isAreaTiltedLaw h ha' hl' hAr hP
  filter_upwards [ae_leafAncestor_birthTime_ne_top h hTilt,
    ae_areaTilted_strictDaughter h hP (kappaThetaCell_levy_Iic_neg_log_two hθ hc)] with w hfin hs
  intro n r j hr
  exact tagged_spine_label_bit (fun u => (h.isDriver u).cadlag w.1)
    (fun u => (h.isDriver u).zero w.1) hfin hr (hs _ _ (spineLabel_negJump_pos hfin hr))

end GrowthFragmentationMartingales.T68W
