/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.DaughterWeights
public import GrowthFragmentationMartingales.Proofs.P41.TaggedIntervals

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N20

open N6

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

private theorem cell_eq_cellProcess (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (u : Ulam) :
    cell α x y l u = cellProcess α (initialSize α x y l u) (y u) (l u) := by
  cases u <;> rfl

/-- The birth size is measurable on the driving space, including absent cells. -/
theorem measurable_initialSize (h : IsCellDriving c ξ ζ μ) (α x : ℝ) (u : Ulam) :
    Measurable (fun w => initialSize α x (ξ w) (ζ w) u) := by
  induction u with
  | nil => exact measurable_const
  | cons j u ih =>
    change Measurable (fun w => negJumpSize (cell α x (ξ w) (ζ w) u) j)
    simp only [cell_eq_cellProcess]
    exact (measurable_ranked_cellProcess ih (N4.measurable_driverPath (h.isDriver u))
      (h.isDriver u).measurable_lifetime α j).2

/-- A fixed cell's birth time is measurable even when it takes the value `∞`. -/
theorem measurable_birthTime (h : IsCellDriving c ξ ζ μ) (α x : ℝ) (u : Ulam) :
    Measurable (fun w => birthTime α x (ξ w) (ζ w) u) := by
  induction u with
  | nil => exact measurable_const
  | cons j u ih =>
    simp only [birthTime, cell_eq_cellProcess]
    exact ih.add (measurable_ranked_cellProcess (measurable_initialSize h α x u)
      (N4.measurable_driverPath (h.isDriver u)) (h.isDriver u).measurable_lifetime α j).1

/-- A fixed cell's path at a fixed age is measurable in the drivers. -/
theorem measurable_cell_eval (h : IsCellDriving c ξ ζ μ) (α x : ℝ) (u : Ulam) (s : ℝ≥0) :
    Measurable (fun w => cell α x (ξ w) (ζ w) u s) := by
  simp only [cell_eq_cellProcess]
  exact measurable_cellProcess_eval (measurable_initialSize h α x u)
    (N4.measurable_driverPath (h.isDriver u)) (h.isDriver u).measurable_lifetime measurable_const α

/-- Every genealogical observation is measurable on the driving space. -/
theorem genFiltration_le (h : IsCellDriving c ξ ζ μ) (α x : ℝ) (n : ℕ) :
    genFiltration α x ξ ζ n ≤ (inferInstance : MeasurableSpace Ω) :=
  iSup₂_le fun u _ => iSup_le fun s => (measurable_cell_eval h α x u s).comap_le

/-- The tagged path decomposes into its contributions on the consecutive birth intervals. -/
theorem tagged_test_eq_tsum (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (ℓ : ℕ → ℕ) (t : ℝ≥0) (f : ℝ → ℝ≥0∞) :
    (if 0 < (taggedPath α x y l ℓ t).1 then f (taggedPath α x y l ℓ t).1 else 0) =
      ∑' n : ℕ, if birthTime α x y l (leafAncestor ℓ n) ≤ t ∧
          (t : ℝ≥0∞) < birthTime α x y l (leafAncestor ℓ (n + 1)) ∧
          0 < cellAt α x y l (leafAncestor ℓ n) t then
        f (cellAt α x y l (leafAncestor ℓ n) t) else 0 := by
  classical
  by_cases ht : (t : ℝ≥0∞) < leafBirthTime α x y l ℓ
  · obtain ⟨n, hn, huniq⟩ := existsUnique_taggedInterval ht
    rw [taggedPath_eq_of_interval hn.1 hn.2, tsum_eq_single n]
    · simp [hn.1, hn.2]
    · intro m hm
      exact ite_eq_right (fun h => hm (huniq m ⟨h.1, h.2.1⟩))
  · rw [taggedPath, ite_eq_right ht]
    have hb (n : ℕ) : birthTime α x y l (leafAncestor ℓ n) ≤ t :=
      (le_iSup (fun k => birthTime α x y l (leafAncestor ℓ k)) n).trans (not_lt.mp ht)
    simp [not_lt.mpr (hb (_ + 1))]

/-- The birth weight can be read from age zero, since an independent driver has positive
lifetime almost surely. -/
theorem ae_birthWeight_cell_zero (h : IsCellDriving c ξ ζ μ) (α x q : ℝ) (u : Ulam) :
    ∀ᵐ w ∂μ, birthWeight q (cell α x (ξ w) (ζ w) u 0) =
      birthWeight q (initialSize α x (ξ w) (ζ w) u) := by
  let := (h.isDriver u).isProbabilityMeasure
  have hl : ∀ᵐ w ∂μ, 0 < ζ w u := by
    apply (ae_iff_measure_eq
      (measurableSet_lt measurable_const (h.isDriver u).measurable_lifetime).nullMeasurableSet).mpr
    simpa using (h.isDriver u).lifetime_gt 0
  filter_upwards [hl] with w hw
  rw [cell_eq_cellProcess]
  let z := initialSize α x (ξ w) (ζ w) u
  change birthWeight q (cellProcess α z (ξ w u) (ζ w u) 0) = birthWeight q z
  by_cases hz : 0 < z
  · have he := N5.cellProcess_eventTime (α := α) ((h.isDriver u).cadlag w) hz (s := 0)
      (show (↑(0 : ℝ≥0) : ℝ≥0∞) < ζ w u by simpa only [ENNReal.coe_zero] using hw)
    simpa [(h.isDriver u).zero w] using congrArg (birthWeight q) he
  · simp [cellProcess, birthWeight, hz]

/-- The cylinder integration version of the tilted-law identity on a cell driving space. -/
theorem lintegral_tagCylinder_of_cellDriving (h : IsCellDriving c ξ ζ μ) {α x q : ℝ}
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw α x ξ ζ μ q P)
    {n : ℕ} {v : Ulam} (hv : v.length = n + 1) {F : Ω → ℝ≥0∞}
    (hF : Measurable[genFiltration α x ξ ζ n] F) :
    (∫⁻ p in univ ×ˢ leafCylinder v, F p.1 ∂P) =
      ENNReal.ofReal (x ^ (-q)) * ∫⁻ w, F w * birthWeight q (initialSize α x (ξ w) (ζ w) v) ∂μ := by
  rw [lintegral_tagCylinder hP (genFiltration_le h α x n) hv
    ((measurable_birthWeight q).comp (measurable_cell_eval h α x v 0)) hF]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_birthWeight_cell_zero h α x q v] with w hw
  exact congrArg (F w * ·) hw

end GrowthFragmentationMartingales.N20
