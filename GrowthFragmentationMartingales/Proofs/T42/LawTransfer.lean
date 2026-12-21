/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.ObservationLaw
public import GrowthFragmentationMartingales.Proofs.P41.GenMarginal

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N6 (DrivingArray drivingArray)

private theorem measurable_arrayCells (α x : ℝ) :
    Measurable (fun d : DrivingArray => cell α x (fun u => (d u).1.1) (fun u => (d u).2)) := by
  let y (d : DrivingArray) (u : Ulam) := (d u).1.1
  let l (d : DrivingArray) (u : Ulam) := (d u).2
  have he (d : DrivingArray) (u : Ulam) : cell α x (y d) (l d) u =
      cellProcess α (N6.initialSize α x (y d) (l d) u) (y d u) (l d u) := by
    cases u <;> rfl
  have hz (u : Ulam) : Measurable (fun d : DrivingArray => N6.initialSize α x (y d) (l d) u) := by
    induction u with
    | nil => exact measurable_const
    | cons j u ih =>
      simp only [N6.initialSize, he _ u]
      exact (N6.measurable_ranked_cellProcess ih (measurable_pi_apply u).fst
        (measurable_pi_apply u).snd α j).2
  apply Measurable.of_eval
  intro u
  apply Measurable.of_eval
  intro t
  change Measurable (fun d => cell α x (y d) (l d) u t)
  simp only [he]
  exact N6.measurable_cellProcess_eval (hz u) (measurable_pi_apply u).fst
    (measurable_pi_apply u).snd measurable_const α

/-- All cell observations have a common law across realizations of the cell drivers. -/
theorem map_cellArray_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {c : Characteristics}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ξ' : Ω' → Ulam → Path} {ζ' : Ω' → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) (h' : IsCellDriving c ξ' ζ' μ') (α x : ℝ) :
    μ.map (fun v => cell α x (ξ v) (ζ v)) = μ'.map (fun v => cell α x (ξ' v) (ζ' v)) := by
  let F (d : DrivingArray) := cell α x (fun u => (d u).1.1) (fun u => (d u).2)
  change μ.map (F ∘ drivingArray h) = μ'.map (F ∘ drivingArray h')
  rw [← Measure.map_map (measurable_arrayCells α x) (N6.measurable_drivingArray h),
    ← Measure.map_map (measurable_arrayCells α x) (N6.measurable_drivingArray h')]
  congr 1
  rw [show μ.map (drivingArray h) = Measure.infinitePi
        (fun u => μ.map (fun v => drivingArray h v u)) from
    (N6.iIndepFun_drivingArray h).map_fun_eq_infinitePi_map
      (fun u => (measurable_pi_apply u).comp (N6.measurable_drivingArray h))]
  rw [show μ'.map (drivingArray h') = Measure.infinitePi
        (fun u => μ'.map (fun v => drivingArray h' v u)) from
    (N6.iIndepFun_drivingArray h').map_fun_eq_infinitePi_map
      (fun u => (measurable_pi_apply u).comp (N6.measurable_drivingArray h'))]
  congr 1
  funext u
  exact N6.killedDriverLaw_eq (h.isDriver u) (h'.isDriver u)

/-- The defining tilted rectangles already force total mass one. -/
theorem isProbabilityMeasure_of_isTiltedLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {α x q : ℝ} (h : IsCellDriving c ξ ζ μ) (hx : 0 < x)
    (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw α x ξ ζ μ q P) :
    IsProbabilityMeasure P := by
  constructor
  rw [← lintegral_one (μ := P), N20.lintegral_tagGen h hP (n := 0)
    (F := fun _ => 1) measurable_const]
  simp only [one_mul]
  have hgen : (∫⁻ v, genMartingale α x (ξ v) (ζ v) q 0 ∂μ) = ENNReal.ofReal (x ^ q) := by
    rw [← N20.lintegral_tsum_daughterBirthWeight (α := α) (h.isDriver []) hq hneg hx]
    apply lintegral_congr_ae
    have hweights := ae_all_iff.2 (fun u => N20.ae_birthWeight_cell_zero h α x q u)
    filter_upwards [hweights] with v hv
    let e : ℕ ≃ {u : Ulam // u.length = 1} :=
      Equiv.ofBijective (fun j => ⟨[j], rfl⟩) ⟨
        fun _ _ he => by simpa using congrArg Subtype.val he,
        fun u => by obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp u.2; exact ⟨j, Subtype.ext hj.symm⟩⟩
    change (∑' u : {u : Ulam // u.length = 1},
      N20.birthWeight q (cell α x (ξ v) (ζ v) u 0)) = _
    rw [← e.tsum_eq]
    exact tsum_congr fun j => hv [j]
  rw [hgen, Real.rpow_neg hx.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hx q)]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx q)).ne'
    ENNReal.ofReal_ne_top

/-- Transfer any tilted cell-and-leaf observation to another driving realization. -/
theorem map_taggedCells_eq_of_isCellDriving
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {c : Characteristics}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ξ' : Ω' → Ulam → Path} {ζ' : Ω' → Ulam → ℝ≥0∞}
    {P : Measure (Ω × (ℕ → ℕ))} {P' : Measure (Ω' × (ℕ → ℕ))}
    {α x q : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (h : IsCellDriving c ξ ζ μ) (h' : IsCellDriving c ξ' ζ' μ')
    (hP : IsTiltedLaw α x ξ ζ μ q P) (hP' : IsTiltedLaw α x ξ' ζ' μ' q P') :
    P.map (observe α x ξ ζ) = P'.map (observe α x ξ' ζ') := by
  let := isProbabilityMeasure_of_isTiltedLaw h hx hq hneg hP
  let := isProbabilityMeasure_of_isTiltedLaw h' hx hq hneg hP'
  exact map_taggedCells_eq h h' hP hP' (map_cellArray_eq h h' α x)

end GrowthFragmentationMartingales.N21
