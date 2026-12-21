/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.ExistsTiltedLaw
public import GrowthFragmentationMartingales.Proofs.L23.Scaling
public import GrowthFragmentationMartingales.Proofs.T42.SwitchKernel

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N5 N6

/-- At fixed drivers, multiplication of the starting mass rescales the
cell path and its clock. This includes a cemetery starting mass. -/
theorem cellProcess_mul_mass {α x z : ℝ} (hx : 0 < x) (hz : 0 ≤ z)
    {y : Path} (hy : IsCadlag y) (l : ℝ≥0∞) (t : ℝ≥0) :
    cellProcess α (x * z) y l t = x * cellProcess α z y l (clockScale α x * t) := by
  rcases hz.eq_or_lt with hz | hz
  · subst z
    simp [cellProcess]
  · have hs : clockScale α (x * z) = clockScale α z * clockScale α x := by
      unfold clockScale
      rw [Real.mul_rpow hx.le hz.le, Real.toNNReal_mul (Real.rpow_nonneg hx.le _), mul_comm]
    rw [cellProcess_eq_inverse hy (mul_pos hx hz), cellProcess_eq_inverse hy hz, hs, mul_assoc]
    split_ifs with h
    · rw [mul_assoc]
    · rw [mul_zero]

/-- At fixed drivers, rescale all cell paths together. -/
theorem cell_eq_unit_rescale {α x : ℝ} (hx : 0 < x)
    {y : Ulam → Path} (hy : ∀ u, IsCadlag (y u)) (l : Ulam → ℝ≥0∞) (u : Ulam) (t : ℝ≥0) :
    cell α x y l u t = x * cell α 1 y l u (clockScale α x * t) := by
  have he (z : ℝ) : cell α z y l u = cellProcess α (initialSize α z y l u) (y u) (l u) := by
    cases u <;> rfl
  rw [he x, he 1, N19.initialSize_eq_unit_mul hx.le hy u]
  exact cellProcess_mul_mass hx (N19.initialSize_nonneg zero_le_one u) (hy u) (l u) t

/-- The measured generation history at a positive mass is an observation of
the unit-mass history on the same drivers. -/
theorem genFiltration_le_unit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) {α x : ℝ} (hx : 0 < x) (n : ℕ) :
    genFiltration α x ξ ζ n ≤ genFiltration α 1 ξ ζ n := by
  apply iSup₂_le
  intro u hu
  apply iSup_le
  intro t
  apply Measurable.comap_le
  have hh (w : Ω) : cell α x (ξ w) (ζ w) u t =
      x * cell α 1 (ξ w) (ζ w) u (clockScale α x * t) :=
    cell_eq_unit_rescale hx (fun v => (hξ.isDriver v).cadlag w) (ζ w) u t
  simp_rw [hh]
  exact (measurable_cell_eval_generation hu (clockScale α x * t)).const_mul x

theorem birthWeight_mul_mass {x z : ℝ} (hx : 0 < x) (q : ℝ) :
    N20.birthWeight q (x * z) = ENNReal.ofReal (x ^ q) * N20.birthWeight q z := by
  by_cases hz : 0 < z
  · rw [N20.birthWeight, N20.birthWeight, ite_eq_left (mul_pos hx hz), ite_eq_left hz,
      Real.mul_rpow hx.le hz.le, ENNReal.ofReal_mul (Real.rpow_nonneg hx.le q)]
  · have h : ¬ 0 < x * z := not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hx.le (le_of_not_gt hz))
    rw [N20.birthWeight, N20.birthWeight, ite_eq_right h, ite_eq_right hz, mul_zero]

/-- The positive-mass genealogical tilt on common driving data is the
unit-mass tilt. The birth weight and normalization scale inversely. -/
theorem isTiltedLaw_of_unit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) {α q x : ℝ} (hx : 0 < x)
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsTiltedLaw α 1 ξ ζ μ q P) :
    IsTiltedLaw α x ξ ζ μ q P := by
  classical
  intro n A hA u hu
  have hA' : MeasurableSet[genFiltration α 1 ξ ζ n] A := genFiltration_le_unit hξ hx n A hA
  rw [hP n A hA' u hu]
  change ENNReal.ofReal ((1 : ℝ) ^ (-q)) * (∫⁻ w in A,
    N20.birthWeight q (cell α 1 (ξ w) (ζ w) u 0) ∂μ) =
    ENNReal.ofReal (x ^ (-q)) * (∫⁻ w in A,
      N20.birthWeight q (cell α x (ξ w) (ζ w) u 0) ∂μ)
  have he (w : Ω) : cell α x (ξ w) (ζ w) u 0 = x * cell α 1 (ξ w) (ζ w) u 0 := by
    rw [cell_eq_unit_rescale hx (fun v => (hξ.isDriver v).cadlag w), mul_zero]
  let F (w : Ω) := N20.birthWeight q (cell α 1 (ξ w) (ζ w) u 0)
  have hf : Measurable F := (N20.measurable_birthWeight q).comp
    (N20.measurable_cell_eval hξ α 1 u 0)
  have hI : (∫⁻ w in A, ENNReal.ofReal (x ^ q) * F w ∂μ) =
      ENNReal.ofReal (x ^ q) * ∫⁻ w in A, F w ∂μ := lintegral_const_mul _ hf
  simp_rw [he, birthWeight_mul_mass hx q]
  change ENNReal.ofReal ((1 : ℝ) ^ (-q)) * (∫⁻ w in A, F w ∂μ) =
    ENNReal.ofReal (x ^ (-q)) * (∫⁻ w in A, ENNReal.ofReal (x ^ q) * F w ∂μ)
  rw [hI, ← mul_assoc, Real.rpow_neg hx.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hx q),
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx q)).ne' ENNReal.ofReal_ne_top]
  simp

/-- One measurable family of tilted laws at positive mass, using the
unit-mass tilted rows on the common driving data. -/
@[expose] noncomputable def tiltedRowsMassKernel {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (α : ℝ) {q : ℝ}
    (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) :
    Kernel PositiveMass ((ℕ → Ulam → Ω) × (ℕ → ℕ)) :=
  Kernel.const PositiveMass (N20.tiltedRows hξ α 1 hq hneg)

theorem isMarkovKernel_tiltedRowsMassKernel {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (α : ℝ) {q : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) :
    IsMarkovKernel (tiltedRowsMassKernel hξ α hq hneg) := by
  let := N20.isProbabilityMeasure_tiltedRows hξ α 1 hq hneg
  unfold tiltedRowsMassKernel
  infer_instance

theorem isTiltedLaw_tiltedRowsMassKernel {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (α : ℝ) (x : PositiveMass) {q : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Iio (0 : ℝ)) ≠ 0) :
    let _ := hξ.isProbabilityMeasure
    IsTiltedLaw α x.1 (fun (r : ℕ → Ulam → Ω) u => ξ (r u.length u))
      (fun r u => ζ (r u.length u)) (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : Ulam => μ)
      q (tiltedRowsMassKernel hξ α hq hneg x) :=
  isTiltedLaw_of_unit (N20.isCellDriving_ordinaryRows hξ) x.2
    (N20.isTiltedLaw_tiltedRows hξ α one_pos hq hneg)

end GrowthFragmentationMartingales.N21
