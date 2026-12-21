/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.LargestRows
public import GrowthFragmentationMartingales.Proofs.P66.AtomLimit
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

@[expose] public section

open Filter MeasureTheory Set SelfSimilarMarkovChains
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P66

/-- Arrival half-perimeter sampled on the multiplicative grid. -/
noncomputable def ratioGrid (m : ℕ) (x : ℝ) : ℕ := ⌊(m : ℝ) * x⌋₊

/-- Arrival ratio used by the positive-state chain obtained by translation. -/
noncomputable def arrivalRatio (m k : ℕ) : ℝ := ((k : ℝ) + 1) / ((m : ℝ) + 1)

theorem measurable_ratioGrid (m : ℕ) : Measurable (ratioGrid m) :=
  (show Monotone (ratioGrid m) from fun _ _ h =>
    Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))).measurable

theorem tendsto_ratioGrid_div {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun m : ℕ => (ratioGrid m x : ℝ) / m) atTop (𝓝 x) := by
  apply ((tendsto_nat_floor_mul_div_atTop hx).comp tendsto_natCast_atTop_atTop).congr
  intro m
  rw [Function.comp_apply, ratioGrid, mul_comm x]

theorem tendsto_arrivalRatio_grid {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun m : ℕ => arrivalRatio m (ratioGrid m x)) atTop (𝓝 x) := by
  have hi : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht := ((tendsto_ratioGrid_div hx).add hi).div (hi.const_add 1)
    (by norm_num : (1 : ℝ) + 0 ≠ 0)
  rw [add_zero, add_zero, div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  change ((ratioGrid m x : ℝ) / m + (m : ℝ)⁻¹) / (1 + (m : ℝ)⁻¹) = _
  unfold arrivalRatio
  field_simp

private theorem gridMap (s : ℝ) (hs : 0 < s) :
    (volume.restrict (Ici (0 : ℝ))).map (fun x : ℝ => ⌊s * x⌋₊) =
      ENNReal.ofReal s⁻¹ • (Measure.count : Measure ℕ) := by
  have hm : Measurable (fun x : ℝ => ⌊s * x⌋₊) :=
    (show Monotone (fun x : ℝ => ⌊s * x⌋₊) from
      fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left h hs.le)).measurable
  apply Measure.ext_of_singleton
  intro k
  rw [Measure.map_apply hm (measurableSet_singleton k), Measure.restrict_apply
    (hm (measurableSet_singleton k)), Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
  have hset : (fun x : ℝ => ⌊s * x⌋₊) ⁻¹' {k} ∩ Ici 0 =
      Ico ((k : ℝ) / s) (((k : ℝ) + 1) / s) := by
    ext x
    constructor
    · rintro ⟨hx, hx₀⟩
      have hh := (Nat.floor_eq_iff (mul_nonneg hs.le hx₀)).mp hx
      exact ⟨(div_le_iff₀ hs).mpr (by simpa [mul_comm] using hh.1),
        (lt_div_iff₀ hs).mpr (by simpa [mul_comm] using hh.2)⟩
    · intro hx
      have hx₀ := (div_nonneg (Nat.cast_nonneg k) hs.le).trans hx.1
      refine ⟨(Nat.floor_eq_iff (mul_nonneg hs.le hx₀)).mpr ⟨?_, ?_⟩, hx₀⟩
      · simpa [mul_comm] using (div_le_iff₀ hs).mp hx.1
      · simpa [mul_comm] using (lt_div_iff₀ hs).mp hx.2
  rw [hset, Real.volume_Ico]
  congr 1
  field_simp
  ring

theorem integral_grid_Ioi {s : ℝ} (hs : 0 < s) (g : ℕ → ℝ)
    (hg : IntegrableOn (fun x : ℝ => g ⌊s * x⌋₊) (Ioi 0)) :
    (∫ x in Ioi (0 : ℝ), g ⌊s * x⌋₊) = s⁻¹ * ∑' k : ℕ, g k := by
  have heq : volume.restrict (Ioi (0 : ℝ)) = volume.restrict (Ici 0) :=
    Measure.restrict_congr_set Ioi_ae_eq_Ici
  have hm : Measurable (fun x : ℝ => ⌊s * x⌋₊) :=
    (show Monotone (fun x : ℝ => ⌊s * x⌋₊) from
      fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left h hs.le)).measurable
  change Integrable _ (volume.restrict (Ioi (0 : ℝ))) at hg
  rw [heq] at hg ⊢
  have hgi := (integrable_map_measure (measurable_of_countable g).aestronglyMeasurable
    hm.aemeasurable).mpr hg
  rw [← integral_map hm.aemeasurable (measurable_of_countable g).aestronglyMeasurable,
    integral_countable hgi, gridMap s hs]
  simp only [Measure.real, Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le)]
  rw [tsum_mul_left]

/-- Scaled atom sampled on the ratio grid, before multiplying by a test. -/
noncomputable def scaledGridAtom (rule : PerimeterRule) (q : ℕ → ℝ≥0) (γ θ : ℝ)
    (m : ℕ) (x : ℝ) : ℝ :=
  (m : ℝ) ^ (θ + 1) * (perimeterAtom rule q γ m (ratioGrid m x)).toReal

/-- Density of the limiting measure in the arrival-ratio coordinate. -/
noncomputable def ratioJumpDensity (rule : PerimeterRule) (c θ x : ℝ) : ℝ :=
  if 1 < x then c * (x - 1) ^ (-θ - 1) * x ^ perimeterWeightExponent θ rule
  else limitSplitFactor rule x *
    (c / Real.cos ((1 + θ) * Real.pi) * (1 - x) ^ (-θ - 1) *
      x ^ perimeterWeightExponent θ rule)

theorem tendsto_scaledGridAtom {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) {x : ℝ}
    (hx : 0 < x) (h1 : x ≠ 1) (hh : x ≠ 1 / 2) :
    Tendsto (fun m => scaledGridAtom rule q γ θ m x) atTop (𝓝 (ratioJumpDensity rule c θ x)) := by
  rcases lt_or_gt_of_ne h1 with h | h
  · simpa only [scaledGridAtom, ratioJumpDensity, ite_eq_right h.asymm] using
      tendsto_perimeterAtom_down hq rule hx h hh (tendsto_ratioGrid_div hx.le)
  · simpa only [scaledGridAtom, ratioJumpDensity, ite_eq_left h] using
      tendsto_perimeterAtom_up hq rule h (tendsto_ratioGrid_div hx.le)

/-- The translated jump law integrates bounded tests by summing the original
perimeter atoms against the translated arrival ratios. -/
theorem integral_jumpLaw_eq_tsum {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule)
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (m : ℕ) :
    (∫ x, f x ∂jumpLaw (perimeterKernel hq rule) (Nat.succPNat m)) =
      ∑' k : ℕ, (perimeterAtom rule q γ m k).toReal * f (Real.log (arrivalRatio m k)) := by
  let n := Nat.succPNat m
  let p := perimeterKernel hq rule n
  let g (k : ℕ+) := Real.log (k : ℝ) - Real.log (n : ℝ)
  have hg : Measurable g := measurable_of_countable _
  have hi : Integrable (f ∘ g) p.toMeasure :=
    (integrable_const B).mono' ((hf.comp hg).aestronglyMeasurable)
      (Eventually.of_forall fun k => hB (g k))
  change (∫ x, f x ∂p.toMeasure.map g) = _
  rw [integral_map hg.aemeasurable hf.aestronglyMeasurable]
  change (∫ x, (f ∘ g) x ∂p.toMeasure) = _
  rw [PMF.integral_eq_tsum _ _ hi,
    ← Equiv.pnatEquivNat.symm.tsum_eq]
  apply tsum_congr
  intro k
  have hpos : (0 : ℝ) < (↑k : ℝ) + 1 := by positivity
  have hm : (0 : ℝ) < (↑m : ℝ) + 1 := by positivity
  simp [p, n, g, perimeterKernel_apply, shiftedPerimeterAtom, arrivalRatio,
    Real.log_div hpos.ne' hm.ne']

end GrowthFragmentationMartingales.P66
