/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Reflection and reconstruction in the ratio coordinate for Theorem 5.1 (`thm:kappaphi`). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.T51

private noncomputable abbrev half : ℝ := 1 / 2
private abbrev upper : Set ℝ := Ioo half 1
private abbrev lower : Set ℝ := Ioo 0 half

/-- Reflection of a split ratio. -/
@[expose] def reflectRatio (x : ℝ) : ℝ := 1 - x

lemma measurable_reflectRatio : Measurable reflectRatio := by
  unfold reflectRatio
  fun_prop

private lemma reflect_upper : reflectRatio ⁻¹' upper = lower := by
  ext x
  change (half < 1 - x ∧ 1 - x < 1) ↔ (0 < x ∧ x < half)
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> (dsimp only [half] at *; linarith)

private lemma reflect_half : reflectRatio ⁻¹' {half} = {half} := by
  ext x
  change 1 - x = half ↔ x = half
  constructor <;> intro h <;> (dsimp only [half] at *; linarith)

lemma map_reflectRatio_involutive (μ : Measure ℝ) :
    (μ.map reflectRatio).map reflectRatio = μ := by
  rw [Measure.map_map measurable_reflectRatio measurable_reflectRatio,
    show reflectRatio ∘ reflectRatio = id by
      funext x
      simp [reflectRatio], Measure.map_id]

/-- Restrict to the larger ratios, assigning half of the equal-split atom. -/
@[expose] noncomputable def largestRatioMeasure (ν : Measure ℝ) : Measure ℝ :=
  ν.restrict (Ioo (1 / 2) 1) + (ν {1 / 2} / 2) • Measure.dirac (1 / 2)

lemma reflectRatio_add_invariant (μ : Measure ℝ) :
    μ + μ.map reflectRatio = (μ + μ.map reflectRatio).map reflectRatio := by
  rw [Measure.map_add _ _ measurable_reflectRatio, map_reflectRatio_involutive, add_comm]

lemma largestRatioMeasure_symmetrize {ν : Measure ℝ}
    (hs : ν.restrict (Ioo 0 1) = ν) (hν : ν = ν.map reflectRatio) :
    ν = largestRatioMeasure ν + (largestRatioMeasure ν).map reflectRatio := by
  have hpart : upper ∪ lower ∪ {half} = Ioo 0 1 := by
    ext x
    simp only [mem_union, mem_Ioo, mem_singleton_iff]
    constructor
    · rintro ((⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) | rfl) <;> constructor <;> (dsimp only [half] at *; linarith)
    · intro hx
      rcases lt_trichotomy x half with h | rfl | h
      · exact Or.inl (Or.inr ⟨hx.1, h⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inl ⟨h, hx.2⟩)
  have hdis : Disjoint upper lower := Set.disjoint_left.mpr fun _ hx hy =>
    (not_lt_of_ge hx.1.le) hy.2
  have hdis' : Disjoint (upper ∪ lower) {half} := by
    apply Set.disjoint_left.mpr
    rintro x (hx | hx) rfl
    · exact lt_irrefl _ hx.1
    · exact lt_irrefl _ hx.2
  have hlow : (ν.restrict upper).map reflectRatio = ν.restrict lower := by
    have h := congrArg (fun m : Measure ℝ => m.restrict upper) hν
    change ν.restrict upper = (ν.map reflectRatio).restrict upper at h
    rw [Measure.restrict_map measurable_reflectRatio measurableSet_Ioo, reflect_upper] at h
    rw [h, map_reflectRatio_involutive]
  have hfix : (Measure.dirac half).map reflectRatio = Measure.dirac half := by
    rw [Measure.map_dirac' measurable_reflectRatio]
    congr 1
    norm_num [reflectRatio, half]
  have hadd : (ν {half} / 2) + (ν {half} / 2) = ν {half} := by
    rw [← two_mul, mul_comm, ENNReal.div_mul_cancel] <;> norm_num
  calc
    ν = ν.restrict upper + ν.restrict lower + ν {half} • Measure.dirac half := by
      rw [← Measure.restrict_singleton, ← Measure.restrict_union hdis measurableSet_Ioo,
        ← Measure.restrict_union hdis' (measurableSet_singleton half), hpart, hs]
    _ = _ := by
      rw [largestRatioMeasure, Measure.map_add _ _ measurable_reflectRatio, hlow,
        Measure.map_smul _ measurable_reflectRatio.aemeasurable, hfix]
      have hatom := congrArg (fun t : ℝ≥0∞ => t • Measure.dirac half) hadd
      change ((ν {half} / 2) + (ν {half} / 2)) • Measure.dirac half =
        ν {half} • Measure.dirac half at hatom
      rw [add_smul] at hatom
      change ν.restrict upper + ν.restrict lower + ν {half} • Measure.dirac half =
        ν.restrict upper + (ν {half} / 2) • Measure.dirac half +
          (ν.restrict lower + (ν {half} / 2) • Measure.dirac half)
      rw [← hatom]
      abel

lemma largestRatioMeasure_data {ν : Measure ℝ} :
    (largestRatioMeasure ν).restrict (Ioo (1 / 2) 1) = ν.restrict (Ioo (1 / 2) 1) ∧
    largestRatioMeasure ν {1 / 2} = ν {1 / 2} / 2 := by
  classical
  have hm : half ∉ upper := fun h => lt_irrefl _ h.1
  constructor
  · rw [largestRatioMeasure, Measure.restrict_add, Measure.restrict_restrict measurableSet_Ioo,
      inter_self, Measure.restrict_smul, restrict_dirac, ite_eq_right hm, smul_zero, add_zero]
  · rw [largestRatioMeasure, Measure.add_apply, Measure.restrict_apply (measurableSet_singleton _),
      Set.singleton_inter_eq_empty.mpr hm, measure_empty, zero_add]
    simp

lemma symmetrizedRatio_data {μ : Measure ℝ} (hs : μ.restrict (Ico (1 / 2) 1) = μ) :
    (μ + μ.map reflectRatio).restrict (Ioo (1 / 2) 1) = μ.restrict (Ioo (1 / 2) 1) ∧
    (μ + μ.map reflectRatio) {1 / 2} / 2 = μ {1 / 2} := by
  have hzero : μ.restrict lower = 0 := by
    conv_lhs => rw [← hs]
    rw [Measure.restrict_restrict measurableSet_Ioo]
    have h : lower ∩ Ico half 1 = ∅ := by
      refine Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr ?_)
      exact fun _ hl hu => (not_lt_of_ge hu.1) hl.2
    rw [h, Measure.restrict_empty]
  constructor
  · rw [Measure.restrict_add, Measure.restrict_map measurable_reflectRatio measurableSet_Ioo,
      reflect_upper, hzero, Measure.map_zero, add_zero]
  · rw [Measure.add_apply, Measure.map_apply measurable_reflectRatio (measurableSet_singleton _),
      reflect_half, ← two_mul, mul_comm, ENNReal.mul_div_cancel_right] <;> norm_num

end GrowthFragmentationMartingales.T51
