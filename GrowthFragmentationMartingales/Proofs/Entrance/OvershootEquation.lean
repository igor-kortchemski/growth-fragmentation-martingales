/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.CycleLaw
public import GrowthFragmentationMartingales.Proofs.Entrance.OvershootKernel

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

/-- The probability of an excess above `z` at first passage of `r`, extended by
zero below level zero to write the height convolution on all of `ℝ`. -/
@[expose] noncomputable def driverOvershootTail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (y : Ω → Path) (z r : ℝ) : ℝ :=
  if 0 ≤ r then μ.real {w | z < y w (upperPassage r (y w)).toNNReal - r} else 0

/-- The overshoot tail satisfies the one-cycle renewal equation. The residual
term is present when the target level is at or above the terminal cycle height. -/
theorem driverOvershootTail_renewalEquation {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (hdrift : ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Tendsto (y w) atTop atTop)
    (z : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    driverOvershootTail μ y z r = overshootTailKernel μ y z r +
      ∫ h, driverOvershootTail μ y z (r - h) ∂renewalStepLaw μ y := by
  let _ := hy.isProbabilityMeasure
  let ν := expMeasure 1
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let ρ := μ.prod ν
  let T (p : Ω × ℝ) := (upperPassage p.2 (y p.1)).toNNReal
  let H (p : Ω × ℝ) := y p.1 (T p)
  let F (p : Ω × ℝ) := DLoc.shift (T p) (N4.driverPath hy p.1)
  let Y := N4.driverPath hy
  let M := renewalStepLaw μ y
  let D := μ.map Y
  let B : Set (Ω × ℝ) := {p | z < y p.1 (upperPassage r (y p.1)).toNNReal - r}
  let K : Set (Ω × ℝ) := (fun p => (p, r)) ⁻¹' overshootEvents y z
  let C : Set (ℝ × DLoc) := {p | p.1 ≤ r ∧
    z < p.2.1 (upperPassage (r - p.1) p.2.1).toNNReal - (r - p.1)}
  let E := (fun p => (H p, F p)) ⁻¹' C
  have hT : Measurable T := ENNReal.measurable_toNNReal.comp
    (measurable_upperPassage measurable_snd (fun t => (hy.measurable t).comp measurable_fst)
      fun p => hy.cadlag p.1)
  have hY := N4.measurable_driverPath hy
  have hH : Measurable H := DLoc.measurable_eval₂.comp ((hY.comp measurable_fst).prodMk hT)
  have hF : Measurable F := DLoc.measurable_shift.comp (hT.prodMk (hY.comp measurable_fst))
  have hC : MeasurableSet C := by
    have hq : Measurable (fun p : ℝ × DLoc => r - p.1) :=
      measurable_const.sub measurable_fst
    have ht := measurable_upperPassage hq (fun t => (DLoc.measurable_eval t).comp measurable_snd)
      (fun p => p.2.2)
    exact (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const
        ((DLoc.measurable_eval₂.comp (measurable_snd.prodMk
          (ENNReal.measurable_toNNReal.comp ht))).sub hq))
  have hE := (hH.prodMk hF) hC
  have hdrift' := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hdrift
  have hsplit : B =ᵐ[ρ] K ∪ E := by
    filter_upwards [hdrift'] with p hp
    apply propext
    have hfin := upperPassage_lt_top (a := p.2) hp.2
    have hrfin := upperPassage_lt_top (a := r) hp.2
    by_cases h : r < H p
    · have hnot : p ∉ E := fun he => h.not_ge he.1
      change p ∈ B ↔ (0 ≤ r ∧ r < H p ∧ p ∈ B) ∨ p ∈ E
      simp [hr, h, hnot]
    · have he := overshoot_eq_future (hy.cadlag p.1) hfin hrfin (le_of_not_gt h)
      have hh : p ∈ B ↔ p ∈ E := by
        change (z < y p.1 (upperPassage r (y p.1)).toNNReal - r) ↔
          H p ≤ r ∧ z < (F p).1 (upperPassage (r - H p) (F p).1).toNNReal - (r - H p)
        rw [he]
        exact (and_iff_right (le_of_not_gt h)).symm
      change p ∈ B ↔ (0 ≤ r ∧ r < H p ∧ p ∈ B) ∨ p ∈ E
      simpa only [h, false_and, and_false, false_or] using hh
  have hdis : Disjoint K E :=
    Set.disjoint_left.mpr fun _ hk he => hk.2.1.not_ge he.1
  have hB : ρ.real B = driverOvershootTail μ y z r := by
    unfold driverOvershootTail
    rw [ite_eq_left hr]
    change ρ.real (Prod.fst ⁻¹' {w : Ω | z < y w (upperPassage r (y w)).toNNReal - r}) = _
    rw [measureReal_def, measureReal_def, ← Measure.map_apply measurable_fst
      (measurableSet_lt measurable_const (measurable_upperOvershoot hy measurable_const)),
      Measure.map_fst_prod, measure_univ, one_smul]
  have hres : ρ.real E = ∫ h, driverOvershootTail μ y z (r - h) ∂M := by
    rw [measureReal_def, ← Measure.map_apply (hH.prodMk hF) hC,
      map_cycleHeight_future hy hdrift ν]
    change (M.prod D C).toReal = _
    let _ : IsProbabilityMeasure M :=
      (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).2 inferInstance
    let _ : IsProbabilityMeasure D :=
      (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
    rw [Measure.prod_apply hC, ← integral_toReal (measurable_measure_prodMk_left hC).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
    apply integral_congr_ae
    apply ae_of_all
    intro h
    change (D (Prod.mk h ⁻¹' C)).toReal = driverOvershootTail μ y z (r - h)
    by_cases hh : h ≤ r
    · rw [driverOvershootTail, ite_eq_left (sub_nonneg.mpr hh), measureReal_def]
      have hset : Prod.mk h ⁻¹' C =
          {f : DLoc | z < f.1 (upperPassage (r - h) f.1).toNNReal - (r - h)} := by
        ext f
        exact and_iff_right hh
      have hSm : MeasurableSet (Prod.mk h ⁻¹' C) := measurable_prodMk_left hC
      rw [hset] at hSm
      rw [hset, Measure.map_apply hY hSm]
      rfl
    · have hset : Prod.mk h ⁻¹' C = ∅ := by ext f; simp [C, hh]
      simp [driverOvershootTail, hset, not_le_of_gt (sub_neg.mpr (lt_of_not_ge hh))]
  rw [← hB, measureReal_def, measure_congr hsplit, ← measureReal_def,
    measureReal_union hdis hE, hres]
  rfl

end GrowthFragmentationMartingales.N17
