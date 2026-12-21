/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.DriverLaw
public import PlanarMapsGrowthFragmentations.Limit.TailAtomlessRestart

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations.TailAtomless (futurePath)

namespace GrowthFragmentationMartingales.N6

open N4

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

/-- On survival up to a deterministic cut, the residual lifetime has the original
lifetime law, with total mass equal to the survival probability. -/
theorem map_residualLifetime (hξ : IsDriver c ξ ζ μ) (a : ℝ≥0) :
    (μ.restrict {w | (a : ℝ≥0∞) < ζ w}).map (fun w => ζ w - (a : ℝ≥0∞)) =
      μ {w | (a : ℝ≥0∞) < ζ w} • μ.map ζ := by
  let := hξ.isProbabilityMeasure
  have hm : Measurable (fun w => ζ w - (a : ℝ≥0∞)) :=
    hξ.measurable_lifetime.sub measurable_const
  have ha : MeasurableSet {w | (a : ℝ≥0∞) < ζ w} :=
    measurableSet_lt measurable_const hξ.measurable_lifetime
  refine ext_of_generate_finite (range Ioi)
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioi (α := ℝ≥0∞)))
    isPiSystem_Ioi ?_ ?_
  · rintro _ ⟨b, rfl⟩
    rw [Measure.map_apply hm measurableSet_Ioi,
      Measure.restrict_apply (hm measurableSet_Ioi), Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hξ.measurable_lifetime measurableSet_Ioi]
    by_cases hb : b = ⊤
    · simp [hb]
    have he : (fun w => ζ w - (a : ℝ≥0∞)) ⁻¹' Ioi b ∩ {w | (a : ℝ≥0∞) < ζ w} =
        {w | ((a + b.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ w} := by
      ext w
      simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_ofPred_eq, ENNReal.coe_add,
        ENNReal.coe_toNNReal hb]
      constructor
      · rintro ⟨hw, hwa⟩
        rw [← ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top,
          add_comm (a : ℝ≥0∞) (ζ w - a), tsub_add_cancel_of_le hwa.le] at hw
        exact hw
      · intro hw
        have hwa : (a : ℝ≥0∞) < ζ w := le_self_add.trans_lt hw
        refine ⟨?_, hwa⟩
        rw [← ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top,
          add_comm (a : ℝ≥0∞) (ζ w - a), tsub_add_cancel_of_le hwa.le]
        exact hw
    rw [he, hξ.lifetime_gt, hξ.lifetime_gt, ← ENNReal.coe_toNNReal hb]
    change ENNReal.ofReal (Real.exp (-(c.killing * ((a + b.toNNReal : ℝ≥0) : ℝ)))) =
      ENNReal.ofReal (Real.exp (-(c.killing * (a : ℝ)))) *
        μ {w | (b.toNNReal : ℝ≥0∞) < ζ w}
    rw [hξ.lifetime_gt, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    push_cast
    ring
  · rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hξ.measurable_lifetime MeasurableSet.univ, preimage_univ,
      measure_univ, mul_one]

/-- At a deterministic cut, past observations and survival factor from the restarted driver. -/
theorem map_driverRestart_restrict (hξ : IsDriver c ξ ζ μ) (a : ℝ≥0)
    {B : Set (Iic a → ℝ)} (hB : MeasurableSet B) :
    let A := (fun w (s : Iic a) => ξ w s) ⁻¹' B ∩ {w | (a : ℝ≥0∞) < ζ w}
    (μ.restrict A).map (fun w => (futurePath (ξ w) a, ζ w - (a : ℝ≥0∞))) =
      μ A • μ.map (fun w => (ξ w, ζ w)) := by
  let := hξ.isProbabilityMeasure
  let P (w : Ω) (s : Iic a) := ξ w s
  let S (w : Ω) := futurePath (ξ w) a
  let D (w : Ω) := ζ w - (a : ℝ≥0∞)
  let L : Set Ω := {w | (a : ℝ≥0∞) < ζ w}
  let A := P ⁻¹' B ∩ L
  change (μ.restrict A).map (fun w => (S w, D w)) = μ A • μ.map (fun w => (ξ w, ζ w))
  have hξm : Measurable ξ := measurable_pi_iff.mpr hξ.measurable
  have hSm : Measurable S := measurable_pi_iff.mpr fun s =>
    (hξ.measurable (a + s)).sub (hξ.measurable a)
  have hLm := hξ.measurable_lifetime
  have hDm : Measurable D := hLm.sub measurable_const
  have hPS : IndepFun P S μ := indepFun_process_shift hξ a
  have hLPS : IndepFun (fun w => (P w, S w)) ζ μ := by
    have hm : Measurable (fun (f : Path) => ((fun s : Iic a => f s), futurePath f a)) :=
      (measurable_pi_iff.mpr fun s : Iic a =>
        (measurable_pi_apply (s : ℝ≥0) : Measurable (fun f : Path => f s))).prodMk
        (measurable_pi_iff.mpr fun s =>
          (measurable_pi_apply (a + s)).sub (measurable_pi_apply a))
    exact hξ.indepFun_lifetime.symm.comp hm measurable_id
  have hS : μ.map S = μ.map ξ := driverPathLaw_eq (isDriver_shift hξ a) hξ
  have hD : (μ.restrict L).map D = μ L • μ.map ζ := map_residualLifetime hξ a
  have hA : μ A = μ (P ⁻¹' B) * μ L :=
    (hLPS.comp measurable_fst measurable_id).measure_inter_preimage_eq_mul B _ hB measurableSet_Ioi
  apply Measure.ext_prod
  intro U V hU hV
  rw [Measure.map_apply (hSm.prodMk hDm) (hU.prod hV),
    Measure.restrict_apply ((hSm.prodMk hDm) (hU.prod hV)),
    Measure.smul_apply, smul_eq_mul,
    hξ.indepFun_lifetime.symm.map_prod_eq_prod_map_map hξm.aemeasurable hLm.aemeasurable,
    Measure.prod_prod, ← hS, Measure.map_apply hSm hU, hA]
  have hset : (fun w => (S w, D w)) ⁻¹' (U ×ˢ V) ∩ A =
      (fun w => (P w, S w)) ⁻¹' (B ×ˢ U) ∩ ζ ⁻¹' (Ioi (a : ℝ≥0∞) ∩
        (fun l : ℝ≥0∞ => l - (a : ℝ≥0∞)) ⁻¹' V) := by
    ext w
    simp only [mem_preimage, mem_inter_iff, mem_prod, A, L, D, mem_Ioi, mem_ofPred_eq]
    tauto
  have he : μ (ζ ⁻¹' (Ioi (a : ℝ≥0∞) ∩ (fun l : ℝ≥0∞ => l - (a : ℝ≥0∞)) ⁻¹' V)) =
      μ L * μ.map ζ V := by
    have hh := congrArg (fun m : Measure ℝ≥0∞ => m V) hD
    rw [Measure.map_apply hDm hV, Measure.restrict_apply (hDm hV),
      Measure.smul_apply, smul_eq_mul] at hh
    rw [preimage_inter, inter_comm]
    exact hh
  have hVm : MeasurableSet (Ioi (a : ℝ≥0∞) ∩ (fun l : ℝ≥0∞ => l - (a : ℝ≥0∞)) ⁻¹' V) :=
    measurableSet_Ioi.inter ((measurable_id.sub measurable_const) hV)
  rw [hset, hLPS.measure_inter_preimage_eq_mul _ _ (hB.prod hU) hVm, he]
  change μ (P ⁻¹' B ∩ S ⁻¹' U) * _ = _
  rw [hPS.measure_inter_preimage_eq_mul B U hB hU]
  ac_rfl

end GrowthFragmentationMartingales.N6
