/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.BackwardClock
public import GrowthFragmentationMartingales.Proofs.Entrance.BackwardPath

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

/-- The mass at the beginning of a backward cycle when the center begins at
log height `-u`. -/
@[expose] noncomputable def backwardInitialMass {Ω : Type*} (y : Ω → Path)
    (w : ℕ → Ω × ℝ) (u : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-u - ∑ i ∈ Finset.range (n + 1), cycleHeight y (w i))

private theorem eventTime_neg_cast {β x : ℝ} {y : Path} (hy : IsCadlag y)
    (hx : 0 < x) (t : ℝ≥0) :
    (N5.eventTime (-β) x y t : ℝ≥0∞) =
      ENNReal.ofReal (x ^ β) * PlanarMapsGrowthFragmentations.clock β y t := by
  rw [N5.eventTime, ENNReal.coe_div (N5.clockScale_pos hx).ne', neg_neg,
    ENNReal.coe_toNNReal (PlanarMapsGrowthFragmentations.LampertiPath.clock_ne_top hy t),
    N5.clockScale, Real.rpow_neg hx.le, div_eq_mul_inv]
  change _ * (ENNReal.ofReal (x ^ β)⁻¹)⁻¹ = _
  rw [ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hx _), inv_inv, mul_comm]

/-- At each backward segment, its physical duration is exactly the product of
the earlier discounts and its clock relative to its right endpoint. -/
theorem physicalCycleDuration_backward_eq {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (β u : ℝ) (w : ℕ → Ω × ℝ) (n : ℕ) :
    (physicalCycleDuration (-β) (backwardInitialMass y w u)
      (fun i => N4.driverPath hy (w i).1) (fun i => (w i).2) n : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (-(β * u))) *
        ((∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-(β * cycleHeight y (w i))))) *
          backwardCycleClock β y (w n)) := by
  change (N5.eventTime (-β) (backwardInitialMass y w u n) (y (w n).1)
    (upperPassage (w n).2 (y (w n).1)).toNNReal : ℝ≥0∞) = _
  have hpos : 0 < backwardInitialMass y w u n := Real.exp_pos _
  rw [eventTime_neg_cast (hy.cadlag _) hpos]
  change ENNReal.ofReal ((backwardInitialMass y w u n) ^ β) * _ = _
  rw [backwardInitialMass, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    Finset.sum_range_succ]
  have he : (-u - ((∑ i ∈ Finset.range n, cycleHeight y (w i)) + cycleHeight y (w n))) * β =
      -(β * u) + (∑ i ∈ Finset.range n, -(β * cycleHeight y (w i))) +
        -(β * cycleHeight y (w n)) := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  rw [he, Real.exp_add, Real.exp_add, Real.exp_sum,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
  simp only [backwardCycleClock, mul_assoc]

/-- The height partial sums of ordinary independent cycles diverge, ensuring
that the initial sizes along the past tend to zero. -/
theorem ae_cycleHeight_sum_tendsto {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) :
    ∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ.prod (expMeasure 1)),
      Tendsto (fun n => ∑ i ∈ Finset.range n, cycleHeight y (w i)) atTop atTop := by
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let ρ := μ.prod (expMeasure 1)
  let P := Measure.infinitePi (fun _ : ℕ => ρ)
  let X (i : ℕ) (w : ℕ → Ω × ℝ) := cycleHeight y (w i)
  have hH := measurable_cycleHeight hy
  have hm (i : ℕ) : Measurable (X i) := hH.comp (measurable_pi_apply i)
  have hmap (i : ℕ) : P.map (X i) = renewalStepLaw μ y := by
    change P.map (cycleHeight y ∘ (fun w : ℕ → Ω × ℝ => w i)) = _
    rw [← Measure.map_map hH (measurable_pi_apply i), Measure.infinitePi_map_eval]
    rfl
  have hI : iIndepFun X P := iIndepFun_infinitePi (P := fun _ : ℕ => ρ) (fun _ => hH)
  have hint := integrable_renewalStepLaw hc hs hy
  have ht : Integrable (X 0) P := by
    have hh : Integrable id (P.map (X 0)) := hmap 0 ▸ hint
    exact (integrable_map_measure measurable_id.aestronglyMeasurable (hm 0).aemeasurable).mp hh
  have hd (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    ⟨(hm i).aemeasurable, (hm 0).aemeasurable, (hmap i).trans (hmap 0).symm⟩
  have hpos : ∀ᵐ w ∂P, 0 < X 0 w := by
    apply (ae_map_iff (hm 0).aemeasurable measurableSet_Ioi).mp
    rw [hmap]
    exact (renewalStepLaw_properties hc hs hy hlat).2.1
  have hmean : 0 < ∫ w, X 0 w ∂P := by
    refine (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ hw => hw.le) ht).mpr ?_
    have hmass : P (Function.support (X 0)) = 1 :=
      (prob_compl_eq_zero_iff (measurableSet_support (hm 0))).mp
        (measure_eq_zero_iff_ae_notMem.mpr (hpos.mono fun _ hw h => h hw.ne'))
    rw [hmass]
    exact zero_lt_one
  filter_upwards [strong_law_ae_real X ht (fun _ _ hij => hI.indepFun hij) hd] with w hw
  have he : ∀ᶠ n : ℕ in atTop, (∫ w, X 0 w ∂P) / 2 <
      (∑ i ∈ Finset.range n, X i w) / (n : ℝ) :=
    hw.eventually (Ioi_mem_nhds (half_lt_self hmean))
  apply tendsto_atTop.2
  intro b
  have hh : Tendsto (fun n : ℕ => ((∫ w, X 0 w ∂P) / 2) * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (half_pos hmean) tendsto_natCast_atTop_atTop
  filter_upwards [he, eventually_gt_atTop (0 : ℕ), hh.eventually_ge_atTop b] with n hn hn₀ hb
  exact hb.trans ((lt_div_iff₀ (Nat.cast_pos.mpr hn₀)).mp hn).le

end GrowthFragmentationMartingales.N17
