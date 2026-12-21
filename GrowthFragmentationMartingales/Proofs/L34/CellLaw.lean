/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.CellMarkov
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

public section

open Filter MeasureTheory Set Topology
open PlanarMapsGrowthFragmentations.LampertiPath
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N14

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
  {c : Characteristics}

/-- The law of the cell at a fixed time, restricted to live sizes. -/
@[expose] noncomputable def liveLaw (α : ℝ) (μ : Measure Ω) (ξ : Ω → Path) (ζ : Ω → ℝ≥0∞)
    (t : ℝ≥0) (x : ℝ) : Measure ℝ :=
  (μ.map fun w => cellProcess α x (ξ w) (ζ w) t).restrict (Ioi 0)

private theorem measurable_cell_joint (hξ : IsDriver c ξ ζ μ) (α : ℝ) :
    Measurable (fun p : (ℝ≥0 × ℝ) × Ω => cellProcess α p.1.2 (ξ p.2) (ζ p.2) p.1.1) := by
  exact N6.measurable_cellProcess_eval
    (measurable_snd.comp measurable_fst) ((N4.measurable_driverPath hξ).comp measurable_snd)
    (hξ.measurable_lifetime.comp measurable_snd) (measurable_fst.comp measurable_fst) α

private theorem lintegral_liveLaw (hξ : IsDriver c ξ ζ μ) {α : ℝ} (t : ℝ≥0) (x : ℝ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂liveLaw α μ ξ ζ t x) =
      ∫⁻ w, (Ioi (0 : ℝ)).indicator f (cellProcess α x (ξ w) (ζ w) t) ∂μ := by
  have hm : Measurable (fun w => cellProcess α x (ξ w) (ζ w) t) :=
    (measurable_cell_joint hξ α).comp (measurable_prodMk_left (x := (t, x)))
  rw [liveLaw, ← lintegral_indicator measurableSet_Ioi, lintegral_map (hf.indicator measurableSet_Ioi) hm]

/-- Joint measurability of the positive-size transition measure of the cell. -/
theorem measurable_liveLaw_joint (hξ : IsDriver c ξ ζ μ) (α : ℝ) :
    Measurable (fun p : ℝ≥0 × ℝ => liveLaw α μ ξ ζ p.1 p.2) := by
  classical
  let := hξ.isProbabilityMeasure
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hBf : Measurable (B.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hB
  have he (p : ℝ≥0 × ℝ) : liveLaw α μ ξ ζ p.1 p.2 B =
      ∫⁻ w, (Ioi (0 : ℝ)).indicator (B.indicator (1 : ℝ → ℝ≥0∞))
        (cellProcess α p.2 (ξ w) (ζ w) p.1) ∂μ := by
    rw [← lintegral_liveLaw hξ _ _ hBf, lintegral_indicator_one hB]
  simp_rw [he]
  exact ((hBf.indicator measurableSet_Ioi).comp (measurable_cell_joint hξ α)).lintegral_prod_right'

theorem liveLaw_nonpos (α : ℝ) (t : ℝ≥0) (x : ℝ) :
    liveLaw α μ ξ ζ t x (Iic 0) = 0 := by
  rw [liveLaw, Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Ioc_self, measure_empty]

theorem liveLaw_mass_le_one (hξ : IsDriver c ξ ζ μ) (α : ℝ) (t : ℝ≥0) (x : ℝ) :
    liveLaw α μ ξ ζ t x univ ≤ 1 := by
  let := hξ.isProbabilityMeasure
  have hm : Measurable (fun w => cellProcess α x (ξ w) (ζ w) t) :=
    (measurable_cell_joint hξ α).comp (measurable_prodMk_left (x := (t, x)))
  calc
    _ ≤ (μ.map fun w => cellProcess α x (ξ w) (ζ w) t) univ :=
      Measure.restrict_le_self univ
    _ = _ := by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]

theorem lintegral_liveLaw_rpow (hξ : IsDriver c ξ ζ μ) (α x q : ℝ) (t : ℝ≥0) :
    (∫⁻ z, ENNReal.ofReal (z ^ q) ∂liveLaw α μ ξ ζ t x) =
      ∫⁻ w, alivePow (cellProcess α x (ξ w) (ζ w)) q t ∂μ := by
  have hf : Measurable (fun z : ℝ => ENNReal.ofReal (z ^ q)) :=
    (measurable_id.pow_const q).ennreal_ofReal
  rw [lintegral_liveLaw hξ t x hf]
  apply lintegral_congr
  intro w
  rw [alivePow, indicator_apply]
  rfl

/-- Chapman–Kolmogorov for the live law, obtained from the driver restart. -/
theorem liveLaw_add (hξ : IsDriver c ξ ζ μ) {α x : ℝ} (hx : 0 < x)
    (s t : ℝ≥0) {B : Set ℝ} (hB : MeasurableSet B) :
    liveLaw α μ ξ ζ (s + t) x B = ∫⁻ z, liveLaw α μ ξ ζ t z B ∂liveLaw α μ ξ ζ s x := by
  classical
  let X (w : Ω) := cellProcess α x (ξ w) (ζ w)
  let A := {w : Ω | 0 < X w s}
  let f : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator (B.indicator 1)
  have hf : Measurable f := (measurable_const.indicator hB).indicator measurableSet_Ioi
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    ((measurable_cell_joint hξ α).comp (measurable_prodMk_left (x := (s, x))))
  have he (r : ℝ≥0) (y : ℝ) : liveLaw α μ ξ ζ r y B =
      ∫⁻ w, f (cellProcess α y (ξ w) (ζ w) r) ∂μ := by
    calc
      _ = ∫⁻ z, B.indicator (1 : ℝ → ℝ≥0∞) z ∂liveLaw α μ ξ ζ r y :=
        (lintegral_indicator_one hB).symm
      _ = _ := lintegral_liveLaw hξ r y (measurable_const.indicator hB)
  have htest : Measurable (fun y => liveLaw α μ ξ ζ t y B) :=
    (Measure.measurable_coe hB).comp
      ((measurable_liveLaw_joint hξ α).comp (measurable_prodMk_left (x := t)))
  rw [he (s + t) x, lintegral_liveLaw hξ s x htest]
  have hrows : (fun w => (Ioi (0 : ℝ)).indicator (fun y => liveLaw α μ ξ ζ t y B) (X w s)) =
      A.indicator (fun w => ∫⁻ w', f (cellProcess α (X w s) (ξ w') (ζ w') t) ∂μ) := by
    funext w
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw, indicator_of_mem (show X w s ∈ Ioi 0 from hw), he]
    · rw [indicator_of_notMem hw, indicator_of_notMem (show X w s ∉ Ioi 0 from hw)]
  change (∫⁻ w, f (X w (s + t)) ∂μ) =
    ∫⁻ w, (Ioi (0 : ℝ)).indicator (fun y => liveLaw α μ ξ ζ t y B) (X w s) ∂μ
  rw [hrows, lintegral_indicator hA]
  have hrestart := N6.lintegral_cellProcess_restart hξ (α := α) hx s
    (B := univ) MeasurableSet.univ (G := fun g => f (g t)) (hf.comp (measurable_pi_apply t))
  have hres : (∫⁻ w in A, f (X w (s + t)) ∂μ) =
      ∫⁻ w in A, (∫⁻ w', f (cellProcess α (X w s) (ξ w') (ζ w') t) ∂μ) ∂μ := by
    simpa only [preimage_univ, univ_inter] using hrestart
  rw [← hres, ← lintegral_indicator hA]
  apply lintegral_congr
  intro w
  by_cases hw : w ∈ A
  · rw [indicator_of_mem hw]
  · have hn := mt (N5.cellProcess_pos_iff (hξ.cadlag w) hx s).mpr (show ¬ 0 < X w s from hw)
    have hdead : ¬ ((N5.clockScale α x * (s + t) : ℝ≥0) : ℝ≥0∞) < lampertiTotal α (ξ w) (ζ w) := by
      intro ht
      apply hn
      exact (ENNReal.coe_le_coe.mpr (by gcongr; exact le_self_add)).trans_lt ht
    have hz : X w (s + t) = 0 := by
      change cellProcess α x (ξ w) (ζ w) (s + t) = 0
      rw [N5.cellProcess_eq_inverse (hξ.cadlag w) hx, ite_eq_right hdead]
    rw [indicator_of_notMem hw, hz]
    exact indicator_of_notMem (by simp : (0 : ℝ) ∉ Ioi 0) _

private theorem cell_tendsto_zero {α x : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) (hy0 : y 0 = 0) (hx : 0 < x) (hl : 0 < l) :
    Tendsto (cellProcess α x y l) (𝓝 0) (𝓝 x) := by
  have ht : ((0 : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y l := by
    have hh := (N5.clock_lt_lampertiTotal_iff (α := α) hy 0).mpr
      (show ((0 : ℝ≥0) : ℝ≥0∞) < l from hl)
    simpa only [clock_zero, ENNReal.coe_zero] using hh
  have hi := N5.inverseClock_lt_lifetime hy ht
  have hτ0 : inverseClock (-α) y 0 = 0 := by
    have hh := inverseClock_clock (γ := -α) hy 0
    simpa [clock_zero] using hh
  have hτ : ContinuousAt (fun s : ℝ≥0 => inverseClock (-α) y (N5.clockScale α x * s)) 0 := by
    have hopen : IsOpen {v : ℝ≥0 | (v : ℝ≥0∞) < PlanarMapsGrowthFragmentations.lifetime (-α) y} :=
      isOpen_lt ENNReal.continuous_coe continuous_const
    have hc := (continuousOn_inverseClock hy).continuousAt (hopen.mem_nhds hi)
    have hm : ContinuousAt (fun s : ℝ≥0 => N5.clockScale α x * s) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    have hc' : ContinuousAt (inverseClock (-α) y) (N5.clockScale α x * (0 : ℝ≥0)) := by
      simpa only [mul_zero] using hc
    exact hc'.comp hm
  have hyc : ContinuousAt y 0 := by
    have he : insert (0 : ℝ≥0) (Ioi 0) = univ := by
      ext s
      simp only [mem_insert_iff, mem_Ioi, mem_univ, iff_true]
      exact (show (0 : ℝ≥0) ≤ s from zero_le).eq_or_lt.imp Eq.symm id
    have hcont := (hy.isRightContinuous 0).insert
    rwa [he, continuousWithinAt_univ] at hcont
  have ht' : Tendsto (fun s : ℝ≥0 => x * Real.exp (y (inverseClock (-α) y (N5.clockScale α x * s))))
      (𝓝 0) (𝓝 x) := by
    have hbase : N5.clockScale α x * (0 : ℝ≥0) = 0 := mul_zero _
    have hc := hτ.tendsto
    rw [hbase, hτ0] at hc
    simpa [hy0] using ((Real.continuous_exp.continuousAt.tendsto.comp
      (hyc.tendsto.comp hc)).const_mul x)
  apply ht'.congr'
  have hopen : IsOpen {v : ℝ≥0 | ((N5.clockScale α x * v : ℝ≥0) : ℝ≥0∞) <
      lampertiTotal α y l} :=
    isOpen_lt (ENNReal.continuous_coe.comp (continuous_const.mul continuous_id)) continuous_const
  have hmem : (0 : ℝ≥0) ∈ {v : ℝ≥0 | ((N5.clockScale α x * v : ℝ≥0) : ℝ≥0∞) <
      lampertiTotal α y l} := by simpa only [mem_ofPred_eq, mul_zero] using ht
  filter_upwards [hopen.mem_nhds hmem] with t hlive
  exact ((N5.cellProcess_eq_inverse hy hx t).trans (ite_eq_left hlive)).symm

/-- Bounded continuous tests of the live law converge to their initial value at time zero. -/
theorem tendsto_lintegral_liveLaw_zero (hξ : IsDriver c ξ ζ μ) {α x : ℝ} (hx : 0 < x)
    {f : ℝ → ℝ≥0∞} (hf : Continuous f) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : ∀ y, f y ≤ C) :
    Tendsto (fun t : ℝ => ∫⁻ y, f y ∂liveLaw α μ ξ ζ t.toNNReal x)
      (𝓝[Ici (0 : ℝ)] 0) (𝓝 (f x)) := by
  let := hξ.isProbabilityMeasure
  simp_rw [lintegral_liveLaw hξ _ _ hf.measurable]
  have hval : (∫⁻ _ : Ω, f x ∂μ) = f x := by simp
  rw [← hval]
  apply tendsto_lintegral_filter_of_dominated_convergence (fun _ => C)
  · exact Eventually.of_forall fun t =>
      (hf.measurable.indicator measurableSet_Ioi).comp
        ((measurable_cell_joint hξ α).comp (measurable_prodMk_left (x := (t.toNNReal, x))))
  · refine Eventually.of_forall fun _ => ae_of_all _ fun w => ?_
    exact (indicator_le_self' (fun _ _ => zero_le) _).trans (hbound _)
  · simpa using hC
  · have hl : ∀ᵐ w ∂μ, 0 < ζ w := by
      apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const hξ.measurable_lifetime)).mpr
      simpa using hξ.lifetime_gt 0
    filter_upwards [hl] with w hw
    have hn : Tendsto Real.toNNReal (𝓝[Ici (0 : ℝ)] 0) (𝓝 0) := by
      simpa only [Real.toNNReal_zero] using
        (continuous_real_toNNReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))
    have ht : Tendsto (fun t : ℝ => cellProcess α x (ξ w) (ζ w) t.toNNReal)
        (𝓝[Ici (0 : ℝ)] 0) (𝓝 x) :=
      (cell_tendsto_zero (hξ.cadlag w) (hξ.zero w) hx hw).comp hn
    apply (hf.continuousAt.tendsto.comp ht).congr'
    filter_upwards [ht (Ioi_mem_nhds hx)] with t ht
    have ht' : cellProcess α x (ξ w) (ζ w) t.toNNReal ∈ Ioi (0 : ℝ) := ht
    exact (indicator_of_mem ht' f).symm

end GrowthFragmentationMartingales.N14
