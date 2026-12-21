/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Jumps.Predictable
public import GrowthFragmentationMartingales.Proofs.L32.PopulationMeasurable
public import Mathlib.MeasureTheory.Function.FactorsThrough

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Skorokhod
open PlanarMapsGrowthFragmentations (clock)
open PlanarMapsGrowthFragmentations.LampertiPath
open PlanarMapsGrowthFragmentations.CellMeasurable (measurable_clock)

namespace GrowthFragmentationMartingales.N13

open N4 (preJumpPath)
open N5

private theorem isCadlag_preJumpPath {f : Path} (hf : IsCadlag f) (s : ℝ≥0) :
    IsCadlag (preJumpPath f s) := by
  constructor
  · intro t
    by_cases ht : t < s
    · refine (hf.isRightContinuous t).congr_of_eventuallyEq ?_ (by simp [preJumpPath, ht])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with u hu
      simp [preJumpPath, mem_Iio.mp hu]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi t)] with u hu
      simp [preJumpPath, ht, not_lt_of_ge ((le_of_not_gt ht).trans (mem_Ioi.mp hu).le)]
  · intro t
    by_cases ht : t ≤ s
    · obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT t
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Iio t)] with u hu
      simp [preJumpPath, (mem_Iio.mp hu).trans_le ht]
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_not_ge ht))] with u hu
      simp [preJumpPath, not_lt_of_ge (mem_Ioi.mp hu).le]

/-- At the jump time, the Lamperti clock is determined by the strict history. -/
theorem eventTime_preJumpPath (α x : ℝ) (f : Path) (s : ℝ≥0) :
    eventTime α x (preJumpPath f s) s = eventTime α x f s := by
  have he : clock (-α) (preJumpPath f s) s = clock (-α) f s := by
    unfold clock
    simp_rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
    have hrs : r.toNNReal < s := by
      exact_mod_cast (show (r.toNNReal : ℝ) < (s : ℝ) by
        rw [Real.coe_toNNReal _ hr.1.le]; exact hr.2)
    simp [preJumpPath, hrs]
  simp only [eventTime, he]

private theorem exists_measurable_preJumpPath_test {E : Type*} [Nonempty E]
    [MeasurableSpace E] [StandardBorelSpace E] {G : ℝ≥0 × DLoc → E} (hG : Measurable G) :
    ∃ B : ℝ≥0 × Path → E, Measurable B ∧
      ∀ (f : DLoc) s, B (s, preJumpPath f.1 s) = G (s, ⟨preJumpPath f.1 s, isCadlag_preJumpPath f.2 s⟩) := by
  let J (p : ℝ≥0 × DLoc) := (p.1, preJumpPath p.2.1 p.1)
  let : MeasurableSpace (ℝ≥0 × DLoc) := MeasurableSpace.comap J inferInstance
  have hJ : Measurable J := Measurable.of_comap_le le_rfl
  let Z (p : ℝ≥0 × DLoc) : DLoc := ⟨(J p).2, isCadlag_preJumpPath p.2.2 p.1⟩
  have hZ : Measurable Z := by
    apply Measurable.of_comap_le
    change MeasurableSpace.comap Z
      (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup, iSup_le_iff]
    intro t
    rw [MeasurableSpace.comap_comp]
    exact ((measurable_pi_apply t).comp hJ.snd).comap_le
  have hF : Measurable (fun p : ℝ≥0 × DLoc => G (p.1, Z p)) := hG.comp (hJ.fst.prodMk hZ)
  obtain ⟨B, hB, he⟩ := hF.exists_eq_measurable_comp
  exact ⟨B, hB, fun f s => (congrFun he (s, f)).symm⟩

/-- A measurable representative of the physical birth time as a function of Lévy time and the
strict history. This permits testing the Lamperti birth time in the compensation formula. -/
theorem exists_measurable_eventTime_history (α x : ℝ) :
    ∃ B : ℝ≥0 × Path → ℝ≥0, Measurable B ∧
      ∀ (f : DLoc) s, B (s, preJumpPath f.1 s) = eventTime α x f.1 s := by
  let G (p : ℝ≥0 × DLoc) := eventTime α x p.2.1 p.1
  have hG : Measurable G :=
    ((measurable_clock (fun f : DLoc => f.2) DLoc.measurable_eval (-α)).comp
      measurable_swap).ennreal_toNNReal.div_const _
  obtain ⟨B, hB, he⟩ := exists_measurable_preJumpPath_test hG
  exact ⟨B, hB, fun f s => (he f s).trans (eventTime_preJumpPath α x f.1 s)⟩

private theorem cellProcess_eq_preJumpPath {α x : ℝ} (hx : 0 < x)
    {f : Path} (hf : IsCadlag f) {l : ℝ≥0∞} {s t : ℝ≥0}
    (hs : (s : ℝ≥0∞) < l) (ht : t < eventTime α x f s) :
    cellProcess α x f l t = cellProcess α x (preJumpPath f s) ⊤ t := by
  let g := preJumpPath f s
  have hg := isCadlag_preJumpPath hf s
  have hmul : ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < clock (-α) f s := by
    rw [← clockScale_eventTime hf hx]
    exact ENNReal.coe_lt_coe.mpr (mul_lt_mul_of_pos_left ht (clockScale_pos hx))
  have halive := hmul.trans ((clock_lt_lampertiTotal_iff hf s).mpr hs)
  have he (r : ℝ≥0) (hr : r ≤ s) : clock (-α) g r = clock (-α) f r := by
    unfold clock
    simp_rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
    have hu' : u.toNNReal < r := by
      exact_mod_cast (show (u.toNNReal : ℝ) < (r : ℝ) by
        rw [Real.coe_toNNReal _ hu.1.le]; exact hu.2)
    simp [g, preJumpPath, hu'.trans_le hr]
  have halive' : ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α g ⊤ := by
    rw [lampertiTotal_top]
    exact hmul.trans (he s le_rfl ▸ clock_lt_lifetime hg s)
  let r := inverseClock (-α) f (clockScale α x * t)
  have hc : clock (-α) f r = ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) :=
    clock_inverseClock hf (inverseClock_lt_lifetime hf halive)
  have hr : r < s := (strictMono_clock hf).lt_iff_lt.mp (hc.symm ▸ hmul)
  have hi : inverseClock (-α) g (clockScale α x * t) = r :=
    inverseClock_eq_of_clock_eq hg (inverseClock_lt_lifetime hg halive') ((he r hr.le).trans hc)
  change cellProcess α x f l t = cellProcess α x g ⊤ t
  rw [cellProcess_eq_inverse hf hx, ite_eq_left halive, cellProcess_eq_inverse hg hx,
    ite_eq_left halive', hi]
  change x * Real.exp (f r) = x * Real.exp (g r)
  simp [g, preJumpPath, hr]

/-- At every live future driver time, the observation at physical time `t` can be read
measurably from the strict driver history. -/
theorem exists_measurable_cellProcess_history {α x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    ∃ B : ℝ≥0 × Path → ℝ, Measurable B ∧
      ∀ (f : DLoc) (s : ℝ≥0) (l : ℝ≥0∞),
        (s : ℝ≥0∞) < l → t < eventTime α x f.1 s →
          B (s, preJumpPath f.1 s) = cellProcess α x f.1 l t := by
  let G (p : ℝ≥0 × DLoc) := cellProcess α x p.2.1 ⊤ t
  have hG : Measurable G :=
    N6.measurable_cellProcess_eval measurable_const measurable_snd measurable_const measurable_const α
  obtain ⟨B, hB, he⟩ := exists_measurable_preJumpPath_test hG
  exact ⟨B, hB, fun f s l hs ht => (he f s).trans (cellProcess_eq_preJumpPath hx f.2 hs ht).symm⟩


end GrowthFragmentationMartingales.N13
