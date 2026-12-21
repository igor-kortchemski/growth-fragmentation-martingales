/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.FirstPassage
public import GrowthFragmentationMartingales.Proofs.P22.CellAdapted
public import GrowthFragmentationMartingales.Proofs.P22.ClockApprox

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)
open PlanarMapsGrowthFragmentations (lifetime)
open PlanarMapsGrowthFragmentations.LampertiPath

namespace GrowthFragmentationMartingales.N17

/-- A positive-exponent Lamperti clock of a path tending to infinity is unbounded. -/
theorem lampertiTotal_eq_top_of_tendsto {β : ℝ} (hβ : 0 ≤ β) {y : Path}
    (hy : Tendsto y atTop atTop) : lampertiTotal (-β) y ⊤ = ⊤ := by
  obtain ⟨s, hs⟩ := eventually_atTop.mp (hy.eventually_ge_atTop (0 : ℝ))
  have hs₀ : 0 ≤ (s : ℝ) := s.2
  rw [lampertiTotal, neg_neg]
  have hsub : Ioi (s : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi hs₀
  have he : (∫⁻ t in Ioi (s : ℝ), (1 : ℝ≥0∞)) = ⊤ := by
    rw [setLIntegral_const, one_mul, Real.volume_Ioi]
  have hle : (∫⁻ t in Ioi (s : ℝ), (1 : ℝ≥0∞)) ≤
      ∫⁻ t in Ioi 0, {u : ℝ | (u.toNNReal : ℝ≥0∞) < ⊤}.indicator
        (fun u => ENNReal.ofReal (Real.exp (β * y u.toNNReal))) t := by
    refine le_trans (lintegral_mono_ae ?_) (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ := hs₀.trans ht.le
    have hst : s ≤ t.toNNReal := NNReal.coe_le_coe.mp
      (by simpa only [Real.coe_toNNReal _ ht₀] using ht.le)
    have hmem : t ∈ {u : ℝ | (u.toNNReal : ℝ≥0∞) < ⊤} := ENNReal.coe_lt_top
    rw [indicator_of_mem hmem, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hβ (hs _ hst)))
  exact top_le_iff.mp (he ▸ hle)

/-- A positive-mass Lamperti cell with infinite clock lifetime is càdlàg. -/
theorem isCadlag_cellProcess_of_infiniteClock {α x : ℝ} {y : Path} {ζ : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) (hinf : lampertiTotal α y ζ = ⊤) :
    IsCadlag (cellProcess α x y ζ) := by
  let F := cellProcess α x y ζ
  have hnear (t : ℝ≥0) : ∃ G : Path, IsCadlag G ∧ F t = G t ∧ F =ᶠ[𝓝 t] G := by
    let u := t + 1
    have htu : t < u := lt_add_one t
    have hu : 0 < F u := (N5.cellProcess_pos_iff hy hx u).mpr
      (by rw [hinf]; exact ENNReal.coe_lt_top)
    refine ⟨fun s => F (min s u), N5.isCadlag_cellProcess_stop hy hx hu,
      by change F t = F (min t u); rw [min_eq_left htu.le], ?_⟩
    have he : ∀ᶠ s in 𝓝 t, s ∈ Iio u := Iio_mem_nhds htu
    exact he.mono fun s hs => congrArg F (min_eq_left (show s ≤ u from hs.le)).symm
  refine ⟨?_, ?_⟩
  · intro t
    obtain ⟨G, hg, he, hf⟩ := hnear t
    change Tendsto F (𝓝[>] t) (𝓝 (F t))
    rw [he]
    exact (hg.isRightContinuous t).tendsto.congr' (hf.filter_mono nhdsWithin_le_nhds).symm
  · intro t
    obtain ⟨G, hg, _, hf⟩ := hnear t
    obtain ⟨l, hl⟩ := hg.tendsto_nhdsLT t
    exact ⟨l, hl.congr' (hf.filter_mono nhdsWithin_le_nhds).symm⟩

/-- Before the physical first-passage time a cell is bounded by the mass
level corresponding to the driver's log barrier. -/
theorem cellProcess_le_before_passage {α x a : ℝ} {y : Path} (hy : IsCadlag y)
    (hx : 0 < x) (hfin : upperPassage a y < ⊤) {t : ℝ≥0}
    (ht : t < N5.eventTime α x y (upperPassage a y).toNNReal) :
    cellProcess α x y ⊤ t ≤ x * Real.exp a := by
  let T := (upperPassage a y).toNNReal
  let u := inverseClock (-α) y (N5.clockScale α x * t)
  rw [N5.cellProcess_eq_inverse hy hx]
  split_ifs with h
  · have he : N5.eventTime α x y u = t := N5.eventTime_inverseClock hy hx h
    have hu : u < T := (N5.eventTime_strictMono hy hx).lt_iff_lt.mp (he ▸ ht)
    have hc : (u : ℝ≥0∞) < upperPassage a y := by
      rw [← ENNReal.coe_toNNReal hfin.ne]
      exact ENNReal.coe_lt_coe.mpr hu
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_level_before_upperPassage hc)) hx.le
  · exact mul_nonneg hx.le (Real.exp_nonneg _)

/-- The Lamperti cell with infinite driver lifetime is measurable jointly in a
random positive starting mass, its càdlàg driver, and the observation time. -/
theorem measurable_cellProcess_top {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → DLoc} {x : Ω → ℝ} {t : Ω → ℝ≥0} (hF : Measurable F)
    (hx : Measurable x) (hx₀ : ∀ w, 0 < x w) (ht : Measurable t) (α : ℝ) :
    Measurable (fun w => cellProcess α (x w) (F w).1 ⊤ (t w)) := by
  let u (w : Ω) := N5.clockScale α (x w) * t w
  have hpow : Measurable (fun w => (x w ^ α).toNNReal) :=
    measurable_real_toNNReal.comp (measurable_id.pow_const α |>.comp hx)
  have hu : Measurable u := hpow.mul ht
  have hI := (PlanarMapsGrowthFragmentations.CellMeasurable.measurable_inverseClock
    (fun f : DLoc => f.2) DLoc.measurable_eval (-α)).comp (hF.prodMk hu)
  have hl := (PlanarMapsGrowthFragmentations.CellMeasurable.measurable_lifetime
    (fun f : DLoc => f.2) DLoc.measurable_eval (-α)).comp hF
  have hS : MeasurableSet {w | (u w : ℝ≥0∞) < lifetime (-α) (F w).1} :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp hu) hl
  have he : (fun w => cellProcess α (x w) (F w).1 ⊤ (t w)) =
      fun w => if (u w : ℝ≥0∞) < lifetime (-α) (F w).1 then
        x w * Real.exp ((F w).1 (inverseClock (-α) (F w).1 (u w))) else 0 := by
    funext w
    rw [N5.cellProcess_eq_inverse (F w).2 (hx₀ w), N5.lampertiTotal_top]
  rw [he]
  exact (hx.mul (DLoc.measurable_eval₂.comp (hF.prodMk hI)).exp).ite hS measurable_const

end GrowthFragmentationMartingales.N17
