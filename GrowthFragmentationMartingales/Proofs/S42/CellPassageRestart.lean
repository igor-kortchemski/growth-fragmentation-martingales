/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.SpectralPassage
public import GrowthFragmentationMartingales.Proofs.Entrance.LayerMoment
public import GrowthFragmentationMartingales.Proofs.Entrance.LampertiTail
public import GrowthFragmentationMartingales.Proofs.L32.CellRestart

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)
open PlanarMapsGrowthFragmentations.LampertiPath
open PlanarMapsGrowthFragmentations.Xi (signedJump)

namespace GrowthFragmentationMartingales.N28

open N17 N5

/-- An upper passage in the cell clock corresponds to upper passage of the
logarithmic level in the driver clock. -/
theorem upperPassage_cellProcess {f : Path} {α a x : ℝ} (hf : IsCadlag f) (hx : 0 < x)
    (hα : α ≤ 0) (hDrift : Tendsto f atTop atTop) :
    upperPassage (x * Real.exp a) (cellProcess α x f ⊤) =
      (eventTime α x f (upperPassage a f).toNNReal : ℝ≥0∞) := by
  let e := eventTime α x f
  let T := (upperPassage a f).toNNReal
  let X := cellProcess α x f ⊤
  let U := upperPassage (x * Real.exp a) X
  have he := eventTime_strictMono (α := α) hf hx
  have hfin := upperPassage_lt_top (a := a) hDrift
  have hsurj : Function.Surjective e := by
    intro t
    refine ⟨inverseClock (-α) f (clockScale α x * t), eventTime_inverseClock (ζ := ⊤) hf hx ?_⟩
    have hc : lampertiTotal α f ⊤ = ⊤ := by
      simpa only [neg_neg] using lampertiTotal_eq_top_of_tendsto (neg_nonneg.mpr hα) hDrift
    rw [hc]
    exact ENNReal.coe_lt_top
  have hcompare (r : ℝ≥0) : U < (r : ℝ≥0∞) ↔ e T < r := by
    obtain ⟨s, rfl⟩ := hsurj r
    change upperPassage (x * Real.exp a) X < ((e s : ℝ≥0) : ℝ≥0∞) ↔ e T < e s
    rw [upperPassage_lt_iff, he.lt_iff_lt, ← ENNReal.coe_lt_coe,
      show (T : ℝ≥0∞) = upperPassage a f from ENNReal.coe_toNNReal hfin.ne,
      upperPassage_lt_iff]
    constructor
    · rintro ⟨v, hvs, hv⟩
      obtain ⟨u, rfl⟩ := hsurj v
      change x * Real.exp a < cellProcess α x f ⊤ (eventTime α x f u) at hv
      rw [cellProcess_eventTime hf hx ENNReal.coe_lt_top, mul_lt_mul_iff_right₀ hx, Real.exp_lt_exp] at hv
      exact ⟨u, he.lt_iff_lt.mp hvs, hv⟩
    · rintro ⟨u, hu, hv⟩
      refine ⟨e u, he hu, ?_⟩
      change x * Real.exp a < cellProcess α x f ⊤ (eventTime α x f u)
      rw [cellProcess_eventTime hf hx ENNReal.coe_lt_top, mul_lt_mul_iff_right₀ hx, Real.exp_lt_exp]
      exact hv
  have hUfin : U < ⊤ := ((hcompare _).mpr (lt_add_of_pos_right (e T) zero_lt_one)).trans
    ENNReal.coe_lt_top
  change U = (e T : ℝ≥0∞)
  apply le_antisymm
  · refine le_of_not_gt fun h => ?_
    have ht := (hcompare U.toNNReal).mpr
      (ENNReal.coe_lt_coe.mp (h.trans_eq (ENNReal.coe_toNNReal hUfin.ne).symm))
    exact (lt_irrefl U) (ht.trans_eq (ENNReal.coe_toNNReal hUfin.ne))
  · exact le_of_not_gt (fun h => (lt_irrefl _ ((hcompare _).mp h)))

/-- The restarted positive-start cell at an upper passage has the fresh law
with initial mass equal to the crossed level. -/
theorem map_cellProcess_upperPassage_restart {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {f : Ω → Path} {ζ : Ω → ℝ≥0∞}
    {α a x : ℝ} (hf : IsDriver c f ζ μ) (hx : 0 < x) (hα : α ≤ 0) (ha : 0 < a)
    (hDrift : ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Tendsto (f w) atTop atTop)
    (hJump : ∀ᵐ w ∂μ, ∀ s, 0 < s → signedJump (f w) s ≤ 0) :
    let X (w : Ω) := cellProcess α x (f w) ⊤
    let T (w : Ω) := (upperPassage (x * Real.exp a) (X w)).toNNReal
    μ.map (fun w s => X w (T w + s)) =
      μ.map (fun w => cellProcess α (x * Real.exp a) (f w) ⊤) := by
  let G (z : DLoc) := cellProcess α (x * Real.exp a) z.1 ⊤
  have hG : Measurable G := measurable_pi_iff.mpr fun _ =>
    measurable_cellProcess_top measurable_id measurable_const (fun _ => mul_pos hx (Real.exp_pos _))
      measurable_const α
  let R (w : Ω) := DLoc.shift (upperPassage a (f w)).toNNReal (N4.driverPath hf w)
  have hR : Measurable R := DLoc.measurable_shift.comp
    ((ENNReal.measurable_toNNReal.comp
      (measurable_upperPassage measurable_const hf.measurable hf.cadlag)).prodMk
        (N4.measurable_driverPath hf))
  have he : (fun w s => cellProcess α x (f w) ⊤
      ((upperPassage (x * Real.exp a) (cellProcess α x (f w) ⊤)).toNNReal + s)) =ᵐ[μ] G ∘ R := by
    filter_upwards [hDrift, hJump] with w hw hj
    have hhit := eq_at_upperPassage_of_noPosJump (hf.cadlag w) (hf.zero w) hj ha
      (upperPassage_lt_top hw.2)
    funext s
    rw [upperPassage_cellProcess (hf.cadlag w) hx hα hw.2, ENNReal.toNNReal_coe]
    have h := N6.cellProcess_restart_eventTime (α := α) (ζ := ⊤) (hf.cadlag w) hx
      (a := (upperPassage a (f w)).toNNReal) ENNReal.coe_lt_top s
    rw [ENNReal.top_sub_coe, hhit] at h
    exact h
  change μ.map _ = μ.map (G ∘ N4.driverPath hf)
  rw [Measure.map_congr he, ← Measure.map_map hG hR, map_fixedPassage_future hf hDrift a,
    Measure.map_map hG (N4.measurable_driverPath hf)]

end GrowthFragmentationMartingales.N28
