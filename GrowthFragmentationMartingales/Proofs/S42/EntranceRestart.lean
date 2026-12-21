/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.EntranceReferencePassage

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)
open PlanarMapsGrowthFragmentations.Xi (signedJump)

namespace GrowthFragmentationMartingales.N28

open N17

/-- Deterministic scaling of path time and mass. -/
noncomputable def dilatePath (c : ℝ≥0) (m : ℝ) (Z : Path) : Path :=
  fun t => m * Z (c * t)

private theorem measurable_dilatePath (c : ℝ≥0) (m : ℝ) : Measurable (dilatePath c m) :=
  measurable_pi_iff.mpr fun _ => measurable_const.mul (measurable_pi_apply _)

/-- The entrance law is invariant under the self-similar rescaling. -/
theorem isEntranceLaw_dilatePath {A : Type} [MeasurableSpace A] {ρ : Measure A}
    {c' : Characteristics} {α m : ℝ} {Z : A → Path} (hZ : IsEntranceLaw c' α Z ρ) (hm : 0 < m) :
    IsEntranceLaw c' α (fun w => dilatePath (m ^ α).toNNReal m (Z w)) ρ := by
  refine ⟨hZ.1, fun t => measurable_const.mul (hZ.2.1 ((m ^ α).toNNReal * t)), ?_, ?_⟩
  · filter_upwards [hZ.2.2.1] with w hw
    exact IsCadlag.const.mul (PlanarMapsGrowthFragmentations.isCadlag_comp_monotone hw
      (continuous_const.mul continuous_id) (fun _ _ h => mul_le_mul_right h _))
  · intro Ω _ μ y ζ hy k s g hg hgB
    let d := (m ^ α).toNNReal
    let G (v : Fin k → ℝ) := g (fun i => m * v i)
    have hG : Continuous G := hg.comp (continuous_pi fun i => continuous_const.mul (continuous_apply i))
    have hGB : ∃ C, ∀ v, |G v| ≤ C := by
      obtain ⟨C, hC⟩ := hgB
      exact ⟨C, fun _ => hC _⟩
    have hl := hZ.2.2.2 Ω μ y ζ hy k (fun i => d * s i) G hG hGB
    have hscale : Tendsto (fun x : ℝ => x / m) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · simpa only [id_eq, zero_div] using ((continuous_id.div_const m).tendsto (0 : ℝ)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
        exact div_pos hx hm
    apply (hl.comp hscale).congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
    apply integral_congr_ae
    refine ae_of_all _ fun w => congrArg g (funext fun i => ?_)
    change m * cellProcess α (x / m) (y w) (ζ w) (d * s i) = cellProcess α x (y w) (ζ w) (s i)
    rw [← cellProcess_mul_initial (div_pos hx hm) hm, mul_div_cancel₀ _ hm.ne']

private theorem upperPassage_dilatePath {c : ℝ≥0} {m : ℝ} (hc : 0 < c) (hm : 0 < m)
    (Z : Path) (hfin : upperPassage 1 Z < ⊤) :
    upperPassage m (dilatePath c m Z) =
      (((upperPassage 1 Z).toNNReal / c : ℝ≥0) : ℝ≥0∞) := by
  let T := (upperPassage 1 Z).toNNReal
  let U := upperPassage m (dilatePath c m Z)
  have he (r : ℝ≥0) : U < (r : ℝ≥0∞) ↔ T / c < r := by
    rw [div_lt_iff₀ hc, ← ENNReal.coe_lt_coe, show (T : ℝ≥0∞) = _ from ENNReal.coe_toNNReal hfin.ne]
    change upperPassage m (dilatePath c m Z) < (r : ℝ≥0∞) ↔ upperPassage 1 Z < ((r * c : ℝ≥0) : ℝ≥0∞)
    rw [upperPassage_lt_iff, upperPassage_lt_iff]
    constructor
    · rintro ⟨s, hs, hval⟩
      refine ⟨c * s, by simpa [mul_comm] using mul_lt_mul_of_pos_left hs hc, ?_⟩
      change m < m * Z (c * s) at hval
      exact (mul_lt_mul_iff_right₀ hm).mp (by simpa only [mul_one] using hval)
    · rintro ⟨s, hs, hval⟩
      refine ⟨s / c, (div_lt_iff₀ hc).mpr hs, ?_⟩
      change m < m * Z (c * (s / c))
      rw [mul_div_cancel₀ _ hc.ne']
      simpa only [mul_one] using mul_lt_mul_of_pos_left hval hm
  have hUfin : U < ⊤ := ((he _).mpr (lt_add_of_pos_right (T / c) zero_lt_one)).trans
    ENNReal.coe_lt_top
  change U = ((T / c : ℝ≥0) : ℝ≥0∞)
  apply le_antisymm
  · refine le_of_not_gt fun h => ?_
    have ht := (he U.toNNReal).mpr
      (ENNReal.coe_lt_coe.mp (h.trans_eq (ENNReal.coe_toNNReal hUfin.ne).symm))
    exact (lt_irrefl U) (ht.trans_eq (ENNReal.coe_toNNReal hUfin.ne))
  · exact le_of_not_gt (fun h => (lt_irrefl _ ((he _).mp h)))

private noncomputable def restartAtPassage (x : ℝ) (Z : Path) : Path :=
  fun t => Z ((upperPassage x Z).toNNReal + t)

private theorem measurable_restartAtPassage (x : ℝ) :
    Measurable (fun f : DLoc => restartAtPassage x f.1) :=
  measurable_pi_iff.mpr fun _ => DLoc.measurable_eval₂.comp (measurable_id.prodMk
    ((ENNReal.measurable_toNNReal.comp (measurable_upperPassage measurable_const
      DLoc.measurable_eval fun f => f.2)).add_const _))

private theorem map_restartAtPassage_eq {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {ρ : Measure A} {ν : Measure B} {c : Characteristics} {α x : ℝ} {Z : A → Path}
    {Z' : B → Path} (hZ : IsEntranceLaw c α Z ρ) (hZ' : IsEntranceLaw c α Z' ν) :
    ρ.map (fun w => restartAtPassage x (Z w)) = ν.map (fun w => restartAtPassage x (Z' w)) := by
  let _ := hZ.1
  let _ := hZ'.1
  obtain ⟨F, hF, hFe⟩ := exists_dloc_version hZ.2.1 hZ.2.2.1
  obtain ⟨F', hF', hFe'⟩ := exists_dloc_version hZ'.2.1 hZ'.2.2.1
  have hlaw : ρ.map F = ν.map F' := by
    apply map_dloc_eq hF hF'
    change ρ.map (fun w => (F w).1) = ν.map (fun w => (F' w).1)
    rw [Measure.map_congr hFe, Measure.map_congr hFe']
    exact map_path_eq_of_fdd (measurable_pi_iff.mpr hZ.2.1) (measurable_pi_iff.mpr hZ'.2.1)
      (fdd_eq_of_isEntranceLaw hZ hZ')
  have he : (fun w => restartAtPassage x (F w).1) =ᵐ[ρ] fun w => restartAtPassage x (Z w) :=
    hFe.mono fun _ hw => congrArg (restartAtPassage x) hw
  have he' : (fun w => restartAtPassage x (F' w).1) =ᵐ[ν] fun w => restartAtPassage x (Z' w) :=
    hFe'.mono fun _ hw => congrArg (restartAtPassage x) hw
  rw [← Measure.map_congr he, ← Measure.map_congr he']
  change ρ.map ((fun z : DLoc => restartAtPassage x z.1) ∘ F) =
    ν.map ((fun z : DLoc => restartAtPassage x z.1) ∘ F')
  rw [← Measure.map_map (measurable_restartAtPassage x) hF, hlaw,
    Measure.map_map (measurable_restartAtPassage x) hF']

/-- The upper-spine entrance law restarted at passage of a positive mass
has the law of the cell started at that mass. -/
theorem map_entrance_restart {c c' : Characteristics} {ω α x : ℝ}
    (hc : c.IsAdmissible ω) (hs : c'.IsShiftOf c ω) (hα : α < 0) (hx : 0 < x)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hn : ¬ IsLatticeProcess y μ)
    (hJ : ∀ᵐ w ∂μ, ∀ s, 0 < s → signedJump (y w) s ≤ 0)
    {A : Type} [MeasurableSpace A] {ρ : Measure A} {Z : A → Path}
    (hZ : IsEntranceLaw c' α Z ρ) :
    ρ.map (fun w t => Z w ((upperPassage x (Z w)).toNNReal + t)) =
      μ.map (fun w => cellProcess α x (y w) ⊤) := by
  obtain ⟨B, mB, ν, F, hF, _, hFin, hLaw⟩ := exists_entrance_reference_restart hc hs hα hy hn hJ
  let _ := mB
  let d := (x ^ α).toNNReal
  have hd : 0 < d := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hx _)
  let G (w : B) := dilatePath d x (F w)
  have hG : IsEntranceLaw c' α G ν := isEntranceLaw_dilatePath hF hx
  change ρ.map (fun w => restartAtPassage x (Z w)) = _
  rw [map_restartAtPassage_eq hZ hG]
  have he : (fun w => restartAtPassage x (G w)) =ᵐ[ν]
      dilatePath d x ∘ (fun w => restartAtPassage 1 (F w)) := by
    filter_upwards [hFin] with w hw
    funext t
    change x * F w (d * ((upperPassage x (dilatePath d x (F w))).toNNReal + t)) =
      x * F w ((upperPassage 1 (F w)).toNNReal + d * t)
    rw [upperPassage_dilatePath hd hx (F w) hw, ENNReal.toNNReal_coe, mul_add, mul_div_cancel₀ _ hd.ne']
  have hm : AEMeasurable (fun w => restartAtPassage 1 (F w)) ν := by
    obtain ⟨F', hm, he⟩ := exists_dloc_version hF.2.1 hF.2.2.1
    exact ((measurable_restartAtPassage 1).comp hm).aemeasurable.congr
      (he.mono fun _ hw => congrArg (restartAtPassage 1) hw)
  rw [Measure.map_congr he, ← AEMeasurable.map_map_of_aemeasurable
    (measurable_dilatePath d x).aemeasurable hm]
  change ((ν.map (fun w t => F w ((upperPassage 1 (F w)).toNNReal + t))).map (dilatePath d x)) = _
  rw [hLaw, Measure.map_map (measurable_dilatePath d x)]
  · congr 1
    funext w t
    change x * cellProcess α 1 (y w) ⊤ (d * t) = cellProcess α x (y w) ⊤ t
    simpa only [mul_one] using
      (cellProcess_mul_initial (α := α) zero_lt_one hx (y w) ⊤ t).symm
  · exact measurable_pi_iff.mpr fun _ =>
      measurable_cellProcess_top (N4.measurable_driverPath hy) measurable_const (fun _ => zero_lt_one)
        measurable_const α

/-- The passage times of shrinking positive masses converge to zero for
every realization of the spectrally negative entrance law. -/
theorem ae_tendsto_entrance_upperPassage_zero {c c' : Characteristics} {ω α : ℝ}
    (hc : c.IsAdmissible ω) (hs : c'.IsShiftOf c ω) (hα : α < 0)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hn : ¬ IsLatticeProcess y μ)
    (hJ : ∀ᵐ w ∂μ, ∀ s, 0 < s → signedJump (y w) s ≤ 0)
    {A : Type} [MeasurableSpace A] {ρ : Measure A} {Z : A → Path}
    (hZ : IsEntranceLaw c' α Z ρ) :
    ∀ᵐ w ∂ρ, Tendsto (fun x => (upperPassage x (Z w)).toNNReal) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B, mB, ν, F, hF, hFpos, _, _⟩ := exists_entrance_reference_restart hc hs hα hy hn hJ
  let _ := mB
  let _ := hF.1
  let _ := hZ.1
  have he := map_path_eq_of_fdd (measurable_pi_iff.mpr hF.2.1)
    (measurable_pi_iff.mpr hZ.2.1) (fdd_eq_of_isEntranceLaw hF hZ)
  let t (n : ℕ) : ℝ≥0 := 1 / (n + 1)
  have htpos (n : ℕ) : 0 < t n := by positivity
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos (n : ℕ) : ∀ᵐ w ∂ρ, 0 < Z w (t n) := by
    let S := {f : Path | 0 < f (t n)}
    have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_pi_apply _)
    apply (ae_map_iff (measurable_pi_iff.mpr hZ.2.1).aemeasurable hS).mp
    rw [← he]
    exact (ae_map_iff (measurable_pi_iff.mpr hF.2.1).aemeasurable hS).mpr
      (hFpos.mono fun _ hw => hw _ (htpos n))
  have hAll : ∀ᵐ w ∂ρ, ∀ n : ℕ, 0 < Z w (t n) := ae_all_iff.mpr hpos
  filter_upwards [hAll] with w hw
  refine tendsto_order.mpr ⟨fun a ha => (not_lt_of_ge zero_le ha).elim, fun b hb => ?_⟩
  obtain ⟨n, hn⟩ := (ht.eventually (Iio_mem_nhds hb)).exists
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hw n))] with x hx
  have hT := upperPassage_le_of_lt (show x < Z w (t n) from hx)
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hT).trans_lt (by simpa using hn)

end GrowthFragmentationMartingales.N28
