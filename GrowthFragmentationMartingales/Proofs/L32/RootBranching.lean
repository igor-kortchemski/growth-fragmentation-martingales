/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.PastPopulation

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N6

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- Once the mother is no longer living, her continuation has value zero. -/
theorem cellProcess_eq_zero_of_not_pos {α x : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) {t s : ℝ≥0} (hts : t ≤ s)
    (ht : ¬ 0 < cellProcess α x y l t) : cellProcess α x y l s = 0 := by
  have hn := mt (N5.cellProcess_pos_iff hy hx t).mpr ht
  have hs : ¬ ((N5.clockScale α x * s : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y l := by
    intro hs'
    apply hn
    exact (ENNReal.coe_le_coe.mpr (by gcongr)).trans_lt hs'
  rw [N5.cellProcess_eq_inverse hy hx, ite_eq_right hs]

/-- At every deterministic cut, the root's future conditional on the entire
enriched past has the cell law started from its observed size. -/
theorem lintegral_rootFuture_cond_enrichedPast (hξ : IsCellDriving c ξ ζ μ) {α x q : ℝ}
    (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (t : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet[enrichedFiltration α x ξ ζ t] A)
    {G : Path → ℝ≥0∞} (hG : Measurable G) :
    let X (w : Ω) := cellProcess α x (ξ w []) (ζ w [])
    ∫⁻ w in A, G (fun s => X w (t + s)) ∂μ =
      ∫⁻ w in A, ∫⁻ w', G (cellProcess α (X w t) (ξ w' []) (ζ w' [])) ∂μ ∂μ := by
  classical
  let h := hξ.isDriver []
  let := h.isProbabilityMeasure
  let R (w : Ω) := drivingArray hξ w []
  let X (w : Ω) := cellProcess α x (ξ w []) (ζ w [])
  let Y (w : Ω) (s : Iic t) := X w s
  let E := {w | 0 < X w t}
  let H (d : KilledDriver) := G (fun s => motherPath α x d (t + s))
  let J (d : KilledDriver) := ∫⁻ w', G (cellProcess α (motherPath α x d t) (ξ w' []) (ζ w' [])) ∂μ
  have hH : Measurable H := hG.comp (Measurable.of_eval fun s =>
    measurable_cellProcess_eval measurable_const measurable_fst measurable_snd measurable_const α)
  have hJ : Measurable J := by
    let T (p : KilledDriver × Ω) := cellProcess α (motherPath α x p.1 t) (ξ p.2 []) (ζ p.2 [])
    have hz : Measurable (fun d => motherPath α x d t) :=
      measurable_cellProcess_eval measurable_const measurable_fst measurable_snd measurable_const α
    have hT : Measurable T := Measurable.of_eval fun s =>
      measurable_cellProcess_eval (hz.comp measurable_fst)
        ((N4.measurable_driverPath h).comp measurable_snd)
        (h.measurable_lifetime.comp measurable_snd) measurable_const α
    exact (hG.comp hT).lintegral_prod_right'
  rw [enrichedFiltration_eq_comap_past] at hA
  obtain ⟨B, hB, hBA⟩ := hA
  obtain ⟨K, hK, hweight⟩ := exists_enrichedPast_weight hξ hx hq hneg t hB
  have h₁ := hweight H hH
  have h₂ := hweight J hJ
  change (∫⁻ w in enrichedPast α x ξ ζ t ⁻¹' B ∩ E, H (R w) ∂μ) =
    ∫⁻ w in E, H (R w) * K (Y w) ∂μ at h₁
  change (∫⁻ w in enrichedPast α x ξ ζ t ⁻¹' B ∩ E, J (R w) ∂μ) =
    ∫⁻ w in E, J (R w) * K (Y w) ∂μ at h₂
  rw [hBA] at h₁ h₂
  have hliveW : (∫⁻ w in E, H (R w) * K (Y w) ∂μ) = ∫⁻ w in E, J (R w) * K (Y w) ∂μ := by
    let P (p : (Iic t → ℝ) × Path) := G p.2 * K p.1
    have hp : Measurable P := (hG.comp measurable_snd).mul (hK.comp measurable_fst)
    have he := lintegral_cellProcess_restart_with_past h (α := α) hx t MeasurableSet.univ hp
    dsimp only at he
    rw [preimage_univ, univ_inter] at he
    apply he.trans
    apply lintegral_congr
    intro w
    have hG' : Measurable (fun w' => G (cellProcess α (X w t) (ξ w' []) (ζ w' []))) :=
      hG.comp (Measurable.of_eval fun s => measurable_cellProcess_eval measurable_const
        (N4.measurable_driverPath h) h.measurable_lifetime measurable_const α)
    change (∫⁻ w', G (cellProcess α (X w t) (ξ w' []) (ζ w' [])) * K (Y w) ∂μ) =
      (∫⁻ w', G (cellProcess α (X w t) (ξ w' []) (ζ w' [])) ∂μ) * K (Y w)
    exact lintegral_mul_const _ hG'
  have hliveEq : (∫⁻ w in A ∩ E, H (R w) ∂μ) = ∫⁻ w in A ∩ E, J (R w) ∂μ :=
    h₁.trans (hliveW.trans h₂.symm)
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (measurable_cellProcess_eval measurable_const (N4.measurable_driverPath h)
      h.measurable_lifetime measurable_const α)
  have hdeadEq : (∫⁻ w in A ∩ Eᶜ, H (R w) ∂μ) = ∫⁻ w in A ∩ Eᶜ, J (R w) ∂μ := by
    apply lintegral_congr_ae
    have hAE : ∀ᵐ w ∂μ.restrict (A ∩ Eᶜ), w ∈ Eᶜ :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (ae_restrict_mem hE.compl)
    filter_upwards [hAE] with w hw
    have hz (s : ℝ≥0) : X w (t + s) = 0 :=
      cellProcess_eq_zero_of_not_pos (h.cadlag w) hx le_self_add hw
    have hz₀ : X w t = 0 := by simpa only [add_zero] using hz 0
    have hleft : H (R w) = G 0 := congrArg G (funext hz)
    have hright : J (R w) = G 0 := by
      change (∫⁻ w', G (cellProcess α (X w t) (ξ w' []) (ζ w' [])) ∂μ) = _
      have hz' (w' : Ω) : cellProcess α 0 (ξ w' []) (ζ w' []) = 0 := by
        funext s
        simp [cellProcess]
      simp only [hz₀, hz', lintegral_const, measure_univ, mul_one]
    rw [hleft, hright]
  have hsplit : μ.restrict (A ∩ E) + μ.restrict (A ∩ Eᶜ) = μ.restrict A := by
    have he := Measure.restrict_add_restrict_compl (μ := μ.restrict A) hE
    rwa [Measure.restrict_restrict hE, Measure.restrict_restrict hE.compl, inter_comm E, inter_comm Eᶜ] at he
  change (∫⁻ w in A, H (R w) ∂μ) = ∫⁻ w in A, J (R w) ∂μ
  rw [← hsplit, lintegral_add_measure, lintegral_add_measure, hliveEq, hdeadEq]

end GrowthFragmentationMartingales.N6
