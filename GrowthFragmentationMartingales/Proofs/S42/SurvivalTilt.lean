/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Proposition4_1
public import GrowthFragmentationMartingales.Proofs.ExistsCellDriving
public import GrowthFragmentationMartingales.Proofs.T42.LawTransfer
public import GrowthFragmentationMartingales.Proofs.Area.PopulationBound
public import GrowthFragmentationMartingales.Proofs.Entrance.LampertiTail
public import GrowthFragmentationMartingales.Proofs.Entrance.Shift
public import GrowthFragmentationMartingales.Proofs.T33.SwitchLaw
public import GrowthFragmentationMartingales.Proofs.C35.Survival

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open N5 N6 N13 N17 N22 N26

theorem lintegral_upperRootPop_eq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ω α x : ℝ} (hc : c.IsAdmissible ω) (hx : 0 < x) (hα : α ≤ 0)
    (hξ : IsCellDriving c ξ ζ μ) (t : ℝ≥0) :
    (∫⁻ w, popSum α x (ξ w) (ζ w) ω t ∂μ) = ENNReal.ofReal (x ^ ω) := by
  obtain ⟨c', _, _, _, hs, _⟩ := lemma2_1_analytic c ω hc
  obtain ⟨A, mA, ν, y, l, hy⟩ := exists_driver c'
  let _ := mA
  let _ := hy.isProbabilityMeasure
  obtain ⟨r, hr, hstrip⟩ := exists_esscher_strip hc
  rw [lintegral_popSum_eq_survival hc.2.1 hc.2.2.2.1 hc.1 hr hstrip hs hx hξ hy t]
  have hfull : {v | (clockScale α x * t : ℝ≥0) < lampertiTotal α (y v) (l v)} =ᵐ[ν] univ := by
    filter_upwards [shifted_driver_tendsto_atTop hc hs hy] with v hv
    have hl : lampertiTotal α (y v) ⊤ = ⊤ := by
      simpa only [neg_neg] using lampertiTotal_eq_top_of_tendsto (neg_nonneg.mpr hα) hv.2
    simpa [hv.1, hl] using ENNReal.coe_lt_top (r := clockScale α x * t)
  rw [measure_congr hfull, measure_univ, mul_one]

/-- At nonpositive index the mass of a population event under the spinal
tilt is the integral of the upper-root population power over that event,
divided by the initial power. -/
theorem tilted_measure_popEvent {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ω α x : ℝ} (hc : c.IsAdmissible ω) (hx : 0 < x) (hα : α ≤ 0)
    (hξ : IsCellDriving c ξ ζ μ) {P : Measure (Ω × (ℕ → ℕ))}
    (hP : IsTiltedLaw α x ξ ζ μ ω P) (t : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet[enrichedFiltration α x ξ ζ t] A) :
    ENNReal.ofReal (x ^ ω) * P (Prod.fst ⁻¹' A) =
      ∫⁻ w in A, popSum α x (ξ w) (ζ w) ω t ∂μ := by
  classical
  let L : Set (Ω × (ℕ → ℕ)) := {p | 0 < (taggedPath α x (ξ p.1) (ζ p.1) p.2 t).1}
  have hL : MeasurableSet L := measurableSet_lt measurable_const
    ((N21.measurable_taggedPath hξ).eval (a := t)).fst
  have hAlive : ∀ᵐ p ∂P, p ∈ L := by
    have he := proposition4_1_proof c ω α x hc hx Ω μ ξ ζ hξ P hP t
      (fun _ => 1) measurable_const (fun _ => 1) measurable_const
    have hi : (∫⁻ p, (if p ∈ L then (1 : ℝ≥0∞) else 0) ∂P) = P L := by
      change (∫⁻ p, L.indicator (1 : (Ω × (ℕ → ℕ)) → ℝ≥0∞) p ∂P) = _
      exact lintegral_indicator_one hL
    have he' : ENNReal.ofReal (x ^ ω) * P L = ENNReal.ofReal (x ^ ω) := by
      simp only [mul_one] at he
      change ENNReal.ofReal (x ^ ω) * (∫⁻ p, if p ∈ L then (1 : ℝ≥0∞) else 0 ∂P) =
        ∫⁻ w, popSum α x (ξ w) (ζ w) ω t ∂μ at he
      rwa [hi, lintegral_upperRootPop_eq hc hx hα hξ t] at he
    have hm : ENNReal.ofReal (x ^ ω) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx _)).ne'
    have hmass : P L = 1 := (ENNReal.mul_right_inj hm ENNReal.ofReal_ne_top).mp
      (he'.trans (mul_one _).symm)
    let _ := N21.isProbabilityMeasure_of_isTiltedLaw hξ hx
      (show c.IsRoot ω from ⟨hc.2.1.le, hc.2.2.2.1⟩) hc.1 hP
    have hnull := (prob_compl_eq_zero_iff hL).mpr hmass
    exact ((measure_eq_zero_iff_ae_notMem (μ := P) (s := Lᶜ)).mp hnull).mono
      (fun _ hp => by simpa using hp)
  let B : Ω → ℝ≥0∞ := A.indicator 1
  have hmB : Measurable[enrichedFiltration α x ξ ζ t] B := measurable_const.indicator hA
  have hAm : MeasurableSet A := (enrichedFiltration_le hξ α x t) A hA
  have he := proposition4_1_proof c ω α x hc hx Ω μ ξ ζ hξ P hP t
    (fun _ => 1) measurable_const B hmB
  have hleft : (∫⁻ p, (if p ∈ L then (1 : ℝ≥0∞) else 0) * B p.1 ∂P) = P (Prod.fst ⁻¹' A) := by
    rw [lintegral_congr_ae (hAlive.mono fun p hp => by rw [ite_eq_left hp, one_mul])]
    exact lintegral_indicator_one (measurable_fst hAm)
  have hright : (∫⁻ w, popSum α x (ξ w) (ζ w) ω t * B w ∂μ) =
      ∫⁻ w in A, popSum α x (ξ w) (ζ w) ω t ∂μ := by
    rw [← lintegral_indicator hAm]
    apply lintegral_congr
    intro w
    by_cases hw : w ∈ A <;> simp [B, hw]
  simp only [mul_one] at he
  change ENNReal.ofReal (x ^ ω) * (∫⁻ p, (if p ∈ L then (1 : ℝ≥0∞) else 0) * B p.1 ∂P) =
    ∫⁻ w, popSum α x (ξ w) (ζ w) ω t * B w ∂μ at he
  rwa [hleft, hright] at he

/-- A bound on the upper-root population under the tilt gives a lower
bound on the original survival probability. -/
theorem tilted_small_pop_mul_le_survival {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ω α x : ℝ} (hc : c.IsAdmissible ω) (hx : 0 < x) (hα : α ≤ 0)
    (hξ : IsCellDriving c ξ ζ μ) {P : Measure (Ω × (ℕ → ℕ))}
    (hP : IsTiltedLaw α x ξ ζ μ ω P) (t : ℝ≥0) (K : ℝ≥0∞) :
    ENNReal.ofReal (x ^ ω) * P {p | popSum α x (ξ p.1) (ζ p.1) ω t ≤ K} ≤
      K * μ {w | ∃ u, 0 < cellAt α x (ξ w) (ζ w) u t} := by
  classical
  let M (w : Ω) := popSum α x (ξ w) (ζ w) ω t
  let A := {w | M w ≤ K}
  let S := {w | ∃ u, 0 < cellAt α x (ξ w) (ζ w) u t}
  have hA : MeasurableSet[enrichedFiltration α x ξ ζ t] A :=
    measurableSet_le ((measurable_popSum_popFiltration α x ω t).mono
      (popFiltration_le_enrichedAt le_rfl) le_rfl) measurable_const
  have hS : MeasurableSet S := by
    rw [show S = ⋃ u : Ulam, {w | 0 < cellAt α x (ξ w) (ζ w) u t} by ext w; simp [S]]
    exact MeasurableSet.iUnion fun u => measurableSet_lt measurable_const (measurable_cellAt hξ α x u t)
  change ENNReal.ofReal (x ^ ω) * P (Prod.fst ⁻¹' A) ≤ K * μ S
  rw [tilted_measure_popEvent hc hx hα hξ hP t hA, ← lintegral_indicator
    ((enrichedFiltration_le hξ α x t) A hA), ← lintegral_indicator_const hS]
  apply lintegral_mono
  intro w
  by_cases hw : w ∈ A
  · rw [indicator_of_mem hw]
    by_cases hs : w ∈ S
    · rw [indicator_of_mem hs]
      exact hw
    · rw [indicator_of_notMem hs]
      change popSum α x (ξ w) (ζ w) ω t ≤ 0
      unfold popSum
      have hzero (u : Ulam) : ¬ 0 < cellAt α x (ξ w) (ζ w) u t := fun h => hs ⟨u, h⟩
      simp only [hzero, ite_false, tsum_zero, le_rfl]
  · rw [indicator_of_notMem hw]
    exact zero_le

end GrowthFragmentationMartingales.N28
