/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.PopulationMeasurable

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N6

private theorem negJumpTime_pos (f : Path) (j : ℕ) : 0 < negJumpTime f j := by
  by_cases h : ∃ t, IsRankedNegJump f j t
  · obtain ⟨t, ht⟩ := h
    rw [negJumpTime_of_rank ht]
    have hp : 0 < t := by
      by_contra! hle
      have hh := ht.1
      rw [le_antisymm hle zero_le, negJump_zero] at hh
      exact (lt_irrefl _) hh
    exact ENNReal.coe_pos.mpr hp
  · have he : negJumpTime f j = ⊤ :=
      top_unique (le_iInf fun t => le_iInf fun ht => (h ⟨t, ht⟩).elim)
    simp [he]

private theorem cellAt_cons_zero (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (j : ℕ) (u : Ulam) : cellAt α x y l (j :: u) 0 = 0 := by
  have ht : 0 < birthTime α x y l (j :: u) := by
    rw [birthTime]
    exact (negJumpTime_pos _ j).trans_le le_add_self
  rw [cellAt, ite_eq_right]
  simpa only [ENNReal.coe_zero] using ht.not_ge

private theorem cellAt_nil_zero {α x : ℝ} {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    (hx : 0 < x) (hy : IsCadlag (y [])) (hy0 : y [] 0 = 0) (hl : 0 < l []) :
    cellAt α x y l [] 0 = x := by
  have he := N5.cellProcess_eventTime (α := α) hy hx (s := 0)
    (show (↑(0 : ℝ≥0) : ℝ≥0∞) < l [] by simpa only [ENNReal.coe_zero] using hl)
  simpa [cellAt, birthTime, cell, hy0] using he

theorem sum_only_root {E : Type*} [MeasurableSpace E] {M : Ulam → Measure E}
    (h : ∀ j u, M (j :: u) = 0) : Measure.sum M = M [] := by
  ext S hS
  rw [Measure.sum_apply _ hS, tsum_eq_single ([] : Ulam)]
  intro v hv
  cases v with
  | nil => exact (hv rfl).elim
  | cons j u => simp [h j u]

/-- The time-zero case of Lemma 3.2. The root is the only cell present at the cut. -/
theorem lemma3_2_time_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c : Characteristics} {ξ : Ω → Ulam → Path}
    {ζ : Ω → Ulam → ℝ≥0∞} (h : IsCellDriving c ξ ζ μ) {α x : ℝ} (hx : 0 < x)
    {G : (ℝ≥0 → Measure (ℝ × ℕ)) → ℝ≥0∞} (hG : Measurable G)
    {A : Set Ω} (hA : MeasurableSet[enrichedFiltration α x ξ ζ 0] A) :
    ∫⁻ ω in A, G (fun s => enrichedPop α x (ξ ω) (ζ ω) (0 + s)) ∂μ =
      ∫⁻ ω in A, ∫⁻ ω' : Ulam → Ω,
        G (fun s => Measure.sum fun v : Ulam =>
          open Classical in
          if 0 < cellAt α x (ξ ω) (ζ ω) v 0 then
            (enrichedPop α (cellAt α x (ξ ω) (ζ ω) v 0) (ξ (ω' v)) (ζ (ω' v)) s).map
              (shiftGen v.length)
          else 0) ∂(Measure.infinitePi fun _ => μ) ∂μ := by
  classical
  let M := Measure.dirac (x, (0 : ℕ))
  let P (w : Ω) := enrichedPop α x (ξ w) (ζ w) 0
  have hroot : ∀ᵐ w ∂μ, cellAt α x (ξ w) (ζ w) [] 0 = x := by
    have hh : ∀ᵐ w ∂μ, 0 < ζ w [] := by
      apply (ae_iff_measure_eq
        (measurableSet_lt measurable_const (h.isDriver []).measurable_lifetime).nullMeasurableSet).mpr
      simpa using (h.isDriver []).lifetime_gt 0
    filter_upwards [hh] with w hw
    exact cellAt_nil_zero hx ((h.isDriver []).cadlag w) ((h.isDriver []).zero w) hw
  have hP : ∀ᵐ w ∂μ, P w = M := by
    filter_upwards [hroot] with w hw
    change enrichedPop α x (ξ w) (ζ w) 0 = M
    rw [enrichedPop, sum_only_root (h := fun j u => by simp [cellAt_cons_zero])]
    simp [hw, hx, M]
  have hle : enrichedFiltration α x ξ ζ 0 ≤ MeasurableSpace.comap P inferInstance := by
    refine iSup₂_le fun s hs => ?_
    have he : s = 0 := le_antisymm hs bot_le
    subst s
    exact le_rfl
  obtain ⟨B, _, hB⟩ := hle A hA
  let F (w : Ω) := G (fun s => enrichedPop α x (ξ w) (ζ w) s)
  let R (w : Ω) (w' : Ulam → Ω) := G (fun s => Measure.sum fun v : Ulam =>
    if 0 < cellAt α x (ξ w) (ζ w) v 0 then
      (enrichedPop α (cellAt α x (ξ w) (ζ w) v 0) (ξ (w' v)) (ζ (w' v)) s).map
        (shiftGen v.length)
    else 0)
  change (∫⁻ w in A, G (fun s => enrichedPop α x (ξ w) (ζ w) (0 + s)) ∂μ) =
    ∫⁻ w in A, ∫⁻ w', R w w' ∂(Measure.infinitePi fun _ => μ) ∂μ
  simp only [zero_add]
  by_cases hM : M ∈ B
  · have hA' : μ.restrict A = μ := by
      apply Measure.restrict_eq_self_of_ae_mem
      filter_upwards [hP] with w hw
      rw [← hB]
      change P w ∈ B
      rwa [hw]
    rw [hA']
    have hR : ∀ᵐ w ∂μ, ∀ w', R w w' = F (w' []) := by
      filter_upwards [hroot] with w hw
      intro w'
      unfold R F
      congr 1
      funext s
      rw [sum_only_root (h := fun j u => by simp [cellAt_cons_zero])]
      have he : shiftGen 0 = id := by funext p; simp [shiftGen]
      simp only [List.length_nil, hw, ite_eq_left hx, he, Measure.map_id]
    have hF : Measurable F := hG.comp (measurable_enrichedPop h α x)
    have hprod :=
      (measurePreserving_eval_infinitePi (fun _ : Ulam => μ) []).lintegral_comp hF
    rw [lintegral_congr_ae (show (fun w => ∫⁻ w', R w w' ∂(Measure.infinitePi fun _ => μ)) =ᵐ[μ]
          (fun _ => ∫⁻ w', F (w' []) ∂(Measure.infinitePi fun _ => μ)) by
      filter_upwards [hR] with w hw
      exact lintegral_congr hw), lintegral_const, measure_univ, mul_one]
    exact hprod.symm
  · have hA' : μ.restrict A = 0 := by
      apply Measure.restrict_eq_zero.mpr
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hP] with w hw
      rw [← hB]
      change ¬ P w ∈ B
      rwa [hw]
    simp [hA']

end GrowthFragmentationMartingales.N6
