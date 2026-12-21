/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.DriverArrays
public import GrowthFragmentationMartingales.Proofs.L32.FirstGeneration

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod

namespace GrowthFragmentationMartingales.N13

open N6

private noncomputable def generationTest (n : ℕ) (f : ℝ → ℝ≥0∞) (p : ℝ × ℕ) : ℝ≥0∞ :=
  if p.2 = n then f p.1 else 0

private theorem measurable_generationTest (n : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (generationTest n f) := (hf.comp measurable_fst).ite
  (measurableSet_eq_fun measurable_snd measurable_const) measurable_const

/-- The contribution of a single generation to a test of the population at a specified age. -/
noncomputable def generationIntegral (α x : ℝ) (t : ℝ≥0) (n : ℕ)
    (f : ℝ → ℝ≥0∞) (D : DrivingArray) : ℝ≥0∞ :=
  ∫⁻ p, generationTest n f p ∂enrichedPop α x (fun u => (D u).1.1) (fun u => (D u).2) t

theorem generationIntegral_eq_tsum (α x : ℝ) (t : ℝ≥0) (n : ℕ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (D : DrivingArray) :
    generationIntegral α x t n f D =
      ∑' u : Ulam, let z := cellAt α x (fun u' => (D u').1.1) (fun u' => (D u').2) u t
        if 0 < z ∧ u.length = n then f z else 0 := by
  rw [generationIntegral, enrichedPop, lintegral_sum_measure]
  apply tsum_congr
  intro u
  let z := cellAt α x (fun u' => (D u').1.1) (fun u' => (D u').2) u t
  change (∫⁻ p, generationTest n f p ∂(if 0 < z then Measure.dirac (z, u.length) else 0)) =
    if 0 < z ∧ u.length = n then f z else 0
  by_cases hz : 0 < z
  · rw [ite_eq_left hz, lintegral_dirac' _ (measurable_generationTest n hf)]
    simp [generationTest, hz]
  · simp [hz]

theorem measurable_generationIntegral {A : Type*} [MeasurableSpace A] {x : A → ℝ}
    {t : A → ℝ≥0} {D : A → DrivingArray} (hx : Measurable x) (ht : Measurable t)
    (hD : Measurable D) (α : ℝ) (n : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun a => generationIntegral α (x a) (t a) n f (D a)) :=
  (Measure.measurable_lintegral (measurable_generationTest n hf)).comp
    (measurable_enrichedPop_eval_param (x := x) (y := fun a u => (D a u).1)
      (l := fun a u => (D a u).2) hx
      (fun u => ((measurable_pi_apply u).comp hD).fst)
      (fun u => ((measurable_pi_apply u).comp hD).snd) α ht)

private noncomputable def daughterIntegralAt (α x : ℝ) (t : ℝ≥0) (n : ℕ)
    (f : ℝ → ℝ≥0∞) (j : ℕ) (d : KilledDriver) (D : DrivingArray) : ℝ≥0∞ :=
  let b := negJumpTime (cellProcess α x d.1.1 d.2) j
  if b ≤ (t : ℝ≥0∞) then
    generationIntegral α (negJumpSize (cellProcess α x d.1.1 d.2) j) (t - b.toNNReal) n f D
  else 0

private theorem measurable_daughterIntegralAt (α x : ℝ) (t : ℝ≥0) (n : ℕ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (j : ℕ) :
    Measurable (fun p : KilledDriver × DrivingArray => daughterIntegralAt α x t n f j p.1 p.2) := by
  obtain ⟨hb, hz⟩ := measurable_ranked_cellProcess (x := fun _ : KilledDriver => x)
    measurable_const measurable_fst measurable_snd α j
  exact (measurable_generationIntegral (hz.comp measurable_fst)
    (measurable_const.sub (hb.comp measurable_fst).ennreal_toNNReal) measurable_snd α n hf).ite
    (measurableSet_le (hb.comp measurable_fst) measurable_const) measurable_const

private theorem generationIntegral_succ_eq_tsum (α x : ℝ) (t : ℝ≥0) (n : ℕ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (D : DrivingArray) :
    generationIntegral α x t (n + 1) f D =
      ∑' j, daughterIntegralAt α x t n f j (D []) (fun u => D (u ++ [j])) := by
  unfold generationIntegral
  rw [enrichedPop_firstGeneration, lintegral_add_measure, lintegral_sum_measure]
  have hroot :
      (∫⁻ p, generationTest (n + 1) f p ∂(if 0 < cellProcess α x (D []).1.1 (D []).2 t then
        Measure.dirac (cellProcess α x (D []).1.1 (D []).2 t, 0) else 0)) = 0 := by
    split_ifs
    · simp [generationTest]
    · simp
  rw [hroot, zero_add]
  apply tsum_congr
  intro j
  simp only [birthTime, cell, initialSize, zero_add, daughterIntegralAt]
  split_ifs
  · rw [lintegral_map (measurable_generationTest _ hf) (measurable_shiftGen 1)]
    apply lintegral_congr
    intro p
    simp [generationTest, shiftGen]
  · simp

private theorem lintegral_daughterRows {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (L : ℕ → KilledDriver × DrivingArray → ℝ≥0∞)
    (hL : ∀ j, Measurable (L j)) :
    (∫⁻ v, ∑' j, L j (drivingArray hξ v [], fun u => drivingArray hξ v (u ++ [j])) ∂μ) =
      ∫⁻ v, ∑' j, ∫⁻ v', L j (drivingArray hξ v [], drivingArray hξ v') ∂μ ∂μ := by
  let := (hξ.isDriver []).isProbabilityMeasure
  let D := drivingArray hξ
  let Q := μ.map D
  let P := μ.map (fun v => D v [])
  let A (v : Ω) : KilledDriver × (ℕ → DrivingArray) := (D v [], fun j u => D v (u ++ [j]))
  have hD : Measurable D := measurable_drivingArray hξ
  have hroot : Measurable (fun v => D v []) := (measurable_pi_apply []).comp hD
  have hA : Measurable A := hroot.prodMk
    (Measurable.of_eval fun j => Measurable.of_eval fun u => (measurable_pi_apply (u ++ [j])).comp hD)
  have : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  let K (j : ℕ) (p : KilledDriver × (ℕ → DrivingArray)) :=
    L j (p.1, p.2 j)
  have hK (j : ℕ) : Measurable (K j) :=
    (hL j).comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have hslice (d : KilledDriver) (j : ℕ) :
      Measurable (fun D' => L j (d, D')) :=
    (hL j).comp (measurable_const.prodMk measurable_id)
  calc
    _ = ∫⁻ p, ∑' j, K j p ∂P.prod (Measure.infinitePi fun _ : ℕ => Q) := by
      rw [← map_root_daughterArrays hξ, lintegral_map (Measurable.tsum hK) hA]
    _ = ∫⁻ d, ∑' j, ∫⁻ D', L j (d, D') ∂Q ∂P := by
      rw [lintegral_prod _ (Measurable.tsum hK).aemeasurable]
      apply lintegral_congr
      intro d
      have hm (j : ℕ) : Measurable (fun p : ℕ → DrivingArray => K j (d, p)) :=
        (hK j).comp (measurable_const.prodMk measurable_id)
      rw [lintegral_tsum (fun j => (hm j).aemeasurable)]
      apply tsum_congr
      intro j
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ => Q) j).lintegral_comp (hslice d j)
    _ = _ := by
      have hm (j : ℕ) : Measurable (fun d => ∫⁻ D', L j (d, D') ∂Q) :=
        (hL j).lintegral_prod_right'
      rw [lintegral_map (Measurable.tsum hm) hroot]
      apply lintegral_congr
      intro v
      exact tsum_congr fun j => lintegral_map (hslice (D v []) j) hD

/-- The expected contribution of generation `n + 1` is the daughter-birth integral
of the generation-`n` law with the daughter size and elapsed time as parameters. -/
theorem lintegral_generationIntegral_succ {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (α x : ℝ) (t : ℝ≥0) (n : ℕ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ v, generationIntegral α x t (n + 1) f (drivingArray hξ v) ∂μ) =
      ∫⁻ v, ∑' j : ℕ,
        if negJumpTime (cellProcess α x (ξ v []) (ζ v [])) j ≤ (t : ℝ≥0∞) then
          (∫⁻ v', generationIntegral α (negJumpSize (cellProcess α x (ξ v []) (ζ v [])) j)
            (t - (negJumpTime (cellProcess α x (ξ v []) (ζ v [])) j).toNNReal)
            n f (drivingArray hξ v') ∂μ) else 0 ∂μ := by
  simp_rw [generationIntegral_succ_eq_tsum α x t n hf]
  rw [lintegral_daughterRows hξ
    (fun j p => daughterIntegralAt α x t n f j p.1 p.2)
    (fun j => measurable_daughterIntegralAt α x t n hf j)]
  apply lintegral_congr
  intro v
  apply tsum_congr
  intro j
  let X := cellProcess α x (ξ v []) (ζ v [])
  change (∫⁻ v', (if negJumpTime X j ≤ (t : ℝ≥0∞) then
    generationIntegral α (negJumpSize X j) (t - (negJumpTime X j).toNNReal)
      n f (drivingArray hξ v') else 0) ∂μ) = _
  by_cases hj : negJumpTime X j ≤ (t : ℝ≥0∞)
  · simp only [X, hj, ite_true]
  · simp only [X, hj, ite_false, lintegral_zero]

end GrowthFragmentationMartingales.N13
