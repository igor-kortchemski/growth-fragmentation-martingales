/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.StableBias
public import GrowthFragmentationMartingales.Proofs.C67.TailOrder
public import GrowthFragmentationMartingales.Proofs.C67.DaughterMoments
public import GrowthFragmentationMartingales.Proofs.C67.Admissible
public import GrowthFragmentationMartingales.Proofs.L23.LimitMoments

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace GrowthFragmentationMartingales.C67

/-- The law of the sum of independent marks, conditional on their weights. -/
noncomputable def areaSmoothingLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → ℕ → ℝ≥0∞) (ν : Measure ℝ≥0∞) : Measure ℝ≥0∞ :=
  ((μ.prod (Measure.infinitePi fun _ : ℕ => ν)).map
    (fun z : Ω × (ℕ → ℝ≥0∞) => ∑' j, W z.1 j * z.2 j))

private theorem measurable_weightedAreaSum {Ω : Type*} [MeasurableSpace Ω]
    {W : Ω → ℕ → ℝ≥0∞} (hW : ∀ j, Measurable fun w => W w j) :
    Measurable (fun z : Ω × (ℕ → ℝ≥0∞) => ∑' j, W z.1 j * z.2 j) :=
  Measurable.tsum fun j => ((hW j).comp measurable_fst).mul
    ((measurable_pi_apply j).comp measurable_snd)

theorem lintegral_areaSmoothingLaw_id {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {W : Ω → ℕ → ℝ≥0∞} (hW : ∀ j, Measurable fun w => W w j)
    (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] :
    (∫⁻ v, v ∂areaSmoothingLaw μ W ν) =
      (∫⁻ w, ∑' j, W w j ∂μ) * (∫⁻ v, v ∂ν) := by
  let η := Measure.infinitePi (fun _ : ℕ => ν)
  rw [areaSmoothingLaw, lintegral_map (show Measurable (fun x : ℝ≥0∞ => x) from measurable_id) (measurable_weightedAreaSum hW),
    lintegral_prod _ (measurable_weightedAreaSum hW).aemeasurable]
  have h_eval (j : ℕ) : (∫⁻ z : ℕ → ℝ≥0∞, z j ∂η) = ∫⁻ v, v ∂ν := by
    rw [← lintegral_map (show Measurable (fun x : ℝ≥0∞ => x) from measurable_id) (measurable_pi_apply j), Measure.infinitePi_map_eval]
  have h_inner (w : Ω) : (∫⁻ z : ℕ → ℝ≥0∞, ∑' j, W w j * z j ∂η) =
      (∑' j, W w j) * (∫⁻ v, v ∂ν) := by
    rw [lintegral_tsum (fun j => ((measurable_pi_apply j).const_mul (W w j)).aemeasurable),
      ← ENNReal.tsum_mul_right]
    exact tsum_congr fun j => by
      rw [lintegral_const_mul _ (measurable_pi_apply j), h_eval j]
  calc
    _ = ∫⁻ w, (∑' j, W w j) * (∫⁻ v, v ∂ν) ∂μ :=
      lintegral_congr_ae (Eventually.of_forall h_inner)
    _ = _ := lintegral_mul_const _ (Measurable.tsum hW)

private theorem eq_of_ennreal_tail_le_of_mean_eq {μ ν : Measure ℝ≥0∞}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (horder : ∀ r : ℝ≥0∞, ν (Ioi r) ≤ μ (Ioi r))
    (hfin : (∫⁻ x, x ∂ν) ≠ ⊤)
    (hmean : (∫⁻ x, x ∂μ) = ∫⁻ x, x ∂ν) : μ = ν := by
  have hnν := ae_lt_top (μ := ν) measurable_id hfin
  have hnμ := ae_lt_top (μ := μ) measurable_id (hmean ▸ hfin)
  have toReal_mean {τ : Measure ℝ≥0∞} (hτ : ∀ᵐ x ∂τ, x < ⊤) :
      (∫⁻ y, ENNReal.ofReal y ∂τ.map ENNReal.toReal) = ∫⁻ x, x ∂τ := by
    rw [lintegral_map ENNReal.measurable_ofReal ENNReal.measurable_toReal]
    exact lintegral_congr_ae (hτ.mono fun _ hx => ENNReal.ofReal_toReal hx.ne)
  have htail {τ : Measure ℝ≥0∞} (hτ : ∀ᵐ x ∂τ, x < ⊤) {r : ℝ} (hr : 0 ≤ r) :
      τ.map ENNReal.toReal (Ioi r) = τ (Ioi (ENNReal.ofReal r)) := by
    rw [Measure.map_apply ENNReal.measurable_toReal measurableSet_Ioi]
    apply measure_congr
    filter_upwards [hτ] with x hx
    change (r < x.toReal) = (ENNReal.ofReal r < x)
    rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hx.ne, ENNReal.toReal_ofReal hr]
  have hnon (τ : Measure ℝ≥0∞) : ∀ᵐ x ∂τ.map ENNReal.toReal, 0 ≤ x := by
    rw [ae_map_iff ENNReal.measurable_toReal.aemeasurable measurableSet_Ici]
    exact ae_of_all _ fun _ => ENNReal.toReal_nonneg
  have hμ := hnon μ
  have hν := hnon ν
  have he : μ.map ENNReal.toReal = ν.map ENNReal.toReal := by
    apply eq_of_tail_le_of_mean_eq hμ hν
    · intro r
      by_cases hr : 0 ≤ r
      · rw [htail hnμ hr, htail hnν hr]
        exact horder _
      · have hall (τ : Measure ℝ≥0∞) [IsProbabilityMeasure τ] :
            τ.map ENNReal.toReal (Ioi r) = 1 := by
          rw [Measure.map_apply ENNReal.measurable_toReal measurableSet_Ioi,
            show ENNReal.toReal ⁻¹' Ioi r = univ by
              ext x; simp [lt_of_lt_of_le (lt_of_not_ge hr) ENNReal.toReal_nonneg], measure_univ]
        rw [hall μ, hall ν]
    · rwa [toReal_mean hnν]
    · rwa [toReal_mean hnμ, toReal_mean hnν]
  have hinv {τ : Measure ℝ≥0∞} (hτ : ∀ᵐ x ∂τ, x < ⊤) :
      (τ.map ENNReal.toReal).map ENNReal.ofReal = τ := by
    rw [Measure.map_map ENNReal.measurable_ofReal ENNReal.measurable_toReal]
    exact (Measure.map_congr (hτ.mono fun _ hx => ENNReal.ofReal_toReal hx.ne)).trans Measure.map_id
  rw [← hinv hnμ, ← hinv hnν, he]

/-- The stochastic bound of Corollary 6.7 (cor:area) implies the smoothing
identity for the reciprocal-biased stable law, by comparison of the means. -/
theorem stableAreaLaw_smoothing_of_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {W : Ω → ℕ → ℝ≥0∞} (hW : ∀ j, Measurable fun w => W w j)
    (hWmean : (∫⁻ w, ∑' j, W w j ∂μ) = 1)
    {β : ℝ} (hβ : 0 < β) {ρ : Measure ℝ} (hρ : IsPositiveStable β ρ)
    (htail : ∀ r : ℝ≥0∞, areaSmoothingLaw μ W (stableAreaLaw ρ) (Ioi r) ≤
      stableAreaLaw ρ (Ioi r)) :
    areaSmoothingLaw μ W (stableAreaLaw ρ) = stableAreaLaw ρ := by
  let : IsProbabilityMeasure (stableAreaLaw ρ) := ⟨stableAreaLaw_univ hβ hρ⟩
  let : IsProbabilityMeasure (areaSmoothingLaw μ W (stableAreaLaw ρ)) := by
    unfold areaSmoothingLaw
    infer_instance
  have hS := lintegral_stableAreaLaw_id hρ
  have hM : (∫⁻ v, v ∂areaSmoothingLaw μ W (stableAreaLaw ρ)) = 1 := by
    rw [lintegral_areaSmoothingLaw_id μ hW, hWmean, hS, mul_one]
  exact (eq_of_ennreal_tail_le_of_mean_eq htail (hM ▸ ENNReal.one_ne_top)
    (hS.trans hM.symm)).symm

open N6 in
/-- The area law from the genealogical martingale is a fixed point of the
same smoothing transform, with its ordinary independent daughter marks. -/
theorem genLimit_areaSmoothingLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {ωm ωp : ℝ} (hm : c.IsLowerRoot ωm ωp)
    (ha : c.IsAdmissible ωp) (α : ℝ) :
    let G (w : Ω) := genLimit α 1 (ξ w) (ζ w) ωm
    let W (w : Ω) (j : ℕ) := N19.birthWeight (ξ := ξ) (ζ := ζ) α 1 ωm w [j]
    areaSmoothingLaw μ W (μ.map G) = μ.map G := by
  intro G W
  let := (h.isDriver []).isProbabilityMeasure
  let D := drivingArray h
  let B := N19.arrayBirthLimit α ωm
  let A (d : KilledDriver) (j : ℕ) := N19.daughterWeight α ωm j d
  let R (w : Ω) : KilledDriver × (ℕ → DrivingArray) := (D w [], fun j u => D w (u ++ [j]))
  let η := Measure.infinitePi (fun _ : ℕ => μ.map D)
  let F (z : KilledDriver × (ℕ → DrivingArray)) := ∑' j, A z.1 j * B (z.2 j)
  let V (z : KilledDriver × (ℕ → ℝ≥0∞)) := ∑' j, A z.1 j * z.2 j
  have hmD : Measurable D := measurable_drivingArray h
  let : IsProbabilityMeasure (μ.map D) := inferInstanceAs (IsProbabilityMeasure (μ.map D))
  have hmD₀ : Measurable (fun w => D w []) := (measurable_pi_apply _).comp hmD
  have hmR : Measurable R := hmD₀.prodMk (measurable_pi_iff.mpr fun j =>
    measurable_pi_iff.mpr fun u => (measurable_pi_apply (u ++ [j])).comp hmD)
  have hmB : Measurable B := N19.measurable_arrayBirthLimit α ωm
  have hmA (j : ℕ) : Measurable (fun d => A d j) := N19.measurable_daughterWeight α ωm j
  have hmF : Measurable F := Measurable.tsum (fun j => ((hmA j).comp measurable_fst).mul
    (hmB.comp ((measurable_pi_apply j).comp measurable_snd)))
  have hmV : Measurable V := measurable_weightedAreaSum hmA
  have hb : (μ.map D).map B = μ.map G := by
    rw [Measure.map_map hmB hmD]
    exact Measure.map_congr (N19.ae_arrayBirthLimit_eq_genLimit h α ωm)
  have hmap : μ.map G = ((μ.map fun w => D w []).prod η).map F := by
    rw [← map_root_daughterArrays h, Measure.map_map hmF hmR]
    apply Measure.map_congr
    filter_upwards [N19.ae_genLimit_eq_weighted_subtree_limits h hm ha α,
      ae_all_iff.mpr (fun j => N19.ae_arrayBirthLimit_eq_genLimit
        (isCellDriving_subtree h [j]) α ωm)] with w hw hs
    exact hw.trans (tsum_congr fun j => congrArg (W w j * ·) (hs j).symm)
  conv_lhs => rw [areaSmoothingLaw, ← hb]
  rw [hmap]
  let mark (z : ℕ → DrivingArray) : ℕ → ℝ≥0∞ := fun j => B (z j)
  have hmark : Measurable mark := measurable_pi_iff.mpr fun j => hmB.comp (measurable_pi_apply j)
  have hη : η.map mark = Measure.infinitePi (fun _ : ℕ => (μ.map D).map B) :=
    Measure.infinitePi_map_pi _ (fun _ => hmB)
  have hleft : ((μ.map fun w => D w []).prod (η.map mark)).map V =
      (μ.prod (η.map mark)).map (fun z : Ω × (ℕ → ℝ≥0∞) => ∑' j, W z.1 j * z.2 j) := by
    have hp := Measure.map_prod_map μ (η.map mark) hmD₀
      (measurable_id (α := ℕ → ℝ≥0∞))
    rw [Measure.map_id] at hp
    rw [hp, Measure.map_map hmV (hmD₀.prodMap measurable_id)]
    rfl
  have hright : ((μ.map fun w => D w []).prod (η.map mark)).map V =
      ((μ.map fun w => D w []).prod η).map F := by
    have hp := Measure.map_prod_map (μ.map fun w => D w []) η
      (measurable_id (α := KilledDriver)) hmark
    rw [Measure.map_id] at hp
    rw [hp, Measure.map_map hmV (measurable_id.prodMap hmark)]
    rfl
  exact hη ▸ hleft.symm.trans hright

/-- After the stopped-volume stochastic bound, both laws in Corollary 6.7
(cor:area) are fixed points of the same transform with mean one. The
daughter weights have a strictly contracting power moment. -/
theorem area_smoothing_targets_of_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {θ : ℝ} (hθ : 1 / 2 < θ)
    (hκ : ∀ q ∈ Ioo θ (2 * θ + 1), c.kappa q = (kappaTheta θ q : EReal))
    {ρ : Measure ℝ} (hρ : IsPositiveStable (1 / (θ + 1 / 2)) ρ) (α : ℝ) :
    let W (w : Ω) (j : ℕ) := N19.birthWeight (ξ := ξ) (ζ := ζ) α 1 (θ + 1 / 2) w [j]
    let G (w : Ω) := genLimit α 1 (ξ w) (ζ w) (θ + 1 / 2)
    (∀ r : ℝ≥0∞, areaSmoothingLaw μ W (stableAreaLaw ρ) (Ioi r) ≤
      stableAreaLaw ρ (Ioi r)) →
    (∀ j, Measurable fun w => W w j) ∧
    (∫⁻ w, ∑' j, W w j ∂μ) = 1 ∧
    (∃ p : ℝ, 1 < p ∧ (∫⁻ w, ∑' j, W w j ^ p ∂μ) < 1) ∧
    areaSmoothingLaw μ W (stableAreaLaw ρ) = stableAreaLaw ρ ∧
    areaSmoothingLaw μ W (μ.map G) = μ.map G ∧ (∫⁻ w, G w ∂μ) = 1 := by
  intro W G htail
  let := (h.isDriver []).isProbabilityMeasure
  obtain ⟨ha, hm⟩ := admissible_of_kappaTheta (h.isDriver []) hθ hκ
  let p := (1 + (θ + 3 / 2) / (θ + 1 / 2)) / 2
  have hp₀ : 0 < θ + 1 / 2 := by linarith
  have hp₁ : 1 < (θ + 3 / 2) / (θ + 1 / 2) := by
    rw [lt_div_iff₀ hp₀, one_mul]
    linarith
  have hp : 1 < p := by dsimp [p]; linarith
  have hp' : p < (θ + 3 / 2) / (θ + 1 / 2) := by dsimp [p]; linarith
  obtain ⟨hW, hmean, hpower⟩ := daughterWeight_smoothing_moments h ha hm α hp hp'
  exact ⟨hW, hmean, ⟨p, hp, hpower⟩,
    stableAreaLaw_smoothing_of_tail μ hW hmean (one_div_pos.mpr hp₀) hρ htail,
    genLimit_areaSmoothingLaw h hm ha α, N19.lintegral_unit_genLimit_eq_one h hm ha α⟩

end GrowthFragmentationMartingales.C67
