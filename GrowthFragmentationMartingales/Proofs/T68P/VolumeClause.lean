/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.VolumeDepth
public import GrowthFragmentationMartingales.Proofs.T68Assembly
public import GrowthFragmentationMartingales.Proofs.ExistsAreaMeasure
public import GrowthFragmentationMartingales.Proofs.P46.AreaKernel

/-!
Run the volume induction on the standard Borel driving array, then
identify its area-weighted path law with the frozen pointed clause.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68P

open T68 T68R N6 N19

set_option maxHeartbeats 1300000 in
/-- The area-weighted ranked convergence obtained from the two
lower-root volume mixtures at moving cutoffs. -/
theorem tendstoInLaw_pointed_ranked_of_volume
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL ξ ζ μ) {Ar : Ω → Measure (ℕ → ℕ)}
    {Aμ : Measure (Ω × (ℕ → ℕ))}
    (hAr : ∀ᵐ w ∂μ, IsAreaMeasure (1 - θ) 1 (ξ w) (ζ w) (θ + 1 / 2) (Ar w))
    (hAμ : IsAreaTiltedLaw 1 μ (θ + 1 / 2) Ar Aμ) :
    TendstoInLaw atTop (pointedBoltzmannLaw q) (fun ℓ w => rankedBallPath θ ℓ w.map)
      Aμ (fun w => rankedCellPath q c γ θ ξ ζ w.1) := by
  let α := 1 - θ
  have hθ0 : 1 / 2 < θ := by linarith
  obtain ⟨hu, hl⟩ := P52.roots_of_kappaTheta hθ0 hL.2.2
  obtain ⟨c', hc', had, _⟩ := P52.exists_admissible_kappaTheta_cell ⟨hθ0, hq.2.2.2.2.1.le⟩
  have had' : cL.IsAdmissible (θ + 3 / 2) := (P66.kappaThetaCell_unique hθ0 hL hc').symm ▸ had
  have hfinite {ω : ℝ} (hω : ω ∈ Ioo θ (2 * θ + 1)) :
      ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Icc ω (ω + r), cL.kappa x ≠ ⊤ := by
    refine ⟨(2 * θ + 1 - ω) / 2, by linarith [hω.2], ?_⟩
    intro x hx
    rw [hL.2.2 _ ⟨hω.1.trans_le hx.1, by linarith [hx.2, hω.2]⟩]
    exact EReal.coe_ne_top _
  obtain ⟨cp, hp⟩ := existsShift_proof cL _ hu.1 hu.2.2.1 (hfinite ⟨by linarith, by linarith⟩)
  obtain ⟨cm, hm⟩ := existsShift_proof cL _ hl.1 hl.2.2.1 (hfinite ⟨by linarith, by linarith⟩)
  obtain ⟨Ωp, mp, μp, yp, ζp, hyp⟩ := exists_driver cp
  obtain ⟨Ωm, mm, μm, ym, ζm, hym⟩ := exists_driver cm
  let : MeasurableSpace Ωp := mp
  let : MeasurableSpace Ωm := mm
  let A := drivingArray hξ
  let ν := μ.map A
  let Y (w : DrivingArray) (u : Ulam) := canonicalPath (w u)
  let L (w : DrivingArray) (u : Ulam) := (w u).2
  have hν : IsCellDriving cL Y L ν := isCellDriving_canonical_array hξ
  let : IsProbabilityMeasure ν := (hν.isDriver []).isProbabilityMeasure
  let : Nonempty DrivingArray := nonempty_of_isProbabilityMeasure ν
  obtain ⟨Ar', hAr'm, hAr'⟩ := existsAreaMeasure_proof cL _ _ α 1 had' hl one_pos DrivingArray ν Y L hν
  obtain ⟨P, hPprob, hP⟩ := N20.exists_areaTiltedLaw_of_mean (q := θ + 1 / 2) one_pos hAr'm
    (N20.lintegral_area_univ hν had' hl one_pos hAr')
  let : IsProbabilityMeasure P := hPprob
  obtain ⟨B, hB, hD⟩ := exists_countable_pointed_moving_binary h66 hq hθ hL hp hm hν hAr' hP hyp hym
  have hLaw := tendstoInLaw_pointed_ranked_of_moving_binary hq hθ hL hν hAr' hP hB hD
  have hA : Measurable A := measurable_drivingArray hξ
  let A' := drivingArray hν
  have hA' : Measurable A' := measurable_drivingArray hν
  have hcanon (w : Ω) : A' (A w) = A w := by
    funext u
    apply Prod.ext
    · apply Subtype.ext
      exact congrFun (canonical_drivingArray_eq hξ w) u
    · rfl
  have hcanon_map : ∀ᵐ w ∂ν, A' w = w := by
    have hs : MeasurableSet {w | A' w = w} := measurableSet_eq_fun hA' measurable_id
    exact (ae_map_iff hA.aemeasurable hs).mpr (ae_of_all _ hcanon)
  have heq : ν.map A' = ν := (Measure.map_congr hcanon_map).trans Measure.map_id
  have hAmap : P.map Prod.fst ≪ ν := by
    rw [map_fst_areaTilted_eq_withDensity_genLimit hAr' hP]
    exact withDensity_absolutelyContinuous _ _
  have hN : Aμ.map (A ∘ Prod.fst) = P.map Prod.fst := by
    calc
      _ = ν.withDensity (arrayBirthLimit α (θ + 1 / 2)) :=
        map_areaTilted_drivingArray_eq_density hξ hAr hAμ
      _ = P.map (A' ∘ Prod.fst) := by
        rw [map_areaTilted_drivingArray_eq_density hν hAr' hP]
        exact congrArg (fun M => M.withDensity (arrayBirthLimit α (θ + 1 / 2))) heq.symm
      _ = _ := Measure.map_congr (ae_of_ae_map measurable_fst.aemeasurable (hAmap.ae_le hcanon_map))
  let Z := rankedCellPath q c γ θ Y L
  let X (w : Ω × (ℕ → ℕ)) := rankedCellPath q c γ θ ξ ζ w.1
  have hXeq : Z ∘ A ∘ Prod.fst = X := by
    funext w
    have hYeq : Y (A w.1) = ξ w.1 := canonical_drivingArray_eq hξ w.1
    have hLeq : L (A w.1) = ζ w.1 := rfl
    change rankedCellPath q c γ θ Y L (A w.1) = _
    unfold rankedCellPath
    rw [hYeq, hLeq]
    rfl
  have hZ := (aePath_ordinary_rankedCell_of_proposition6_6 h66 hq hθ hL hν).aemeasurable.mono_ac hAmap
  have hX := aePath_areaTilted_rankedCell_of_proposition6_6 h66 hq hθ hL hξ hAμ
  refine ⟨hLaw.1, ⟨hX.1, aemeasurable_const⟩, hLaw.2.2.1, hX.2, ?_⟩
  intro f hf hb hc
  have htest : AEMeasurable (fun w : DrivingArray => f (Z w, ())) (P.map Prod.fst) :=
    hf.comp_aemeasurable (hZ.prodMk
      (show AEMeasurable (fun _ : DrivingArray => ()) (P.map Prod.fst) from aemeasurable_const))
  have h₀ : (∫ w, f (Z w, ()) ∂(Aμ.map (A ∘ Prod.fst))) =
      ∫ w, f (Z (A w.1), ()) ∂Aμ :=
    integral_map (hA.comp measurable_fst).aemeasurable (hN.symm ▸ htest).aestronglyMeasurable
  rw [hN] at h₀
  have hetest := h₀.symm.trans (integral_map measurable_fst.aemeasurable htest.aestronglyMeasurable)
  change (∫ w, f ((Z ∘ A ∘ Prod.fst) w, ()) ∂Aμ) = _ at hetest
  rw [hXeq] at hetest
  change Tendsto _ _ (𝓝 (∫ w, f (X w, ()) ∂Aμ))
  rw [hetest]
  exact hLaw.2.2.2.2 f hf hb hc

/-- The pointed clause of Theorem 6.8 (thm:GF) from Proposition 6.6. -/
theorem pointedClause68_volume : Proposition6_6 → PointedClause68 := by
  intro h66 q c γ θ hq hθ cL hL Ω mΩ μ ξ ζ hξ
  dsimp only
  intro Ar hAr P hP
  exact tendstoInLaw_pointed_ranked_of_volume h66 hq hθ hL hξ hAr hP

end GrowthFragmentationMartingales.T68P
