/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.RankedSmoothingTail
public import GrowthFragmentationMartingales.Proofs.C67.DiskRankedTail
public import GrowthFragmentationMartingales.Proofs.C67.TriangleRankedTail
public import GrowthFragmentationMartingales.Proofs.C67.AreaLaplace
public import GrowthFragmentationMartingales.Proofs.C67.Index
public import GrowthFragmentationMartingales.Proofs.ExplicitWeightInClass
public import GrowthFragmentationMartingales.Proofs.ExistsCellDriving
public import GrowthFragmentationMartingales.Proofs.T51.Shift
public import GrowthFragmentationMartingales.Proofs.S42.SystemScaling
public import GrowthFragmentationMartingales.Proofs.P66.RegularVariation
public import PlanarMapsGrowthFragmentations.Proofs.Proposition12Lamperti

@[expose] public section

open MeasureTheory Set Filter Topology PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.C67

/-- The area law follows from finite filling bounds for the root cell
observed at any positive constant speed. -/
theorem area_law_of_root_volume_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {θ : ℝ} (hθ : 1 / 2 < θ)
    (hκ : ∀ q ∈ Ioo θ (2 * θ + 1), c.kappa q = (kappaTheta θ q : EReal))
    {ρ : Measure ℝ} (hρ : IsPositiveStable (1 / (θ + 1 / 2)) ρ) (α a₀ : ℝ)
    {a : ℝ≥0} (ha : 0 < a) :
    let Z (w : Ω) : Path := fun t => cellProcess a₀ 1 (ξ w []) (ζ w []) (a * t)
    AEPath μ Z →
    (∀ (T : ℝ≥0) (k : ℕ) (r : ℝ), ∃ S : ProbabilityMeasure ℝ, (S : Measure ℝ) = reciprocalBias ρ 1 ∧
      (∫⁻ w, (weightedVolumeLaw (fun i : Fin k =>
        rankedHorizonWeight (θ + 1 / 2) T (CadlagPath.ofFun (Z w)) i.val) (fun _ => S) :
          Measure ℝ) (Ioi r) ∂μ) ≤ (S : Measure ℝ) (Ioi r)) →
    μ.map (fun w => genLimit α 1 (ξ w) (ζ w) (θ + 1 / 2)) = stableAreaLaw ρ := by
  intro Z hZ hbound
  let β := θ + 1 / 2
  have hβ : 0 < β := by dsimp [β]; linarith
  let := (h.isDriver []).isProbabilityMeasure
  obtain ⟨S, hS, _⟩ := hbound 0 0 0
  have hb (T : ℝ≥0) (k : ℕ) (r : ℝ) := hbound T k r
  have hbound' (T : ℝ≥0) (k : ℕ) (r : ℝ) :
      (∫⁻ w, (weightedVolumeLaw (fun i : Fin k =>
        rankedHorizonWeight β T (CadlagPath.ofFun (Z w)) i.val) (fun _ => S) :
          Measure ℝ) (Ioi r) ∂μ) ≤ (S : Measure ℝ) (Ioi r) := by
    obtain ⟨P, hP, h⟩ := hb T k r
    have he := ProbabilityMeasure.toMeasure_injective (hP.trans hS.symm)
    exact he ▸ h
  have hSupp : ∀ᵐ v ∂(S : Measure ℝ), 0 ≤ v := by
    rw [hS, reciprocalBias]
    apply (Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous ρ _))
    have hpos : ∀ᵐ v ∂ρ, 0 < v := by
      rw [ae_iff]
      simpa only [not_lt, Iic] using hρ.2.1
    exact hpos.mono fun _ hv => hv.le
  let W (w : Ω) (j : ℕ) := N19.birthWeight (ξ := ξ) (ζ := ζ) α 1 β w [j]
  have hW (j : ℕ) : Measurable fun w => W w j := N19.measurable_birthWeight h α 1 β [j]
  have hsize (w : Ω) (j : ℕ) : W w j = ENNReal.ofReal (negJumpSize (Z w) j ^ β) := by
    have ht := (N28.negJumpTime_scale (cellProcess a₀ 1 (ξ w []) (ζ w []))
      (m := 1) zero_lt_one ha j).2
    simp only [one_mul] at ht
    let x := negJumpSize (cellProcess a₀ 1 (ξ w []) (ζ w [])) j
    have hx : negJumpSize (cellProcess α 1 (ξ w []) (ζ w [])) j = x :=
      negJumpSize_index_eq ((h.isDriver []).cadlag w) j
    change N19.sizeWeight β (negJumpSize (cellProcess α 1 (ξ w []) (ζ w [])) j) =
      ENNReal.ofReal (negJumpSize (Z w) j ^ β)
    rw [hx, show negJumpSize (Z w) j = x from ht]
    rcases N20.negJumpSize_eq_zero_or_pos (cellProcess a₀ 1 (ξ w []) (ζ w [])) j with hx₀ | hx₀
    · change x = 0 at hx₀
      simp [hx₀, N19.sizeWeight, Real.zero_rpow hβ.ne']
    · change 0 < x at hx₀
      simp [N19.sizeWeight, hx₀]
  have hpush : (S : Measure ℝ).map ENNReal.ofReal = stableAreaLaw ρ := by
    rw [hS]
    rfl
  apply area_law_of_tail h hθ hκ hρ α
  intro r
  have ht := smoothing_tail_of_ranked_volume_tails μ hZ hβ S hSupp hW
    (ae_of_all _ hsize) hbound' r
  rwa [hpush] at ht

/-- Shifts at the two interior roots of the common cumulant exist. -/
theorem exists_kappaTheta_shifts {θ : ℝ} (hθ : 1 / 2 < θ) {c : Characteristics}
    (hκ : ∀ q ∈ Ioo θ (2 * θ + 1), c.kappa q = (kappaTheta θ q : EReal)) :
    ∃ cp cm : Characteristics, cp.IsShiftOf c (θ + 3 / 2) ∧ cm.IsShiftOf c (θ + 1 / 2) := by
  have hh (w : ℝ) (hw : w ∈ Ioo θ (2 * θ + 1)) (hw₀ : 0 ≤ w) (hz : c.kappa w = 0) :
      ∃ d : Characteristics, d.IsShiftOf c w := by
    let r := (2 * θ + 1 - w) / 2
    have hr : 0 < r := by dsimp [r]; linarith [hw.2]
    have hwin : r + w ∈ Ioo θ (2 * θ + 1) :=
      ⟨by linarith [hw.1], by dsimp [r]; linarith [hw.2]⟩
    obtain ⟨d, _, _, _, hd⟩ := T51.exists_shifted_characteristics c hw₀ hz.le
      ⟨r, hr, N2Shift.largeMoment_ne_top_of_kappa_ne_top
        ((hκ _ hwin).trans_ne (EReal.coe_ne_top _))⟩
    exact ⟨d, fun q hq => by simpa only [add_comm] using hd q hq⟩
  obtain ⟨hp, hm⟩ := P52.roots_of_kappaTheta hθ hκ
  obtain ⟨cp, hcp⟩ := hh _ ⟨by linarith, by linarith⟩ (by linarith) hp.2.2.1
  obtain ⟨cm, hcm⟩ := hh _ ⟨by linarith, by linarith⟩ (by linarith) hm.2.2.1
  exact ⟨cp, cm, hcp, hcm⟩

/-- Corollary 6.7 in the locally largest representation, including the
critical triangulation endpoint. The self-similarity index is arbitrary. -/
theorem area_law_of_kappaThetaCell (h66 : Proposition6_6)
    {θ : ℝ} (hθ : θ ∈ Ioc (1 / 2 : ℝ) (3 / 2)) {cL : Characteristics}
    (hL : IsKappaThetaCell θ cL) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (h : IsCellDriving cL ξ ζ μ)
    {ρ : Measure ℝ} (hρ : IsPositiveStable (1 / (θ + 1 / 2)) ρ) (α : ℝ) :
    μ.map (fun w => genLimit α 1 (ξ w) (ζ w) (θ + 1 / 2)) = stableAreaLaw ρ := by
  let := (h.isDriver []).isProbabilityMeasure
  rcases hθ.2.eq_or_lt with he | hlt
  · subst θ
    have hρ' : IsPositiveStable (1 / 2) ρ := by
      convert hρ using 1
      norm_num
    let a := (1 / KappaTheta.densityConstant (3 / 2)).toNNReal * (2 * tTri)
    have ha : 0 < a := mul_pos
      (Real.toNNReal_pos.mpr (one_div_pos.mpr (KappaTheta.densityConstant_pos (by norm_num))))
      Proposition12Node.peelingSpeed_pos
    have hper := tendstoInLaw_stoppedTrianglePerimeter hL (h.isDriver [])
    have h' : TendstoInLaw atTop boltzmann stoppedTrianglePerimeter μ
        (fun w t => cellProcess (-(3 / 2)) 1 (ξ w []) (ζ w []) (a * t)) := by
      simpa only [a, mul_assoc] using hper
    refine area_law_of_root_volume_bounds h (by norm_num) hL.2.2 hρ α (-(3 / 2)) ha
      h'.aePath_limit ?_
    intro T k r
    simpa only [show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num] using triangle_ranked_volume_tail_le h' hρ' T k r
  · let q := explicitWeight θ
    let c := explicitC θ
    let γ := explicitGamma θ
    have hq : IsWeightClass q c γ θ := explicitWeightInClass_proof θ ⟨hθ.1, hlt⟩
    obtain ⟨cp, cm, hcp, hcm⟩ := exists_kappaTheta_shifts hθ.1 hL.2.2
    obtain ⟨Ωp, mΩp, μp, ξp, ζp, hp⟩ := exists_driver cp
    obtain ⟨Ωm, mΩm, μm, ξm, ζm, hm⟩ := exists_driver cm
    let a := Real.toNNReal (cq c θ)
    have ha : 0 < a := Real.toNNReal_pos.mpr (P66.cq_pos hq)
    have hper := tendstoInLaw_stoppedDiskPerimeter h66 hq hL hcp hcm (h.isDriver []) hp hm
    have h' : TendstoInLaw atTop (boltzmannLaw q) (stoppedDiskPerimeter θ) μ
        (fun w t => cellProcess (-θ) 1 (ξ w []) (ζ w []) (a * t)) := by
      simpa only [a, Real.toNNReal_mul (P66.cq_pos hq).le, Real.toNNReal_coe] using hper
    exact area_law_of_root_volume_bounds h hθ.1 hL.2.2 hρ α (-θ) ha h'.aePath_limit
      (disk_ranked_volume_tail_le hq h' hρ)

end GrowthFragmentationMartingales.C67
