/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.RegularVariation
public import GrowthFragmentationMartingales.Proofs.DriverLLN.Basic
public import GrowthFragmentationMartingales.Proofs.Jumps.IncrementLaw
public import GrowthFragmentationMartingales.Proofs.P52.Roots
public import GrowthFragmentationMartingales.Proofs.T33.ShiftedLaw
public import PlanarMapsGrowthFragmentations.Limit.ChainLimitDriver

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

/-- Neither of the two Cramér shifts in Proposition 6.6 has killing. -/
theorem shifted_killing_eq_zero {θ : ℝ} (hθ : 1 / 2 < θ) {cL cp cm : Characteristics}
    (hL : IsKappaThetaCell θ cL) (hp : cp.IsShiftOf cL (θ + 3 / 2))
    (hm : cm.IsShiftOf cL (θ + 1 / 2)) : cp.killing = 0 ∧ cm.killing = 0 := by
  obtain ⟨hu, hl⟩ := P52.roots_of_kappaTheta hθ hL.2.2
  exact ⟨N13.killing_eq_zero_of_shift hu.2.2.1 hp, N13.killing_eq_zero_of_shift hl.2.2.1 hm⟩

/-- An exponent identity in the package's truncation convention identifies the
triplet of the accelerated driver. -/
theorem isLevy_accelerate_of_charExponent {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ch : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver ch ξ ζ μ) {σ b : ℝ} {Pi : Measure ℝ}
    (hexp : ∀ u : ℝ, SelfSimilarMarkovChains.charExponent σ b Pi u =
      ((cq c θ : ℝ) : ℂ) * N1.exponent ch ((u : ℂ) * Complex.I)) :
    SelfSimilarMarkovChains.IsLevy σ b Pi (fun t w => ξ w ((cq c θ).toNNReal * t)) μ := by
  let a := (cq c θ).toNNReal
  have ha : (a : ℝ) = cq c θ := Real.coe_toNNReal _ (cq_pos hq).le
  have hm : Monotone (fun t : ℝ≥0 => a * t) := fun _ _ h => mul_le_mul_right h _
  refine ⟨fun t => hξ.measurable (a * t), fun w =>
    PlanarMapsGrowthFragmentations.isCadlag_comp_monotone (hξ.cadlag w) (by fun_prop) hm,
    fun w => by simpa only [mul_zero] using hξ.zero w, ?_, ?_⟩
  · intro n t ht
    exact hξ.indep n (fun i => a * t i) (hm.comp ht)
  · intro s t hst u
    rw [N4.charFun_map_increment hξ (hm hst), hexp]
    congr 1
    push_cast
    rw [ha]
    ring

/-- At unit initial mass the project's unkilled cell and the chain package's
Lamperti transform agree pathwise. -/
theorem lamperti_eq_cellProcess_top (θ : ℝ) (y : Path) (t : ℝ≥0) :
    SelfSimilarMarkovChains.lamperti θ y t = cellProcess (-θ) 1 y ⊤ t := by
  have hclock (u : ℝ≥0) :
      lampertiClock (-θ) y ⊤ u = SelfSimilarMarkovChains.clock θ y u := by
    unfold lampertiClock SelfSimilarMarkovChains.clock
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro s hs
    simp [hs.1]
  have hlife : lampertiTotal (-θ) y ⊤ = SelfSimilarMarkovChains.lifetime θ y := by
    simp [lampertiTotal, SelfSimilarMarkovChains.lifetime]
  simp [SelfSimilarMarkovChains.lamperti, cellProcess, hlife, hclock]

/-- An accelerated unkilled driver gives the deterministic time change
that appears in Proposition 6.6. -/
theorem ae_lamperti_accelerate_eq_cellProcess {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ch : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver ch ξ ζ μ) (hk : ch.killing = 0) :
    ∀ᵐ w ∂μ, ∀ t : ℝ≥0,
      SelfSimilarMarkovChains.lamperti θ (fun u => ξ w ((cq c θ).toNNReal * u)) t =
        cellProcess (-θ) 1 (ξ w) (ζ w) (Real.toNNReal (cq c θ * t)) := by
  have hpos := cq_pos hq
  have hspeed : 0 < (cq c θ).toNNReal := Real.toNNReal_pos.mpr hpos
  filter_upwards [DriverLLN.ae_lifetime_eq_top ch ξ ζ μ hξ hk] with w hw
  intro t
  rw [PlanarMapsGrowthFragmentations.D61.lamperti_accelerate hspeed (hξ.cadlag w)]
  change SelfSimilarMarkovChains.lamperti θ (ξ w) ((cq c θ).toNNReal * t) = _
  rw [lamperti_eq_cellProcess_top, hw, Real.toNNReal_mul hpos.le, Real.toNNReal_coe]

end GrowthFragmentationMartingales.P66
