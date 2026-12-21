/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L23.LimitMoments
public import GrowthFragmentationMartingales.Proofs.Area.Descendants

/-!
Project the continuous area bias onto the complete root driver by
integrating the independent daughter-subtree limits. Their mean one leaves
the lower-root power of the root's live downward jumps.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68P

open N5 N6 N19

/-- Forgetting the tagged leaf of the area-tilted law gives the
ordinary tree weighted by its terminal intrinsic area. -/
theorem map_fst_areaTilted_eq_withDensity_genLimit
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {α q : ℝ} {Ar : Ω → Measure (ℕ → ℕ)}
    (hAr : ∀ᵐ w ∂μ, IsAreaMeasure α 1 (ξ w) (ζ w) q (Ar w))
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsAreaTiltedLaw 1 μ q Ar P) :
    P.map Prod.fst = μ.withDensity (fun w => genLimit α 1 (ξ w) (ζ w) q) := by
  ext S hS
  rw [Measure.map_apply measurable_fst hS, withDensity_apply _ hS,
    show Prod.fst ⁻¹' S = S ×ˢ (univ : Set (ℕ → ℕ)) by ext; simp,
    hP _ hS _ MeasurableSet.univ, Real.one_rpow, ENNReal.ofReal_one, one_mul]
  exact lintegral_congr_ae (ae_restrict_of_ae (hAr.mono fun _ hw =>
    N26.areaMeasure_univ_eq_genLimit hw))

/-- On tests of the root driver the intrinsic area weight projects to the
sum of all lower-root daughter weights. -/
theorem lintegral_genLimit_mul_rootTest
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {q p : ℝ} (hm : c.IsLowerRoot q p)
    (ha : c.IsAdmissible p) (α : ℝ) {F : KilledDriver → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w, genLimit α 1 (ξ w) (ζ w) q * F (drivingArray h w []) ∂μ) =
      ∫⁻ w, driverJumpPowerSum q (ξ w []) (ζ w []) ⊤ * F (drivingArray h w []) ∂μ := by
  let _ := (h.isDriver []).isProbabilityMeasure
  let D := drivingArray h
  let δ := μ.map D
  let R (w : Ω) : KilledDriver × (ℕ → DrivingArray) := (D w [], fun j u => D w (u ++ [j]))
  let η := Measure.infinitePi fun _ : ℕ => δ
  let A (d : KilledDriver) (j : ℕ) := daughterWeight α q j d
  let B := arrayBirthLimit α q
  let H (z : KilledDriver × (ℕ → DrivingArray)) :=
    (∑' j, A z.1 j * B (z.2 j)) * F z.1
  have hmD : Measurable D := measurable_drivingArray h
  let _ : IsProbabilityMeasure δ := inferInstanceAs (IsProbabilityMeasure (μ.map D))
  have hmroot : Measurable (fun w => D w []) := (measurable_pi_apply _).comp hmD
  have hmR : Measurable R := hmroot.prodMk (measurable_pi_iff.mpr fun j =>
    measurable_pi_iff.mpr fun u => (measurable_pi_apply (u ++ [j])).comp hmD)
  have hmB : Measurable B := measurable_arrayBirthLimit α q
  have hmH : Measurable H := (Measurable.tsum fun j =>
    ((measurable_daughterWeight α q j).comp measurable_fst).mul
      (hmB.comp ((measurable_pi_apply j).comp measurable_snd))).mul (hF.comp measurable_fst)
  have he : (fun w => genLimit α 1 (ξ w) (ζ w) q * F (D w [])) =ᵐ[μ] H ∘ R := by
    filter_upwards [ae_genLimit_eq_weighted_subtree_limits h hm ha α,
      ae_all_iff.mpr (fun j => ae_arrayBirthLimit_eq_genLimit (isCellDriving_subtree h [j]) α q)]
      with w hw hsub
    rw [hw]
    apply congrArg (· * F (D w []))
    exact tsum_congr fun j => congrArg (birthWeight (ξ := ξ) (ζ := ζ) α 1 q w [j] * ·) (hsub j).symm
  rw [lintegral_congr_ae he]
  change (∫⁻ w, H (R w) ∂μ) = _
  rw [← lintegral_map hmH hmR,
    show μ.map R = (μ.map (fun w => D w [])).prod η from map_root_daughterArrays h,
    lintegral_prod _ hmH.aemeasurable]
  have hB (j : ℕ) : (∫⁻ z : ℕ → DrivingArray, B (z j) ∂η) = 1 := by
    rw [← lintegral_map hmB (measurable_pi_apply j),
      show η.map (fun z => z j) = δ from Measure.infinitePi_map_eval _ j, lintegral_map hmB hmD]
    exact (lintegral_congr_ae (ae_arrayBirthLimit_eq_genLimit h α q)).trans
      (lintegral_unit_genLimit_eq_one h hm ha α)
  have hH (d : KilledDriver) : (∫⁻ z, H (d, z) ∂η) = (∑' j, A d j) * F d := by
    change (∫⁻ z, (∑' j, A d j * B (z j)) * F d ∂η) = _
    have hsum : Measurable (fun z : ℕ → DrivingArray => ∑' j, A d j * B (z j)) :=
      Measurable.tsum fun j => measurable_const.mul (hmB.comp (measurable_pi_apply j))
    rw [lintegral_mul_const _ hsum, lintegral_tsum (f := fun j (z : ℕ → DrivingArray) => A d j * B (z j))
      (fun j => ((hmB.comp (measurable_pi_apply j)).const_mul (A d j)).aemeasurable)]
    congr 1
    apply tsum_congr
    intro j
    have hm : Measurable (fun z : ℕ → DrivingArray => B (z j)) :=
      hmB.comp (measurable_pi_apply j)
    rw [lintegral_const_mul _ hm, hB, mul_one]
  simp_rw [hH]
  have htest : Measurable (fun d => (∑' j, A d j) * F d) :=
    (Measurable.tsum (measurable_daughterWeight α q)).mul hF
  rw [lintegral_map htest hmroot]
  have hsum := ae_sum_daughter_birthWeight_rpow h ⟨hm.1.le, hm.2.2.1⟩ ha.1 α
    (r := 1) zero_lt_one
  simp only [ENNReal.rpow_one, one_mul] at hsum
  exact lintegral_congr_ae (hsum.mono fun w hw => congrArg (· * F (D w [])) hw)

/-- The root-driver marginal of the area-tilted law is the lower-root
jump-power tilt of the ordinary root-driver marginal. -/
theorem map_areaTilted_rootDriver
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {q p : ℝ} (hm : c.IsLowerRoot q p)
    (ha : c.IsAdmissible p) {α : ℝ}
    {Ar : Ω → Measure (ℕ → ℕ)} (hAr : ∀ᵐ w ∂μ, IsAreaMeasure α 1 (ξ w) (ζ w) q (Ar w))
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsAreaTiltedLaw 1 μ q Ar P) :
    let root (w : Ω) := drivingArray h w []
    P.map (root ∘ Prod.fst) =
      (μ.withDensity (fun w => driverJumpPowerSum q (ξ w []) (ζ w []) ⊤)).map root := by
  intro root
  have hroot : Measurable root := (measurable_pi_apply _).comp (measurable_drivingArray h)
  rw [← Measure.map_map hroot measurable_fst, map_fst_areaTilted_eq_withDensity_genLimit hAr hP]
  ext S hS
  rw [Measure.map_apply hroot hS, Measure.map_apply hroot hS,
    withDensity_apply _ (hroot hS), withDensity_apply _ (hroot hS)]
  let F : KilledDriver → ℝ≥0∞ := S.indicator 1
  have hF : Measurable F := measurable_const.indicator hS
  have hE (g : Ω → ℝ≥0∞) : (root ⁻¹' S).indicator g = fun w => g w * F (root w) := by
    funext w
    by_cases hw : root w ∈ S <;> simp [F, hw]
  simp only [← lintegral_indicator (hroot hS), hE]
  exact lintegral_genLimit_mul_rootTest h hm ha α hF

end GrowthFragmentationMartingales.T68P
