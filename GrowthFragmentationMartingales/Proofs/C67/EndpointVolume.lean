/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.EndpointAsymptotic
public import GrowthFragmentationMartingales.Proofs.C67.EndpointStable
public import PlanarMapsGrowthFragmentations.Proofs.Proposition3FiniteTransport
public import PlanarMapsGrowthFragmentations.Results.BoltzmannProbability
public import PlanarMapsGrowthFragmentations.Results.PartitionFunction
public import BGW.Probability.LaplaceContinuity

@[expose] public section

open MeasureTheory Filter Set PlanarMapsGrowthFragmentations
open scoped ENNReal Topology

namespace GrowthFragmentationMartingales.C67

private theorem triangle_inner_volume_measurable (p : ℕ) :
    AEMeasurable (fun T : Triangulation => T.innerVertices) (boltzmann p) := by
  apply aemeasurable_to_countable'
  intro k
  apply Proposition3Finite.nullMeasurableSet_of_iso
  intro T U h hT
  obtain ⟨e⟩ := Counting.iso_mapIso h
  exact e.innerVertices.symm.trans hT

private theorem triangle_scaled_volume_measurable (n : ℕ) :
    AEMeasurable (fun T : Triangulation => (T.innerVertices : ℝ) /
      (4 * ((n : ℝ) + 2)^2 / 3)) (boltzmann (n + 2)) :=
  (measurable_of_countable (fun k : ℕ => (k : ℝ) /
    (4 * ((n : ℝ) + 2)^2 / 3))).comp_aemeasurable (triangle_inner_volume_measurable _)

/-- The inner volume of the critical Boltzmann triangulation, scaled by four
thirds of the squared perimeter. -/
noncomputable def normalizedTriangleVolume (n : ℕ) : ProbabilityMeasure ℝ :=
  letI : IsProbabilityMeasure (boltzmann (n + 2)) := boltzmannProbability _ (by omega)
  ⟨(boltzmann (n + 2)).map (fun T : Triangulation => (T.innerVertices : ℝ) /
    (4 * ((n : ℝ) + 2)^2 / 3)),
    inferInstance⟩

theorem integral_normalizedTriangleVolume_laplace (n : ℕ) {z : ℝ} (hz : 0 < z) :
    (∫ x, Real.exp (-(z * x)) ∂(normalizedTriangleVolume n : Measure ℝ)) =
      triangleVolumePGF (n + 2) (Real.exp (-(3 * z / (4 * ((n : ℝ) + 2)^2)))) := by
  classical
  let d : ℝ := 4 * ((n : ℝ) + 2)^2 / 3
  let V (T : Triangulation) : ℝ := (T.innerVertices : ℝ) / d
  let : IsProbabilityMeasure (boltzmann (n + 2)) := boltzmannProbability _ (by omega)
  have hd : 0 < d := by dsimp [d]; positivity
  have hV : AEMeasurable V (boltzmann (n + 2)) := triangle_scaled_volume_measurable n
  have hm : Measurable (fun x : ℝ => Real.exp (-(z * x))) := by fun_prop
  change (∫ x, Real.exp (-(z * x)) ∂(boltzmann (n + 2)).map V) = _
  rw [integral_map hV hm.aestronglyMeasurable]
  have hi : Integrable (fun T => Real.exp (-(z * V T))) (boltzmann (n + 2)) := by
    refine Integrable.of_bound (hm.comp_aemeasurable hV).aestronglyMeasurable 1 ?_
    apply Eventually.of_forall
    intro T
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hz.le (div_nonneg (Nat.cast_nonneg _) hd.le))
  rw [BoltzmannProbability.integral_boltzmann (n + 2) (fun T U h => ?_) hi]
  swap
  · obtain ⟨e⟩ := Counting.iso_mapIso h
    simp only [V, e.innerVertices]
  unfold triangleVolumePGF
  rw [← tsum_div_const]
  apply tsum_congr
  intro j
  have hfin := Enumeration.finite_triangulations j (n + 2)
  let := hfin.fintype
  have hc : Fintype.card (triangulations j (n + 2)) =
      (triangulations j (n + 2)).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfin, Set.Finite.toFinset_eq_toFinset, Set.toFinset_card]
  have hvol (q : triangulations j (n + 2)) : V (Quotient.out q.val) = (j : ℝ) / d := by
    simp only [V, (Counting.out_spec q).2.2]
  have hZ := BoltzmannProbability.Z_pos partitionFunction (p := n + 2) (by omega)
  have hw : 0 ≤ criticalWeight ^ j / Z (n + 2) :=
    div_nonneg (pow_nonneg (by unfold criticalWeight; positivity) _) hZ.le
  simp only [ENNReal.toReal_ofReal hw, hvol, tsum_fintype, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, hc, mul_pow, ← Real.exp_nat_mul]
  have hexp : -(z * ((j : ℝ) / d)) = (j : ℝ) * -(3 * z / (4 * ((n : ℝ) + 2)^2)) := by
    dsimp [d]
    rw [div_div_eq_mul_div]
    ring
  rw [hexp]
  ring

/-- At the endpoint of Corollary 6.7 (cor:area) the unpointed disk volume
of the critical triangulation converges to the reciprocal-biased stable law. -/
theorem tendsto_normalizedTriangleVolume {ρ : Measure ℝ} (hρ : IsPositiveStable (1 / 2) ρ) :
    ∃ P : ProbabilityMeasure ℝ, (P : Measure ℝ) = reciprocalBias ρ 1 ∧
      Tendsto normalizedTriangleVolume atTop (𝓝 P) := by
  let := hρ.1
  let : IsProbabilityMeasure (reciprocalBias ρ 1) := by
    constructor
    rw [reciprocalBias, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_stable_reciprocal (by norm_num) hρ
  let Λ (z : ℝ) := Real.log (1 + Real.sqrt (2 * z)) - Real.sqrt (2 * z)
  have hΛ (z : ℝ) : Real.exp (Λ z) =
      (1 + Real.sqrt (2 * z)) * Real.exp (-Real.sqrt (2 * z)) := by
    dsimp [Λ]
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by positivity)]
  have hzero : Λ 0 = 0 := by simp [Λ]
  have hcont : Continuous fun z => Real.exp (Λ z) := by
    simp_rw [hΛ]
    fun_prop
  refine ⟨⟨reciprocalBias ρ 1, inferInstance⟩, rfl,
    BGW.Probability.tendsto_of_exponential_laplace_limit_of_laplace_eq Λ hzero
      hcont.continuousWithinAt _ ?_ ?_ ?_⟩
  · intro z hz
    simp_rw [hΛ]
    have hform : (fun n => ∫ x, Real.exp (-z * x) ∂(normalizedTriangleVolume n : Measure ℝ)) =
        fun n => triangleVolumePGF (n + 2)
          (Real.exp (-(3 * z / (4 * ((n : ℝ) + 2)^2)))) := by
      funext n
      simpa only [neg_mul] using integral_normalizedTriangleVolume_laplace n hz
    rw [hform]
    exact tendsto_triangleVolumePGF hz
  · intro z hz
    by_contra hn
    have he : (∫ x, Real.exp (-z * x) ∂reciprocalBias ρ 1) =
        (1 + Real.sqrt (2 * z)) * Real.exp (-Real.sqrt (2 * z)) := by
      simpa only [neg_mul] using integral_reciprocalBias_half_laplace hρ hz
    rw [integral_undef hn] at he
    exact (by positivity : 0 < (1 + Real.sqrt (2 * z)) *
      Real.exp (-Real.sqrt (2 * z))).ne' he.symm
  · intro z hz
    rw [hΛ]
    simpa only [neg_mul] using integral_reciprocalBias_half_laplace hρ hz

end GrowthFragmentationMartingales.C67
