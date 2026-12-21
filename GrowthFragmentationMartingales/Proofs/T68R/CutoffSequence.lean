/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.Assembly
public import GrowthFragmentationMartingales.Proofs.T68R.CellBinaryLimit

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open T68

/-- Convert a cutoff fraction to an integer half-perimeter. -/
@[expose] noncomputable def perimeterCutoff (b : ℝ) (ℓ : ℕ) : ℕ :=
  ⌊b * (ℓ : ℝ)⌋₊

theorem perimeterCutoff_le {b : ℝ} (hb : 0 ≤ b) (ℓ : ℕ) :
    (perimeterCutoff b ℓ : ℝ) ≤ b * ℓ :=
  Nat.floor_le (mul_nonneg hb (Nat.cast_nonneg ℓ))

/-- The selected sequence may depend on the law. Each cutoff law
concerns a single fixed positive fraction. -/
structure RetainedCutoffSequenceLaws {Ω : Type} [MeasurableSpace Ω]
    (q : ℕ → NNReal) (c γ θ : ℝ) (μ : Measure Ω) (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞) : Prop where
  ordinary : ∃ b : ℕ → ℝ, (∀ k, 0 < b k) ∧ Tendsto b atTop (𝓝 0) ∧
    ∀ k, TendstoInLaw atTop (fun n => boltzmannLaw q (n + 1))
      (fun n => cutHolePathAt θ (perimeterCutoff (b k) (n + 1)) (n + 1))
      μ (scaledRetainedCellPathAt q c γ θ ξ ζ (b k))
  infinite :
    TendstoInLaw atTop (boltzmannLaw q) (rankedBallPath θ) μ (rankedCellPath q c γ θ ξ ζ) →
    ∀ (P : Measure (Ω × (ℕ → ℕ))), IsTiltedLaw (1 - θ) 1 ξ ζ μ (θ + 3 / 2) P →
      ∀ U : ℕ → Measure BMap, (∀ ℓ, 1 ≤ ℓ → IsInfiniteBoltzmann q ℓ (U ℓ)) →
        ∃ b : ℕ → ℝ, (∀ k, 0 < b k) ∧ Tendsto b atTop (𝓝 0) ∧
          ∀ k, TendstoInLaw atTop (fun n => U (n + 1))
            (fun n => frozenRankedBallPathAt θ (perimeterCutoff (b k) (n + 1)) (n + 1))
            P (fun w => scaledRetainedCellPathAt q c γ θ ξ ζ (b k) w.1)
  pointed : ∀ Ar : Ω → Measure (ℕ → ℕ),
    (∀ᵐ w ∂μ, IsAreaMeasure (1 - θ) 1 (ξ w) (ζ w) (θ + 1 / 2) (Ar w)) →
      ∀ (P : Measure (Ω × (ℕ → ℕ))), IsAreaTiltedLaw 1 μ (θ + 1 / 2) Ar P →
        ∃ b : ℕ → ℝ, (∀ k, 0 < b k) ∧ Tendsto b atTop (𝓝 0) ∧
          ∀ k, TendstoInLaw atTop (fun n => pointedBoltzmannLaw q (n + 1))
            (fun n w => cutHolePathAt θ (perimeterCutoff (b k) (n + 1)) (n + 1) w.map)
            P (fun w => scaledRetainedCellPathAt q c γ θ ξ ζ (b k) w.1)

private theorem ordinary_frozen_cutoff_sequence_error
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (hbpos : ∀ k, 0 < b k)
    (T : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k => limsup (fun n => boltzmannLaw q (n + 1) {w | ∃ t ≤ T,
      η < dist (frozenRankedBallPathAt θ (perimeterCutoff (b k) (n + 1)) (n + 1) w t)
        (rankedBallPath θ (n + 1) w t)}) atTop) atTop (𝓝 0) := by
  have he (k n : ℕ) : boltzmannLaw q (n + 1) {w | ∃ t ≤ T,
      η < dist (frozenRankedBallPathAt θ (perimeterCutoff (b k) (n + 1)) (n + 1) w t)
        (rankedBallPath θ (n + 1) w t)} =
    boltzmannLaw q (n + 1) {w | ∃ t ≤ T,
      η < dist (cutHolePathAt θ (perimeterCutoff (b k) (n + 1)) (n + 1) w t)
        (rankedBallPath θ (n + 1) w t)} := by
    apply measure_congr
    filter_upwards [P64.ae_finiteDart_boltzmannLaw q (n + 1)] with w hw
    let : Finite w.Dart := hw
    simp only [frozenRankedBallPathAt, cutHolePathAt, frozenRankAt_eq_cutHoleRank]
  simp_rw [he]
  exact tendsto_ordinary_cutHole_metric_error_of_sequence hq (T68W.ae_cutoff_firstHalt_exploredPath q)
    hb (fun k => perimeterCutoff_le (hbpos k).le) T hη

/-- The ordinary ranked convergence uses only the ordinary cutoff
laws. The tagged cutoff laws can be applied after this clause. -/
theorem tendstoInLaw_ordinary_ranked_of_cutoff_sequence
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL ξ ζ μ) {b : ℕ → ℝ} (hbpos : ∀ k, 0 < b k) (hb : Tendsto b atTop (𝓝 0))
    (hconv : ∀ k, TendstoInLaw atTop (fun n => boltzmannLaw q (n+1))
      (fun n => cutHolePathAt θ (perimeterCutoff (b k) (n+1)) (n+1))
      μ (scaledRetainedCellPathAt q c γ θ ξ ζ (b k))) :
    TendstoInLaw atTop (boltzmannLaw q) (rankedBallPath θ) μ (rankedCellPath q c γ θ ξ ζ) := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  have hX := aePath_ordinary_rankedCell_of_proposition6_6 h66 hq hθ hL hξ
  obtain ⟨_, hconv, hcell⟩ := hasRankedCutoffLimit_of_retained_sequence hq
    (μ := boltzmannLaw q) (Lcut := fun k ℓ => cutHolePathAt θ (perimeterCutoff (b k) ℓ) ℓ) hX hconv
    (ae_tendstoUniformlyOn_ordinary_rankedRetainedCellPath hq hL hξ hb)
  let (n : ℕ) : IsProbabilityMeasure (boltzmannLaw q (n + 1)) :=
    P64.isProbabilityMeasure_boltzmannLaw hq (Nat.succ_pos n)
  exact tendstoInLaw_of_succ_of_aePath (aePath_rankedBall_ordinary q θ 0)
    (tendstoInLaw_ranked_of_metric_cutoffs (fun n => aePath_rankedBall_ordinary q θ (n + 1))
      hX hconv (fun T _ hη => tendsto_ordinary_cutHole_metric_error_of_sequence hq
        (T68W.ae_cutoff_firstHalt_exploredPath q) hb (fun k => perimeterCutoff_le (hbpos k).le) T hη) hcell)

set_option maxHeartbeats 600000 in
/-- Assemble Theorem 6.8 from the one-branch laws and the ranked
retained cutoff laws along positive fractions tending to zero. -/
theorem theorem6_8_of_proposition6_6_of_cutoff_sequence_laws (h66 : Proposition6_6)
    (hinputs : ∀ (q : ℕ → NNReal) (c γ θ : ℝ), IsWeightClass q c γ θ → 1 < θ →
      ∀ cL : Characteristics, IsKappaThetaCell θ cL →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞),
        IsCellDriving cL ξ ζ μ → RankedBranchLimits q c γ θ μ ξ ζ →
          RetainedCutoffSequenceLaws q c γ θ μ ξ ζ) :
    Theorem6_8 := by
  intro q c γ θ hq hθ cL hL Ω mΩ μ ξ ζ hξ
  dsimp only
  have hcut := hinputs q c γ θ hq hθ cL hL Ω μ ξ ζ hξ
    (rankedBranchLimits_of_proposition6_6 h66 hq hθ hL hξ)
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  have hθ' := hq.2.2.2.2.1
  have hhalf : 1 / 2 < θ := by linarith
  obtain ⟨c', hc', had, hlo⟩ := P52.exists_admissible_kappaTheta_cell ⟨hhalf, hθ'.le⟩
  have he := P66.kappaThetaCell_unique hhalf hL hc'
  have ha : cL.IsAdmissible (θ + 3 / 2) := he.symm ▸ had
  have hlow : cL.IsLowerRoot (θ + 1 / 2) (θ + 3 / 2) := he.symm ▸ hlo
  obtain ⟨b, hbpos, hb, hconv⟩ := hcut.ordinary
  have hOrd := tendstoInLaw_ordinary_ranked_of_cutoff_sequence h66 hq hθ hL hξ hbpos hb hconv
  obtain ⟨hfin, hfinInf, hfinPt⟩ := ae_kappaTheta_popSum_finite_three_laws hθ hθ' hL hξ
  refine ⟨aqSeries_lt_top hq hθ, ⟨hfin, hOrd⟩, ?_, ?_⟩
  · intro P hP
    refine ⟨hfinInf P hP, fun U hU => ?_⟩
    let : IsProbabilityMeasure P :=
      N21.isProbabilityMeasure_of_isTiltedLaw hξ zero_lt_one ⟨ha.2.1.le, ha.2.2.2.1⟩ ha.1 hP
    obtain ⟨b, hbpos, hb, hconv⟩ := hcut.infinite hOrd P hP U hU
    have hX := aePath_upperTilted_rankedCell_of_proposition6_6 h66 hq hθ hL hξ hP
    obtain ⟨_, hconv, hcell⟩ := hasRankedCutoffLimit_of_retained_sequence hq
      (μ := U) (Lcut := fun k ℓ => frozenRankedBallPathAt θ (perimeterCutoff (b k) ℓ) ℓ)
      (ξ := fun w : Ω × (ℕ → ℕ) => ξ w.1) (ζ := fun w : Ω × (ℕ → ℕ) => ζ w.1) hX hconv
      (ae_tendstoUniformlyOn_upperTilted_rankedRetainedCellPath hq hθ hL hξ hP hb)
    refine tendstoInLaw_infinite_rankedBall_of_cutoffs hq hU
      (Lcut := fun k ℓ => frozenRankedBallPathAt θ (perimeterCutoff (b k) ℓ) ℓ)
      hX hconv (fun T η hη => ?_) hcell
    obtain ⟨t, ht, ht'⟩ := exists_aeContinuousAt_ge hOrd.aePath_limit T
    exact tendsto_infinite_frozenRankedBall_error_of_sequence hq hθ hL hξ hOrd U hU ht ht'
      (fun k => perimeterCutoff (b k)) (ordinary_frozen_cutoff_sequence_error hq hb hbpos T hη)
  · intro Ar hAr P hP
    refine ⟨hfinPt Ar P hP, ?_⟩
    let : IsProbabilityMeasure P := by
      constructor
      rw [← Set.univ_prod_univ, hP _ MeasurableSet.univ _ MeasurableSet.univ,
        Measure.restrict_univ, N20.lintegral_area_univ hξ ha hlow zero_lt_one hAr]
      simp
    let (n : ℕ) : IsProbabilityMeasure (pointedBoltzmannLaw q (n + 1)) :=
      N12.pointedBoltzmannLaw_prob q (Nat.succ_pos n) (P63.partWpt_pos hq (Nat.succ_pos n))
        (lt_top_iff_ne_top.mpr (P63.partWpt_ne_top hq (Nat.succ_pos n)))
    obtain ⟨b, hbpos, hb, hconv⟩ := hcut.pointed Ar hAr P hP
    have hX := aePath_areaTilted_rankedCell_of_proposition6_6 h66 hq hθ hL hξ hP
    obtain ⟨_, hconv, hcell⟩ := hasRankedCutoffLimit_of_retained_sequence hq
      (μ := pointedBoltzmannLaw q) (Lcut := fun k ℓ w => cutHolePathAt θ (perimeterCutoff (b k) ℓ) ℓ w.map)
      (ξ := fun w : Ω × (ℕ → ℕ) => ξ w.1) (ζ := fun w : Ω × (ℕ → ℕ) => ζ w.1) hX hconv
      (ae_tendstoUniformlyOn_areaTilted_rankedRetainedCellPath hq hL hξ hP hb)
    exact tendstoInLaw_of_succ_of_aePath (aePath_rankedBall_pointed q θ 0)
      (tendstoInLaw_ranked_of_metric_cutoffs (fun n => aePath_rankedBall_pointed q θ (n + 1))
        hX hconv (fun T _ hη => tendsto_pointed_cutHole_metric_error_of_sequence hq
          (T68W.ae_cutoff_firstHalt_exploredPath q) hb (fun k => perimeterCutoff_le (hbpos k).le) T hη) hcell)

theorem exists_reciprocal_le_perimeterCutoff {b : ℝ} (hb : 0 < b) :
    ∃ k : ℕ, ∀ ℓ : ℕ, ℓ / (k + 1) ≤ perimeterCutoff b ℓ := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hb)
  refine ⟨k, fun ℓ => Nat.le_floor ?_⟩
  calc
    (↑(ℓ / (k + 1)) : ℝ) ≤ (ℓ : ℝ) / ((k + 1 : ℕ) : ℝ) := Nat.cast_div_le
    _ = (1 / ((k : ℝ) + 1)) * ℓ := by
      simp only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_mul, mul_comm]
    _ ≤ b * ℓ := mul_le_mul_of_nonneg_right (hk k le_rfl).le (Nat.cast_nonneg ℓ)

/-- The finite-depth laws along a sequence of positive cutoff fractions. -/
structure FiniteBinaryDepthSequenceLaws {Ω : Type} [MeasurableSpace Ω]
    (q : ℕ → NNReal) (c γ θ : ℝ) (ν : Measure Ω)
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) : Prop where
  ordinary : ∃ b : ℕ → ℝ, (∀ k, 0 < b k) ∧ Tendsto b atTop (𝓝 0) ∧
    ∀ k, FiniteBinaryCutoffAtLaws q c γ θ (b k) (perimeterCutoff (b k)) (boltzmannLaw q) ν id ξ ζ
  infinite : TendstoInLaw atTop (boltzmannLaw q) (rankedBallPath θ) ν (rankedCellPath q c γ θ ξ ζ) →
    ∀ (P : Measure (Ω × (ℕ → ℕ))), IsTiltedLaw (1 - θ) 1 ξ ζ ν (θ + 3 / 2) P →
      ∀ U : ℕ → Measure BMap, (∀ ℓ, 1 ≤ ℓ → IsInfiniteBoltzmann q ℓ (U ℓ)) →
        ∃ b : ℕ → ℝ, (∀ k, 0 < b k) ∧ Tendsto b atTop (𝓝 0) ∧
          ∀ k, FiniteBinaryCutoffAtLaws q c γ θ (b k) (perimeterCutoff (b k)) U P id
            (fun w => ξ w.1) (fun w => ζ w.1)
  pointed : ∀ Ar : Ω → Measure (ℕ → ℕ),
    (∀ᵐ w ∂ν, IsAreaMeasure (1 - θ) 1 (ξ w) (ζ w) (θ + 1 / 2) (Ar w)) →
      ∀ (P : Measure (Ω × (ℕ → ℕ))), IsAreaTiltedLaw 1 ν (θ + 1 / 2) Ar P →
        ∃ b : ℕ → ℝ, (∀ k, 0 < b k) ∧ Tendsto b atTop (𝓝 0) ∧
          ∀ k, FiniteBinaryCutoffAtLaws q c γ θ (b k) (perimeterCutoff (b k)) (pointedBoltzmannLaw q) P PMap.map
            (fun w => ξ w.1) (fun w => ζ w.1)

/-- Remove the ordinary depth and mass cutoffs without using either
tagged law. -/
theorem tendstoInLaw_ordinary_ranked_of_binary_sequence
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving cL ξ ζ μ)
    {b : ℕ → ℝ} (hbpos : ∀ k, 0 < b k) (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ k, FiniteBinaryCutoffAtLaws q c γ θ (b k) (perimeterCutoff (b k)) (boltzmannLaw q) μ id ξ ζ) :
    TendstoInLaw atTop (boltzmannLaw q) (rankedBallPath θ) μ (rankedCellPath q c γ θ ξ ζ) := by
  apply tendstoInLaw_ordinary_ranked_of_cutoff_sequence h66 hq hθ hL hξ hbpos hb
  intro k
  obtain ⟨_, hK⟩ := exists_reciprocal_le_perimeterCutoff (hbpos k)
  exact tendstoInLaw_ordinary_cutHoleAt_of_binary_depths hq hθ hL hξ (hbpos k)
    (perimeterCutoff (b k)) (Eventually.of_forall fun n => hK (n + 1)) (h k)

/-- Rank the finite-depth observations and remove their depth
truncation using the cutoff tail for each law. -/
theorem FiniteBinaryDepthSequenceLaws.toRetainedCutoffSequenceLaws
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {cL : Characteristics} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hL : IsKappaThetaCell θ cL) (hξ : IsCellDriving cL ξ ζ ν)
    (H : FiniteBinaryDepthSequenceLaws q c γ θ ν ξ ζ) :
    RetainedCutoffSequenceLaws q c γ θ ν ξ ζ := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨b, hbpos, hb, h⟩ := H.ordinary
    refine ⟨b, hbpos, hb, fun k => ?_⟩
    obtain ⟨_, hK⟩ := exists_reciprocal_le_perimeterCutoff (hbpos k)
    exact tendstoInLaw_ordinary_cutHoleAt_of_binary_depths hq hθ hL hξ (hbpos k)
      (perimeterCutoff (b k)) (Eventually.of_forall fun n => hK (n + 1)) (h k)
  · intro hOrd P hP U hU
    obtain ⟨b, hbpos, hb, h⟩ := H.infinite hOrd P hP U hU
    refine ⟨b, hbpos, hb, fun k => ?_⟩
    obtain ⟨_, hK⟩ := exists_reciprocal_le_perimeterCutoff (hbpos k)
    exact tendstoInLaw_infinite_frozenRankedBallAt_of_binary_depths hq hθ hL hξ hOrd hP U hU
      (hbpos k) (perimeterCutoff (b k)) (Eventually.of_forall fun n => hK (n + 1)) (h k)
  · intro Ar hAr P hP
    obtain ⟨b, hbpos, hb, h⟩ := H.pointed Ar hAr P hP
    refine ⟨b, hbpos, hb, fun k => ?_⟩
    obtain ⟨_, hK⟩ := exists_reciprocal_le_perimeterCutoff (hbpos k)
    exact tendstoInLaw_pointed_cutHoleAt_of_binary_depths hq hθ hL hξ hAr hP
      (hbpos k) (perimeterCutoff (b k)) (Eventually.of_forall fun n => hK (n + 1)) (h k)

/-- Theorem 6.8 from the joint binary observations at bounded depth
along vanishing positive cutoff sequences. -/
theorem theorem6_8_of_proposition6_6_of_finite_binary_depth_sequence_laws (h66 : Proposition6_6)
    (hdepth : ∀ (q : ℕ → NNReal) (c γ θ : ℝ), IsWeightClass q c γ θ → 1 < θ →
      ∀ cL : Characteristics, IsKappaThetaCell θ cL →
      ∀ (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞),
        IsCellDriving cL ξ ζ ν → RankedBranchLimits q c γ θ ν ξ ζ →
          FiniteBinaryDepthSequenceLaws q c γ θ ν ξ ζ) :
    Theorem6_8 :=
  theorem6_8_of_proposition6_6_of_cutoff_sequence_laws h66
    (fun q c γ θ hq hθ cL hL Ω mΩ ν ξ ζ hξ H =>
      (@hdepth q c γ θ hq hθ cL hL Ω mΩ ν ξ ζ hξ H).toRetainedCutoffSequenceLaws hq hθ hL hξ)

end GrowthFragmentationMartingales.T68R
