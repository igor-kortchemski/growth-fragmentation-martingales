/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryDepthZero
public import GrowthFragmentationMartingales.Proofs.Proposition6_6

/-!
State the pointed moving-cutoff law on the same coordinates as the
ordinary induction. A common countable exceptional set allows the
integer floor cutoffs to be chosen along a sequence tending to zero.
Remove the depth and perimeter cutoffs under the area tilt.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68P

open T68 T68R

/-- The area-weighted counterpart of the ordinary moving-cutoff law,
tested on the same finite-depth readout after forgetting the point. -/
@[expose] def PointedMovingBinaryDepthLaw
    (q : ℕ → NNReal) (c γ θ b : ℝ) (D : ℕ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure (Ω × (ℕ → ℕ)))
    (Y : Ω → Ulam → Path) (L : Ω → Ulam → ℝ≥0∞) : Prop :=
  ∀ p K : ℕ → ℕ, (∀ n, 0 < p n) → Tendsto p atTop atTop →
    Tendsto (fun n => (K n : ℝ) / p n) atTop (𝓝 b) →
    TendstoInLaw atTop (fun n => pointedBoltzmannLaw q (p n))
      (fun n m t (a : cutoffAddresses D) => retainedLabelPathAt θ (K n) (p n) m.map t a.val)
      P (fun w t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ Y L b w.1 t a.val)

/-- The singly pointed restart kernel in its own perimeter units. -/
@[expose] noncomputable def pointedBinaryDepthObservationLaw
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (D p K : ℕ) : ProbabilityMeasure (CadlagPath (cutoffAddresses D → ℝ) × Unit) := by
  have hp : 0 < max p 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right ..)
  let : IsProbabilityMeasure (pointedBoltzmannLaw q (max p 1)) :=
    N12.pointedBoltzmannLaw_prob q hp (P63.partWpt_pos hq hp) (P63.partWpt_ne_top hq hp).lt_top
  exact jointLaw (pointedBoltzmannLaw q (max p 1))
    (fun m t (a : cutoffAddresses D) => retainedLabelPathAt θ K (max p 1) m.map t a.val)
    (fun _ => ())

/-- The moving pointed law supplies the weak kernel hypothesis along
each diverging sequence of child perimeters and inherited cutoffs. -/
theorem tendsto_pointedBinaryDepthObservationLaw
    {q : ℕ → NNReal} {c γ θ b : ℝ} (hq : IsWeightClass q c γ θ) {D : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure (Ω × (ℕ → ℕ))} [IsProbabilityMeasure P]
    {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    (h : PointedMovingBinaryDepthLaw q c γ θ b D P Y L)
    {p K : ℕ → ℕ} (hInf : Tendsto p atTop atTop)
    (hK : Tendsto (fun n => (K n : ℝ) / p n) atTop (𝓝 b)) :
    Tendsto (fun n => pointedBinaryDepthObservationLaw hq D (p n) (K n)) atTop
      (𝓝 (jointLaw P
        (fun w t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ Y L b w.1 t a.val)
        (fun _ => ()))) := by
  let r (n : ℕ) := max (p n) 1
  have hr (n : ℕ) : 0 < r n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right ..)
  have he : p =ᶠ[atTop] r := (hInf.eventually_ge_atTop 1).mono fun n hn => (max_eq_left hn).symm
  have hK' : Tendsto (fun n => (K n : ℝ) / r n) atTop (𝓝 b) :=
    hK.congr' (he.mono fun n hn => by change ((K n : ℝ) / p n) = _ / r n; rw [hn])
  let (n : ℕ) : IsProbabilityMeasure (pointedBoltzmannLaw q (r n)) :=
    N12.pointedBoltzmannLaw_prob q (hr n) (P63.partWpt_pos hq (hr n)) (P63.partWpt_ne_top hq (hr n)).lt_top
  exact (h r K hr (hInf.congr' he) hK').tendsto_jointLaw

/-- At the final ranking step the moving-cutoff hypotheses specialize
to integer floor cutoffs and then the known cutoff estimates apply. -/
theorem tendstoInLaw_pointed_ranked_of_moving_binary
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving cL Y L μ)
    {Ar : Ω → Measure (ℕ → ℕ)}
    (hAr : ∀ᵐ w ∂μ, IsAreaMeasure (1 - θ) 1 (Y w) (L w) (θ + 1 / 2) (Ar w))
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsAreaTiltedLaw 1 μ (θ + 1 / 2) Ar P)
    {B : Set ℝ} (hB : B.Countable)
    (hD : ∀ D, ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ B → PointedMovingBinaryDepthLaw q c γ θ b D P Y L) :
    TendstoInLaw atTop (pointedBoltzmannLaw q) (fun ℓ w => rankedBallPath θ ℓ w.map)
      P (fun w => rankedCellPath q c γ θ Y L w.1) := by
  have hh : 1 / 2 < θ := by linarith
  obtain ⟨cl, hcl, ha, hl⟩ := P52.exists_admissible_kappaTheta_cell ⟨hh, hq.2.2.2.2.1.le⟩
  have he := P66.kappaThetaCell_unique hh hL hcl
  rw [← he] at ha hl
  let : IsProbabilityMeasure P := by
    constructor
    rw [← Set.univ_prod_univ, hP _ MeasurableSet.univ _ MeasurableSet.univ,
      Measure.restrict_univ, N20.lintegral_area_univ hξ ha hl zero_lt_one hAr]
    simp
  let (n : ℕ) : IsProbabilityMeasure (pointedBoltzmannLaw q (n + 1)) :=
    N12.pointedBoltzmannLaw_prob q (Nat.succ_pos n) (P63.partWpt_pos hq (Nat.succ_pos n))
      (P63.partWpt_ne_top hq (Nat.succ_pos n)).lt_top
  obtain ⟨b, hb, hlim⟩ := exists_cutoffSequence_avoiding hB
  have hcut (k : ℕ) : TendstoInLaw atTop (fun n => pointedBoltzmannLaw q (n + 1))
      (fun n w => cutHolePathAt θ (perimeterCutoff (b k) (n + 1)) (n + 1) w.map)
      P (fun w => scaledRetainedCellPathAt q c γ θ Y L (b k) w.1) := by
    obtain ⟨_, hK⟩ := exists_reciprocal_le_perimeterCutoff (hb k).1.1
    apply tendstoInLaw_pointed_cutHoleAt_of_binary_depths hq hθ hL hξ hAr hP
      (hb k).1.1 (perimeterCutoff (b k)) (Eventually.of_forall fun n => hK (n + 1))
    apply finiteBinaryCutoffAtLaws_intro
    intro D
    exact hD D (b k) (hb k).1 (hb k).2 _ _ (fun n => Nat.succ_pos n)
      (tendsto_add_atTop_nat 1)
      (tendsto_normalized_cutoff_thresholds (p := fun n => n + 1)
        (fun n => Nat.succ_pos n) (tendsto_add_atTop_nat 1) (hb k).1.1).1
  have hX := aePath_areaTilted_rankedCell_of_proposition6_6 proposition6_6_proof hq hθ hL hξ hP
  obtain ⟨_, hcut, hcell⟩ := hasRankedCutoffLimit_of_retained_sequence hq
    (μ := pointedBoltzmannLaw q)
    (Lcut := fun k ℓ w => cutHolePathAt θ (perimeterCutoff (b k) ℓ) ℓ w.map)
    (ξ := fun w : Ω × (ℕ → ℕ) => Y w.1) (ζ := fun w : Ω × (ℕ → ℕ) => L w.1) hX hcut
    (ae_tendstoUniformlyOn_areaTilted_rankedRetainedCellPath hq hL hξ hP hlim)
  exact tendstoInLaw_of_succ_of_aePath (aePath_rankedBall_pointed q θ 0)
    (tendstoInLaw_ranked_of_metric_cutoffs (fun n => aePath_rankedBall_pointed q θ (n + 1))
      hX hcut (fun T _ hη => tendsto_pointed_cutHole_metric_error_of_sequence hq
        (T68W.ae_cutoff_firstHalt_exploredPath q) hlim (fun k => perimeterCutoff_le (hb k).1.1.le) T hη) hcell)

end GrowthFragmentationMartingales.T68P
