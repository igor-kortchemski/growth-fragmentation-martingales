/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.ConditionalMapJoin
public import GrowthFragmentationMartingales.Proofs.T68R.ConditionalCellJoin
public import GrowthFragmentationMartingales.Proofs.T68R.CanonicalDepth

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Topology BoundedContinuousFunction Classical

namespace GrowthFragmentationMartingales.T68R

/-- The probability-law observation space at one binary depth. -/
abbrev BinaryDepthObservation (D : ℕ) := CadlagPath (cutoffAddresses D → ℝ) × Unit

/-- The matched parent trajectories and the two conditional-test
identities needed at a subsequence of ordinary map laws. -/
structure OrdinaryParentMatch
    {W : Type*} [MeasurableSpace W] (μ : Measure W) (θ : ℝ) (D : ℕ)
    (Q : ℕ → ℕ → ProbabilityMeasure (BinaryDepthObservation D))
    (R : ℝ → ProbabilityMeasure (BinaryDepthObservation D))
    (S : Set ℝ)
    (laws : ℕ → ProbabilityMeasure (BinaryDepthObservation (D + 1)))
    (law : ProbabilityMeasure (BinaryDepthObservation (D + 1))) where
  perimeter : Bool → ℕ → W → ℕ
  cutoff : ℕ → W → ℕ
  fraction : Bool → W → ℝ
  parent : ℕ → W → StoppedRestartParent
  limitParent : W → StoppedRestartParent
  fallback : ℕ → W → CadlagPath (cutoffAddresses (D + 1) → ℝ)
  certified : ℕ → Set W
  measurable_perimeter : ∀ i n, Measurable (perimeter i n)
  measurable_cutoff : ∀ n, Measurable (cutoff n)
  measurable_parent : ∀ n, Measurable (parent n)
  measurable_fallback : ∀ n, Measurable (fallback n)
  measurableSet_certified : ∀ n, MeasurableSet (certified n)
  active_match : ∀ᵐ w ∂μ, (limitParent w).1 = true →
    Tendsto (fun n => parent n w) atTop (𝓝 (limitParent w)) ∧ ∀ᶠ n in atTop, w ∈ certified n
  inactive_match : ∀ᵐ w ∂μ, (limitParent w).1 = false →
    (∀ᶠ n in atTop, w ∉ certified n) ∧ Tendsto (fun n => fallback n w) atTop
      (𝓝 (joinedRestartPath θ D (limitParent w, ⟨0, IsCadlag.const⟩, ⟨0, IsCadlag.const⟩)))
  active_regular : ∀ᵐ w ∂μ, (limitParent w).1 = true →
    (∀ i, fraction i w ∈ S ∧ Tendsto (fun n => perimeter i n w) atTop atTop ∧
      Tendsto (fun n => (cutoff n w : ℝ) / perimeter i n w) atTop (𝓝 (fraction i w))) ∧
    0 < (limitParent w).2.1 ∧ (∀ i, 0 < (limitParent w).2.2.1 i) ∧
    (∃ b > (0 : ℝ),
      (∀ t < (limitParent w).2.1, b ≤ (limitParent w).2.2.2 t) ∧
      (∀ t ≥ (limitParent w).2.1, (limitParent w).2.2.2 t = 0) ∧
      (∀ᶠ n in atTop, ∀ t < (parent n w).2.1, b ≤ (parent n w).2.2.2 t) ∧
      (∀ᶠ n in atTop, (parent n w).2.2.2 (parent n w).2.1 = 0)) ∧
    (∀ᵐ z ∂((R (fraction false w) : Measure (BinaryDepthObservation D)).prod
      (R (fraction true w) : Measure (BinaryDepthObservation D))),
      ∀ (i j : cutoffAddresses D) t, (limitParent w).2.1 < t →
        drop (fun r => fromBirthPath (limitParent w).2.1
          (restartAgePath θ D (limitParent w, z.1.1, z.2.1) false) r i) t = 0 ∨
        drop (fun r => fromBirthPath (limitParent w).2.1
          (restartAgePath θ D (limitParent w, z.1.1, z.2.1) true) r j) t = 0)
  map_test : ∀ n (f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞), Measurable f →
    (∫⁻ z, f z.1 ∂(laws n : Measure (BinaryDepthObservation (D + 1)))) =
    ∫⁻ w, ∫⁻ z : BinaryDepthObservation D × BinaryDepthObservation D,
      (if w ∈ certified n then f (joinedRestartPath θ D (parent n w, z.1.1, z.2.1)) else f (fallback n w))
      ∂((Q (perimeter false n w) (cutoff n w) : Measure (BinaryDepthObservation D)).prod
        (Q (perimeter true n w) (cutoff n w) : Measure (BinaryDepthObservation D))) ∂μ
  cell_test : ∀ (f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞), Measurable f →
    (∫⁻ z, f z.1 ∂(law : Measure (BinaryDepthObservation (D + 1)))) =
    ∫⁻ w, ∫⁻ z : BinaryDepthObservation D × BinaryDepthObservation D,
      f (joinedRestartPath θ D (limitParent w, z.1.1, z.2.1))
      ∂((R (fraction false w) : Measure (BinaryDepthObservation D)).prod
        (R (fraction true w) : Measure (BinaryDepthObservation D))) ∂μ

/-- The successor weak limit under a matched parent coupling follows by
applying the diagonal child laws at each active history. -/
theorem OrdinaryParentMatch.tendsto
    {W : Type*} [MeasurableSpace W] {μ : Measure W} [IsFiniteMeasure μ] {θ : ℝ} {D : ℕ}
    {Q : ℕ → ℕ → ProbabilityMeasure (BinaryDepthObservation D)}
    {R : ℝ → ProbabilityMeasure (BinaryDepthObservation D)} {S : Set ℝ}
    {laws : ℕ → ProbabilityMeasure (BinaryDepthObservation (D + 1))}
    {law : ProbabilityMeasure (BinaryDepthObservation (D + 1))}
    (h : OrdinaryParentMatch μ θ D Q R S laws law)
    (hQ : ∀ (u v : ℕ → ℕ) {b : ℝ}, b ∈ S → Tendsto u atTop atTop →
      Tendsto (fun n => (v n : ℝ) / u n) atTop (𝓝 b) →
      Tendsto (fun n => Q (u n) (v n)) atTop (𝓝 (R b))) :
    Tendsto laws atTop (𝓝 law) := by
  apply ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
  intro f
  let F (z : CadlagPath (cutoffAddresses (D + 1) → ℝ)) : ℝ≥0∞ := (f (z, ()) : ℝ≥0∞)
  have hF : Continuous F :=
    ENNReal.continuous_coe.comp (f.continuous.comp (continuous_id.prodMk continuous_const))
  have hB (z : CadlagPath (cutoffAddresses (D + 1) → ℝ)) : F z ≤ (nndist f 0 : ℝ≥0∞) := by
    exact ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound f (z, ()))
  have he (z : BinaryDepthObservation (D + 1)) : (f z : ℝ≥0∞) = F z.1 := by cases z.2; rfl
  simp only [he]
  simp_rw [h.map_test _ F hF.measurable, h.cell_test F hF.measurable]
  exact tendsto_lintegral_joinedRestartPath θ D Q R hQ h.measurable_perimeter
    h.measurable_cutoff h.measurable_parent h.measurable_fallback h.measurableSet_certified
    h.active_match F hF ENNReal.coe_ne_top hB h.inactive_match h.active_regular

/-- Existence of matched parent histories on a further subsequence
for each diverging perimeter and moving integer cutoff. -/
@[expose] def OrdinaryMovingParentMatches
    {q : ℕ → NNReal} {c γ θ b : ℝ} (hq : IsWeightClass q c γ θ) (D : ℕ)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → Ulam → Path) (L : Ω → Ulam → ℝ≥0∞) (S : Set ℝ) : Prop :=
    let Q := ordinaryBinaryDepthObservationLaw hq D
    let R (a : ℝ) := jointLaw μ
      (fun w t (i : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ Y L a w t i.val)
      (fun _ => ())
    let H := jointLaw μ
      (fun w t (i : cutoffAddresses (D + 1)) => scaledCellBinaryReadoutAt q c γ θ Y L b w t i.val)
      (fun _ => ())
    ∀ p K : ℕ → ℕ, (∀ n, 0 < p n) → Tendsto p atTop atTop →
      Tendsto (fun n => (K n : ℝ) / p n) atTop (𝓝 b) →
      ∀ j : ℕ → ℕ, StrictMono j →
      ∃ (k : ℕ → ℕ) (_ : StrictMono k) (W : Type) (mW : MeasurableSpace W)
        (ρ : @Measure W mW) (_ : IsProbabilityMeasure ρ),
        Nonempty (OrdinaryParentMatch ρ θ D Q R S
          (fun n => ordinaryBinaryDepthObservationLaw hq (D + 1) (p (j (k n))) (K (j (k n)))) H)

/-- A matched parent subsequence for every subsequence gives the
moving-cutoff successor. The lower-depth law is invoked at each
deterministic continuation sequence supplied by the realized parent. -/
theorem ordinaryMovingBinaryDepthLaw_succ_of_parent_matches
    {q : ℕ → NNReal} {c γ θ b : ℝ} (hq : IsWeightClass q c γ θ) {D : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    {S : Set ℝ} (hD : ∀ a ∈ S, OrdinaryMovingBinaryDepthLaw q c γ θ a D μ Y L)
    (hZ : AEPath μ (fun w t (a : cutoffAddresses (D + 1)) =>
      scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val))
    (hmatch : OrdinaryMovingParentMatches (b := b) hq D μ Y L S) :
    OrdinaryMovingBinaryDepthLaw q c γ θ b (D + 1) μ Y L := by
  intro p K hp hpInf hK
  let H := jointLaw μ
    (fun w t (i : cutoffAddresses (D + 1)) => scaledCellBinaryReadoutAt q c γ θ Y L b w t i.val)
    (fun _ => ())
  let Z (w : Ω) (t : ℝ≥0) (a : cutoffAddresses (D + 1)) :=
    scaledCellBinaryReadoutAt q c γ θ Y L b w t a.val
  let A (n : ℕ) (u : BMap) (t : ℝ≥0) (a : cutoffAddresses (D + 1)) :=
    retainedLabelPathAt θ (K n) (p n) u t a.val
  have hA (n : ℕ) : AEPath (boltzmannLaw q (p n)) (A n) :=
    aePath_retainedLabelPathAt_finite
      ((P64.ae_finiteDart_perimeter_boltzmannLaw q (p n)).mono fun u hu => by
        let : Finite u.Dart := hu.1
        exact ⟨P63.finite_hasFiniteApproximants u, hu.2⟩) θ (K n) _
  let (n : ℕ) : IsProbabilityMeasure (boltzmannLaw q (p n)) :=
    P64.isProbabilityMeasure_boltzmannLaw hq (hp n)
  apply TendstoInLawJoint.tendstoInLaw (M := Unit)
  apply (tendstoInLawJoint_iff_tendsto hA (fun _ => aemeasurable_const) hZ aemeasurable_const).mpr
  change Tendsto (fun n => jointLaw (boltzmannLaw q (p n)) (A n) (fun _ => ())) atTop (𝓝 H)
  have he (n : ℕ) : jointLaw (boltzmannLaw q (p n)) (A n) (fun _ => ()) =
      ordinaryBinaryDepthObservationLaw hq (D + 1) (p n) (K n) := by
    unfold ordinaryBinaryDepthObservationLaw
    simp only [max_eq_left (show 1 ≤ p n from hp n)]
    rfl
  simp only [he]
  apply tendsto_of_subseq_tendsto
  intro j hj
  obtain ⟨φ, _, hφ⟩ := strictMono_subseq_of_tendsto_atTop hj
  obtain ⟨k, _, W, mW, ρ, hρ, ⟨C⟩⟩ := hmatch p K hp hpInf hK (j ∘ φ) hφ
  let : MeasurableSpace W := mW
  let : IsProbabilityMeasure ρ := hρ
  exact ⟨φ ∘ k, C.tendsto (fun u v a ha hu hv =>
    tendsto_ordinaryBinaryDepthObservationLaw hq (hD a ha) hu hv)⟩

/-- The ordinary ranked clause follows once the canonical parent
matches are available at each depth outside a countable set. -/
theorem tendstoInLaw_ordinary_ranked_of_canonical_parent_matches
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {cL : Characteristics} {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) (hL : IsKappaThetaCell θ cL) (hξ : IsCellDriving cL Y L μ) :
    let ν := μ.map (N6.drivingArray hξ)
    let X (v : N6.DrivingArray) u := T68.canonicalPath (v u)
    let K (v : N6.DrivingArray) u := (v u).2
    letI : IsProbabilityMeasure ν := ((isCellDriving_canonical_array hξ).isDriver []).isProbabilityMeasure
    (∀ D (B : Set ℝ), B.Countable →
      ∃ C : Set ℝ, C.Countable ∧ ∀ b ∈ Ioo (0 : ℝ) 1, b ∉ C →
        AEPath ν (fun w t (i : cutoffAddresses (D + 1)) =>
          scaledCellBinaryReadoutAt q c γ θ X K b w t i.val) ∧
        OrdinaryMovingParentMatches (b := b) hq D ν X K (Ioo (0 : ℝ) 1 \ B)) →
    TendstoInLaw atTop (boltzmannLaw q) (rankedBallPath θ) μ (rankedCellPath q c γ θ Y L) := by
  intro ν X K hmatch
  let : IsProbabilityMeasure ν := ((isCellDriving_canonical_array hξ).isDriver []).isProbabilityMeasure
  refine tendstoInLaw_ordinary_ranked_of_canonical_diagonal_successor h66 hq hθ hL hξ ?_
  intro D B hB hD
  obtain ⟨C, hC, hc⟩ := hmatch D B hB
  refine ⟨C, hC, fun b hb hn => ?_⟩
  obtain ⟨hZ, h⟩ := hc b hb hn
  exact ordinaryMovingBinaryDepthLaw_succ_of_parent_matches hq (fun a ha => hD a ha.1 ha.2) hZ h

end GrowthFragmentationMartingales.T68R
