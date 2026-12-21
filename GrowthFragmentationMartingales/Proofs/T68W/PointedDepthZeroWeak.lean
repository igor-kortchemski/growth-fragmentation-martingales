/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.PointedDepthZeroMatches
public import GrowthFragmentationMartingales.Proofs.T68W.PointedMovingRows
public import GrowthFragmentationMartingales.Proofs.T68W.PointedCellTests

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical Topology BoundedContinuousFunction

namespace GrowthFragmentationMartingales.T68W

open T68R

/-- Sequential weak convergence of the ordinary continuation can be
integrated pointwise on the handoff event. The fallback runs in the
original path space and can use the same parent coupling. -/
theorem tendsto_lintegral_conditional_handoff_or_fallback
    {W : Type} [MeasurableSpace W] {μ : Measure W} [IsFiniteMeasure μ]
    (θ : ℝ) (D : ℕ)
    (Q : ℕ → ℕ → ProbabilityMeasure (BinaryDepthObservation D))
    (R : ℝ → ProbabilityMeasure (BinaryDepthObservation D)) {S : Set ℝ}
    (hQ : ∀ (u v : ℕ → ℕ) {b : ℝ}, b ∈ S → Tendsto u atTop atTop →
      Tendsto (fun n => (v n : ℝ) / u n) atTop (𝓝 b) →
      Tendsto (fun n => Q (u n) (v n)) atTop (𝓝 (R b)))
    {p k : ℕ → W → ℕ} {a : W → ℝ} (hp : ∀ n, Measurable (p n)) (hk : ∀ n, Measurable (k n))
    {P : ℕ → W → HandoffParent} {V : W → HandoffParent} (hP : ∀ n, Measurable (P n))
    {X : ℕ → W → CadlagPath (cutoffAddresses D → ℝ)} {Y : W → CadlagPath (cutoffAddresses D → ℝ)}
    (hX : ∀ n, Measurable (X n)) {A : ℕ → Set W} {B : Set W} (hA : ∀ n, MeasurableSet (A n))
    (hact : ∀ᵐ w ∂μ, w ∈ B → (∀ᶠ n in atTop, w ∈ A n) ∧ a w ∈ S ∧
      Tendsto (fun n => p n w) atTop atTop ∧ Tendsto (fun n => (k n w : ℝ) / p n w) atTop (𝓝 (a w)) ∧
      Tendsto (fun n => P n w) atTop (𝓝 (V w)) ∧ 0 < (V w).1 ∧ 0 < (V w).2.1 ∧
      ∃ b > (0 : ℝ), (∀ t < (V w).1, b ≤ (V w).2.2 t) ∧ (∀ t ≥ (V w).1, (V w).2.2 t = 0) ∧
        (∀ᶠ n in atTop, ∀ t < (P n w).1, b ≤ (P n w).2.2 t) ∧
        (∀ᶠ n in atTop, (P n w).2.2 (P n w).1 = 0))
    (hinact : ∀ᵐ w ∂μ, w ∉ B → (∀ᶠ n in atTop, w ∉ A n) ∧
      Tendsto (fun n => X n w) atTop (𝓝 (Y w)))
    {f : CadlagPath (cutoffAddresses D → ℝ) → ℝ≥0∞}
    (hf : Continuous f) {c : ℝ≥0∞} (hc : c ≠ ⊤) (hfC : ∀ z, f z ≤ c) :
    Tendsto (fun n => ∫⁻ w, ∫⁻ z,
        (if w ∈ A n then f (joinedHandoffPath θ D (P n w, z.1)) else f (X n w))
        ∂(Q (p n w) (k n w) : Measure (BinaryDepthObservation D)) ∂μ)
      atTop (𝓝 (∫⁻ w, ∫⁻ z,
        (if w ∈ B then f (joinedHandoffPath θ D (V w, z.1)) else f (Y w))
        ∂(R (a w) : Measure (BinaryDepthObservation D)) ∂μ)) := by
  let E := BinaryDepthObservation D
  let F (n : ℕ) (w : W) (z : E) :=
    if w ∈ A n then f (joinedHandoffPath θ D (P n w, z.1)) else f (X n w)
  let G (w : W) (z : E) :=
    if w ∈ B then f (joinedHandoffPath θ D (V w, z.1)) else f (Y w)
  have hF (n : ℕ) : Measurable (fun z : W × E => F n z.1 z.2) :=
    (hf.measurable.comp ((measurable_joinedHandoffPath θ D).comp
      (((hP n).comp measurable_fst).prodMk measurable_snd.fst))).ite
        (measurable_fst (hA n)) ((hf.measurable.comp (hX n)).comp measurable_fst)
  have hG (w : W) : Measurable (G w) :=
    (hf.measurable.comp ((measurable_joinedHandoffPath θ D).comp
      (measurable_const.prodMk measurable_fst))).ite
      (show MeasurableSet {z : E | w ∈ B} from MeasurableSet.const _) measurable_const
  have hObs (n : ℕ) : Measurable (fun w => ∫⁻ z, F n w z ∂(Q (p n w) (k n w) : Measure E)) := by
    let obs (w : W × (ℕ × ℕ)) := ∫⁻ z, F n w.1 z ∂(Q w.2.1 w.2.2 : Measure E)
    have ho : Measurable obs := by
      apply measurable_from_prod_countable_left
      intro v
      exact Measurable.lintegral_prod_right' (ν := (Q v.1 v.2 : Measure E)) (hF n)
    exact ho.comp (measurable_id.prodMk ((hp n).prodMk (hk n)))
  have hb (n : ℕ) (w : W) (z : E) : F n w z ≤ c := by unfold F; split <;> apply hfC
  apply tendsto_lintegral_conditional_join_or_test_limit (F := F) (G := G)
    (fun n _ => (hF n).comp (measurable_const.prodMk measurable_id)) hG hObs hc hb
  filter_upwards [hact,hinact] with w hw hw'
  by_cases h : w ∈ B
  · obtain ⟨hcode,hr,hp',hk',hP',hs,hm,b,hb',ht,ht',hn,hn'⟩ := hw h
    refine Or.inl ⟨hQ _ _ hr hp' hk',ae_of_all _ fun z u hu => ?_⟩
    simp only [G, h, ite_true]
    apply (hf.continuousAt.tendsto.comp
      (tendsto_joinedHandoffPath θ D hP' hs hm hb' ht ht' hn hn'
        (continuous_fst.continuousAt.tendsto.comp hu))).congr'
    exact hcode.mono fun n hn => (ite_eq_left hn).symm
  · obtain ⟨hcode,hconv⟩ := hw' h
    right
    simp only [G,h,ite_false,lintegral_const,measure_univ,mul_one]
    apply (hf.continuousAt.tendsto.comp hconv).congr'
    filter_upwards [hcode] with n hn
    change f (X n w) = ∫⁻ z, F n w z ∂(Q (p n w) (k n w) : Measure E)
    simp only [F,hn,ite_false,lintegral_const,measure_univ,mul_one]

/-- The actual ordinary restart kernels converge outside one
countable exceptional set. This uses the ordinary theorem from
Proposition 6.6 and the regularity of its Borel cell readout. -/
theorem exists_countable_unitRestart_limits_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL : Characteristics} (hL : IsKappaThetaCell θ cL)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {Y : Ω → Ulam → Path} {L : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving cL Y L μ) :
    let M := μ.map (N6.drivingArray hξ)
    letI : IsProbabilityMeasure M := by
      let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
      infer_instance
    let speed := (2 * cq c θ / aq q γ).toNNReal
    ∃ B : Set ℝ, B.Countable ∧ ∀ b ∈ Ioo (0 : ℝ) 1 \ B,
      (∀ᵐ A ∂M, RawUnitGood (1 - θ) b A) ∧
        ∀ D (p K : ℕ → ℕ), Tendsto p atTop atTop →
        Tendsto (fun n => (K n : ℝ) / p n) atTop (𝓝 b) →
        Tendsto (fun n => ordinaryBinaryDepthObservationLaw hq D (p n) (K n)) atTop
          (𝓝 (unitRestartObservationLaw θ speed D M b)) := by
  intro M speed
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.map (N6.drivingArray hξ)))
  obtain ⟨B,hB,hlim⟩ := exists_countable_ordinary_restart_depth_laws_of_proposition6_6 h66 hq hθ hL hξ
  obtain ⟨C,hC,hreg⟩ := exists_countable_badCutoffs_rawUnitGood (1 - θ) M
    (ae_ordinary_rawUnit_components h66 hq hθ hL hξ)
  refine ⟨B ∪ C,hB.union hC,fun b hb => ?_⟩
  have hgood := hreg b hb.1.1 (fun hn => hb.2 (Or.inr hn))
  refine ⟨hgood,fun D p K hp hcut => ?_⟩
  have hs : 0 ≤ 2 * cq c θ / aq q γ := by
    have := P66.cq_pos hq
    unfold aq
    positivity
  rw [unitRestartObservationLaw_eq_cell_jointLaw hξ θ speed D b hgood]
  simpa only [scaledCellBinaryReadoutAt,Real.toNNReal_mul hs,Real.toNNReal_coe,speed] using
    tendsto_ordinaryBinaryDepthObservationLaw hq (hlim D b hb.1 (fun hn => hb.2 (Or.inl hn))) hp hcut

/-- The measured parent data and integrated test identities for a
depth-zero observation, with the same-address branch selected by its
history and the inactive branch using the actual root path. -/
structure PointedDepthZeroParentMatch
    {W : Type} [MeasurableSpace W] (μ : Measure W) (θ : ℝ)
    (Q : ℕ → ℕ → ProbabilityMeasure (BinaryDepthObservation 0))
    (R : ℝ → ProbabilityMeasure (BinaryDepthObservation 0)) (S : Set ℝ)
    (laws : ℕ → ProbabilityMeasure (BinaryDepthObservation 0))
    (law : ProbabilityMeasure (BinaryDepthObservation 0)) where
  perimeter : ℕ → W → ℕ
  cutoff : ℕ → W → ℕ
  fraction : W → ℝ
  parent : ℕ → W → HandoffParent
  limitParent : W → HandoffParent
  fallback : ℕ → W → CadlagPath (cutoffAddresses 0 → ℝ)
  limitFallback : W → CadlagPath (cutoffAddresses 0 → ℝ)
  selected : ℕ → Set W
  selectedLimit : Set W
  measurable_perimeter : ∀ n, Measurable (perimeter n)
  measurable_cutoff : ∀ n, Measurable (cutoff n)
  measurable_parent : ∀ n, Measurable (parent n)
  measurable_fallback : ∀ n, Measurable (fallback n)
  measurableSet_selected : ∀ n, MeasurableSet (selected n)
  active_match : ∀ᵐ w ∂μ, w ∈ selectedLimit →
    (∀ᶠ n in atTop, w ∈ selected n) ∧ fraction w ∈ S ∧
    Tendsto (fun n => perimeter n w) atTop atTop ∧
    Tendsto (fun n => (cutoff n w : ℝ) / perimeter n w) atTop (𝓝 (fraction w)) ∧
    Tendsto (fun n => parent n w) atTop (𝓝 (limitParent w)) ∧
    0 < (limitParent w).1 ∧ 0 < (limitParent w).2.1 ∧
    ∃ b > (0 : ℝ),
      (∀ s < (limitParent w).1, b ≤ (limitParent w).2.2 s) ∧
      (∀ s ≥ (limitParent w).1, (limitParent w).2.2 s = 0) ∧
      (∀ᶠ n in atTop, ∀ s < (parent n w).1, b ≤ (parent n w).2.2 s) ∧
      (∀ᶠ n in atTop, (parent n w).2.2 (parent n w).1 = 0)
  inactive_match : ∀ᵐ w ∂μ, w ∉ selectedLimit →
    (∀ᶠ n in atTop, w ∉ selected n) ∧ Tendsto (fun n => fallback n w) atTop (𝓝 (limitFallback w))
  map_test : ∀ n (F : CadlagPath (cutoffAddresses 0 → ℝ) → ℝ≥0∞), Measurable F →
    (∫⁻ z, F z.1 ∂(laws n : Measure (BinaryDepthObservation 0))) =
      ∫⁻ w, ∫⁻ z : BinaryDepthObservation 0,
        (if w ∈ selected n then F (joinedHandoffPath θ 0 (parent n w, z.1)) else F (fallback n w))
        ∂(Q (perimeter n w) (cutoff n w) : Measure _) ∂μ
  cell_test : ∀ (F : CadlagPath (cutoffAddresses 0 → ℝ) → ℝ≥0∞), Measurable F →
    (∫⁻ z, F z.1 ∂(law : Measure (BinaryDepthObservation 0))) =
      ∫⁻ w, ∫⁻ z : BinaryDepthObservation 0,
        (if w ∈ selectedLimit then F (joinedHandoffPath θ 0 (limitParent w, z.1)) else F (limitFallback w))
        ∂(R (fraction w) : Measure _) ∂μ

/-- Bounded continuous tests of the selected depth-zero row give weak
convergence in the binary observation space. -/
theorem PointedDepthZeroParentMatch.tendsto
    {W : Type} [MeasurableSpace W] {μ : Measure W} [IsFiniteMeasure μ] {θ : ℝ}
    {Q : ℕ → ℕ → ProbabilityMeasure (BinaryDepthObservation 0)}
    {R : ℝ → ProbabilityMeasure (BinaryDepthObservation 0)} {S : Set ℝ}
    {laws : ℕ → ProbabilityMeasure (BinaryDepthObservation 0)}
    {law : ProbabilityMeasure (BinaryDepthObservation 0)}
    (h : PointedDepthZeroParentMatch μ θ Q R S laws law)
    (hQ : ∀ (u v : ℕ → ℕ) {b : ℝ}, b ∈ S → Tendsto u atTop atTop →
      Tendsto (fun n => (v n : ℝ) / u n) atTop (𝓝 b) →
      Tendsto (fun n => Q (u n) (v n)) atTop (𝓝 (R b))) :
    Tendsto laws atTop (𝓝 law) := by
  apply ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
  intro f
  let F (z : CadlagPath (cutoffAddresses 0 → ℝ)) : ℝ≥0∞ := (f (z, ()) : ℝ≥0∞)
  have hF : Continuous F :=
    ENNReal.continuous_coe.comp (f.continuous.comp (continuous_id.prodMk continuous_const))
  have hB (z : CadlagPath (cutoffAddresses 0 → ℝ)) : F z ≤ (nndist f 0 : ℝ≥0∞) := by
    exact ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound f (z, ()))
  have he (z : BinaryDepthObservation 0) : (f z : ℝ≥0∞) = F z.1 := by cases z.2; rfl
  simp only [he]
  simp_rw [h.map_test _ F hF.measurable,h.cell_test F hF.measurable]
  exact tendsto_lintegral_conditional_handoff_or_fallback θ 0 Q R hQ
    h.measurable_perimeter h.measurable_cutoff h.measurable_parent h.measurable_fallback
    h.measurableSet_selected h.active_match h.inactive_match hF ENNReal.coe_ne_top hB

end GrowthFragmentationMartingales.T68W
