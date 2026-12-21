/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.RandomCutoffCoupling
public import GrowthFragmentationMartingales.Proofs.T68R.BranchActivation

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace GrowthFragmentationMartingales.T68R

/-- Bounded varying tests can be integrated against the two weakly
convergent conditional laws at a fixed history. The tests need to
converge only at typical points of the limiting law. -/
theorem tendsto_lintegral_of_sequential_tests
    {E : Type*} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    {Q : ℕ → ProbabilityMeasure E} {R : ProbabilityMeasure E}
    (hQR : Tendsto Q atTop (𝓝 R))
    {F : ℕ → E → ℝ≥0∞} {G : E → ℝ≥0∞}
    (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hbound : ∀ n z, F n z ≤ C)
    (hlim : ∀ᵐ z ∂(R : Measure E), ∀ u : ℕ → E,
      Tendsto u atTop (𝓝 z) → Tendsto (fun n => F n (u n)) atTop (𝓝 (G z))) :
    Tendsto (fun n => ∫⁻ z, F n z ∂(Q n : Measure E)) atTop (𝓝 (∫⁻ z, G z ∂(R : Measure E))) := by
  obtain ⟨U, V, hU, hV, hUlaw, hVlaw, hconv⟩ := exists_tendsto_ae_of_standardBorel hQR
  have hUV (n : ℕ) : MeasurePreserving (U n) (volume : Measure unitInterval) (Q n : Measure E) :=
    ⟨hU n, hUlaw n⟩
  have hVR : MeasurePreserving V (volume : Measure unitInterval) (R : Measure E) := ⟨hV, hVlaw⟩
  simp_rw [← (hUV _).lintegral_comp (hF _), ← hVR.lintegral_comp hG]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => C)
    (fun n => (hF n).comp (hU n)) (fun n => ae_of_all _ fun z => hbound n (U n z))
    (by simpa only [lintegral_const, measure_univ, mul_one, lt_top_iff_ne_top] using hC) ?_
  filter_upwards [hconv, hVR.quasiMeasurePreserving.ae hlim] with w hw hgood
  exact hgood (fun n => U n w) hw

/-- Conditional integration of a sequentially continuous join. The
child representations are used only at individual histories. The
outer dominated convergence theorem needs measurability of the
integrated tests. -/
theorem tendsto_lintegral_conditional_join_or_test_limit
    {W E : Type*} [MeasurableSpace W] {μ : Measure W} [IsFiniteMeasure μ]
    [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    {Q : ℕ → W → ProbabilityMeasure E} {R : W → ProbabilityMeasure E}
    {F : ℕ → W → E → ℝ≥0∞} {G : W → E → ℝ≥0∞}
    (hF : ∀ n w, Measurable (F n w)) (hG : ∀ w, Measurable (G w))
    (hGib : ∀ n, Measurable (fun w => ∫⁻ z, F n w z ∂(Q n w : Measure E)))
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hbound : ∀ n w z, F n w z ≤ C)
    (hlim : ∀ᵐ w ∂μ, (Tendsto (fun n => Q n w) atTop (𝓝 (R w)) ∧
      ∀ᵐ z ∂(R w : Measure E), ∀ u : ℕ → E, Tendsto u atTop (𝓝 z) →
        Tendsto (fun n => F n w (u n)) atTop (𝓝 (G w z))) ∨
      Tendsto (fun n => ∫⁻ z, F n w z ∂(Q n w : Measure E)) atTop
        (𝓝 (∫⁻ z, G w z ∂(R w : Measure E)))) :
    Tendsto (fun n => ∫⁻ w, ∫⁻ z, F n w z ∂(Q n w : Measure E) ∂μ) atTop
      (𝓝 (∫⁻ w, ∫⁻ z, G w z ∂(R w : Measure E) ∂μ)) := by
  refine tendsto_lintegral_of_dominated_convergence (fun _ => C) hGib
    (fun n => ae_of_all _ fun w => ?_) ?_ ?_
  · calc
      (∫⁻ z, F n w z ∂(Q n w : Measure E)) ≤ ∫⁻ _, C ∂(Q n w : Measure E) :=
        lintegral_mono (hbound n w)
      _ = C := by simp
  · rw [lintegral_const]
    exact (ENNReal.mul_lt_top hC.lt_top (measure_lt_top μ univ)).ne
  · filter_upwards [hlim] with w hw
    rcases hw with hw | hw
    · exact tendsto_lintegral_of_sequential_tests hw.1 (fun n => hF n w) (hG w)
        hC (fun n => hbound n w) hw.2
    · exact hw

/-- Conditional integration of a sequentially continuous join. The
child representations are used only at individual histories. The
outer dominated convergence theorem needs measurability of the
integrated tests. -/
theorem tendsto_lintegral_conditional_join
    {W E : Type*} [MeasurableSpace W] {μ : Measure W} [IsFiniteMeasure μ]
    [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    {Q : ℕ → W → ProbabilityMeasure E} {R : W → ProbabilityMeasure E}
    {F : ℕ → W → E → ℝ≥0∞} {G : W → E → ℝ≥0∞}
    (hF : ∀ n w, Measurable (F n w)) (hG : ∀ w, Measurable (G w))
    (hGib : ∀ n, Measurable (fun w => ∫⁻ z, F n w z ∂(Q n w : Measure E)))
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hbound : ∀ n w z, F n w z ≤ C)
    (hlim : ∀ᵐ w ∂μ, Tendsto (fun n => Q n w) atTop (𝓝 (R w)) ∧
      ∀ᵐ z ∂(R w : Measure E), ∀ u : ℕ → E, Tendsto u atTop (𝓝 z) →
        Tendsto (fun n => F n w (u n)) atTop (𝓝 (G w z))) :
    Tendsto (fun n => ∫⁻ w, ∫⁻ z, F n w z ∂(Q n w : Measure E) ∂μ) atTop
      (𝓝 (∫⁻ w, ∫⁻ z, G w z ∂(R w : Measure E) ∂μ)) :=
  tendsto_lintegral_conditional_join_or_test_limit hF hG hGib hC hbound
    (hlim.mono fun _ hw => Or.inl hw)

/-- The diagonal child laws may be integrated independently at the
perimeter and integer cutoff specified by each history. The
continuity test is for their joint reassembled observation. -/
theorem tendsto_lintegral_sibling_join_at_random_cutoff
    {W E : Type*} [MeasurableSpace W] {μ : Measure W} [IsFiniteMeasure μ]
    [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    (Q : ℕ → ℕ → ProbabilityMeasure E) (R : ℝ → ProbabilityMeasure E)
    {admissible : Set ℝ}
    (hQ : ∀ (u v : ℕ → ℕ) {b : ℝ}, b ∈ admissible → Tendsto u atTop atTop →
      Tendsto (fun n => (v n : ℝ) / u n) atTop (𝓝 b) →
      Tendsto (fun n => Q (u n) (v n)) atTop (𝓝 (R b)))
    {p : Bool → ℕ → W → ℕ} {k : ℕ → W → ℕ} {c : Bool → W → ℝ}
    (hp : ∀ i n, Measurable (p i n)) (hk : ∀ n, Measurable (k n))
    (hpar : ∀ i, ∀ᵐ w ∂μ, c i w ∈ admissible ∧ Tendsto (fun n => p i n w) atTop atTop ∧
      Tendsto (fun n => (k n w : ℝ) / p i n w) atTop (𝓝 (c i w)))
    {F : ℕ → W × (E × E) → ℝ≥0∞} {G : W × (E × E) → ℝ≥0∞}
    (hF : ∀ n, Measurable (F n)) (hG : ∀ w, Measurable (fun z => G (w, z)))
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hbound : ∀ n z, F n z ≤ C) :
    let Q' (n : ℕ) (w : W) := (Q (p false n w) (k n w)).prod (Q (p true n w) (k n w))
    let R' (w : W) := (R (c false w)).prod (R (c true w))
    (∀ᵐ w ∂μ, ∀ᵐ z ∂(R' w : Measure (E × E)), ∀ u : ℕ → E × E,
      Tendsto u atTop (𝓝 z) → Tendsto (fun n => F n (w, u n)) atTop (𝓝 (G (w, z)))) →
    Tendsto (fun n => ∫⁻ w, ∫⁻ z, F n (w, z) ∂(Q' n w : Measure (E × E)) ∂μ) atTop
      (𝓝 (∫⁻ w, ∫⁻ z, G (w, z) ∂(R' w : Measure (E × E)) ∂μ)) := by
  intro Q' R' hjoin
  have hF' (n : ℕ) (w : W) : Measurable (fun z => F n (w, z)) :=
    (hF n).comp (measurable_const.prodMk measurable_id)
  have hGib (n : ℕ) : Measurable (fun w => ∫⁻ z, F n (w, z) ∂(Q' n w : Measure (E × E))) := by
    let obs (w : W × (ℕ × ℕ × ℕ)) :=
      ∫⁻ z, F n (w.1, z) ∂(((Q w.2.1 w.2.2.2).prod (Q w.2.2.1 w.2.2.2)) : Measure (E × E))
    have hObs : Measurable obs := by
      apply measurable_from_prod_countable_left
      intro v
      exact Measurable.lintegral_prod_right' (ν := (((Q v.1 v.2.2).prod (Q v.2.1 v.2.2)) : Measure (E × E))) (hF n)
    exact hObs.comp
      (measurable_id.prodMk ((hp false n).prodMk ((hp true n).prodMk (hk n))))
  apply tendsto_lintegral_conditional_join hF' hG hGib hC (fun n w z => hbound n (w, z))
  have hK (i : Bool) := ae_tendsto_restartLaw_at_random_cutoff Q R hQ (hpar i)
  filter_upwards [hK false, hK true, hjoin] with w h₀ h₁ hw
  exact ⟨ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (h₀.prodMk_nhds h₁), hw⟩

end GrowthFragmentationMartingales.T68R
