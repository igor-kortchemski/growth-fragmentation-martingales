/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.RestartProduct
public import PlanarMapsGrowthFragmentations.Paths.LawRepresentation

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace GrowthFragmentationMartingales.T68R

/-- Average a measurable family of probability laws over the parent
history. The family can keep the current parent observation as a
Dirac coordinate. -/
noncomputable def mixRestartLaw {W E : Type*} [MeasurableSpace W] [MeasurableSpace E]
    (μ : Measure W) [IsProbabilityMeasure μ] (Q : W → ProbabilityMeasure E)
    (hQ : Measurable (fun w => (Q w : Measure E))) : ProbabilityMeasure E :=
  ⟨μ.bind (fun w => (Q w : Measure E)), isProbabilityMeasure_bind hQ.aemeasurable
    (ae_of_all _ fun w => (Q w).prop)⟩

/-- Conditional weak convergence almost surely along the coupled
histories implies weak convergence of the sampled observation laws. -/
theorem tendsto_mixRestartLaw
    {W E : Type*} [MeasurableSpace W] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure W) [IsProbabilityMeasure μ]
    {Q : ℕ → W → ProbabilityMeasure E} {R : W → ProbabilityMeasure E}
    (hQ : ∀ n, Measurable (fun w => (Q n w : Measure E)))
    (hR : Measurable (fun w => (R w : Measure E)))
    (h : ∀ᵐ w ∂μ, Tendsto (fun n => Q n w) atTop (𝓝 (R w))) :
    Tendsto (fun n => mixRestartLaw μ (Q n) (hQ n)) atTop (𝓝 (mixRestartLaw μ R hR)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]
  intro f
  let F (z : E) : ℝ≥0∞ := (f z : ℝ≥0∞)
  have hF : Measurable F := f.continuous.measurable.coe_nnreal_ennreal
  change Tendsto (fun n => ∫⁻ z, F z ∂μ.bind (fun w => (Q n w : Measure E))) atTop
    (𝓝 (∫⁻ z, F z ∂μ.bind (fun w => (R w : Measure E))))
  simp_rw [Measure.lintegral_bind (hQ _).aemeasurable hF.aemeasurable, Measure.lintegral_bind hR.aemeasurable hF.aemeasurable]
  let C := nndist f 0
  refine tendsto_lintegral_of_dominated_convergence (fun _ => (C : ℝ≥0∞))
    (fun n => (Measure.measurable_lintegral hF).comp (hQ n)) (fun n => ae_of_all _ fun w => ?_) (by simp) ?_
  · calc
      (∫⁻ z, F z ∂(Q n w : Measure E)) ≤ ∫⁻ _, (C : ℝ≥0∞) ∂(Q n w : Measure E) :=
        lintegral_mono fun z => ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound f z)
      _ = _ := by simp
  · exact h.mono fun w hw => ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hw f

/-- The diagonal formulation of deterministic restart convergence
applies pointwise to the perimeters and inherited cutoffs selected
by a random history. No independence of the selected sizes is needed. -/
theorem ae_tendsto_restartLaw_at_random_cutoff
    {W E : Type*} [MeasurableSpace W] {μ : Measure W} [TopologicalSpace E]
    {p k : ℕ → W → ℕ} {c : W → ℝ}
    (Q : ℕ → ℕ → E) (R : ℝ → E) {admissible : Set ℝ}
    (hQ : ∀ (u v : ℕ → ℕ) {b : ℝ}, b ∈ admissible → Tendsto u atTop atTop →
      Tendsto (fun n => (v n : ℝ) / u n) atTop (𝓝 b) →
      Tendsto (fun n => Q (u n) (v n)) atTop (𝓝 (R b)))
    (hpar : ∀ᵐ w ∂μ, c w ∈ admissible ∧ Tendsto (fun n => p n w) atTop atTop ∧
      Tendsto (fun n => (k n w : ℝ) / p n w) atTop (𝓝 (c w))) :
    ∀ᵐ w ∂μ, Tendsto (fun n => Q (p n w) (k n w)) atTop (𝓝 (R (c w))) :=
  hpar.mono fun w hw => hQ (fun n => p n w) (fun n => k n w) hw.1 hw.2.1 hw.2.2

/-- Represent the averaged conditional laws on one space, with the
entire joint observation in each marginal. -/
theorem exists_coupled_mixed_restart_observations
    {W E : Type*} [MeasurableSpace W] [TopologicalSpace E]
    [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    (μ : Measure W) [IsProbabilityMeasure μ]
    {Q : ℕ → W → ProbabilityMeasure E} {R : W → ProbabilityMeasure E}
    (hQ : ∀ n, Measurable (fun w => (Q n w : Measure E)))
    (hR : Measurable (fun w => (R w : Measure E)))
    (h : ∀ᵐ w ∂μ, Tendsto (fun n => Q n w) atTop (𝓝 (R w))) :
    ∃ (U : ℕ → unitInterval → E) (V : unitInterval → E),
      (∀ n, MeasurePreserving (U n) (volume : Measure unitInterval)
        (μ.bind fun w => (Q n w : Measure E))) ∧
      MeasurePreserving V (volume : Measure unitInterval) (μ.bind fun w => (R w : Measure E)) ∧
      ∀ᵐ u ∂(volume : Measure unitInterval), Tendsto (fun n => U n u) atTop (𝓝 (V u)) := by
  obtain ⟨U, V, hU, hV, hUlaw, hVlaw, hlim⟩ :=
    exists_tendsto_ae_of_standardBorel (tendsto_mixRestartLaw μ hQ hR h)
  exact ⟨U, V, fun n => ⟨hU n, hUlaw n⟩, ⟨hV, hVlaw⟩, hlim⟩

/-- The conditional law of the parent observation and the two
independent children at fixed values of their history. -/
noncomputable def siblingObservationLaw {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (a : A) (q₀ q₁ : ProbabilityMeasure E) : ProbabilityMeasure (A × E × E) :=
  (diracProba a).prod (q₀.prod q₁)

private theorem measurable_siblingObservationLaw
    {W A E : Type*} [MeasurableSpace W] [MeasurableSpace A] [MeasurableSpace E]
    {a : W → A} (ha : Measurable a) {q₀ q₁ : W → ProbabilityMeasure E}
    (h₀ : Measurable q₀) (h₁ : Measurable q₁) :
    Measurable (fun w => (siblingObservationLaw (a w) (q₀ w) (q₁ w) : Measure (A × E × E))) := by
  have hd : Measurable (fun w => diracProba (a w)) :=
    (Measure.measurable_dirac.comp ha).subtype_mk
  have hp : Measurable (fun w => (q₀ w).prod (q₁ w)) :=
    (ProbabilityMeasure.measurable_fun_prod.comp (h₀.prodMk h₁)).subtype_mk
  exact ProbabilityMeasure.measurable_fun_prod.comp (hd.prodMk hp)

/-- With a common coupled prefix, convergence in the deterministic
restart kernels at every diverging perimeter and converging inherited
cutoff gives one new common representation of the parent and both
children. The two child marginals at each history are sampled
independently. -/
theorem exists_coupled_siblings_at_random_cutoff
    {W A E : Type*} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
    [TopologicalSpace A] [TopologicalSpace.MetrizableSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [StandardBorelSpace A]
    [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    {P : ℕ → W → A} {P' : W → A} (hP : ∀ n, Measurable (P n)) (hP' : Measurable P')
    (hlim : ∀ᵐ w ∂μ, Tendsto (fun n => P n w) atTop (𝓝 (P' w)))
    (Q : ℕ → ℕ → ProbabilityMeasure E) (R : ℝ → ProbabilityMeasure E) {admissible : Set ℝ}
    (hQ : ∀ (u v : ℕ → ℕ) {b : ℝ}, b ∈ admissible → Tendsto u atTop atTop →
      Tendsto (fun n => (v n : ℝ) / u n) atTop (𝓝 b) →
      Tendsto (fun n => Q (u n) (v n)) atTop (𝓝 (R b)))
    {p : Bool → ℕ → W → ℕ} {k : ℕ → W → ℕ} {c : Bool → W → ℝ}
    (hp : ∀ i n, Measurable (p i n)) (hk : ∀ n, Measurable (k n))
    (hR : ∀ i, Measurable (fun w => R (c i w)))
    (hpar : ∀ i, ∀ᵐ w ∂μ, c i w ∈ admissible ∧ Tendsto (fun n => p i n w) atTop atTop ∧
      Tendsto (fun n => (k n w : ℝ) / p i n w) atTop (𝓝 (c i w))) :
    let Q' (n : ℕ) (w : W) := siblingObservationLaw (P n w)
      (Q (p false n w) (k n w)) (Q (p true n w) (k n w))
    let R' (w : W) := siblingObservationLaw (P' w) (R (c false w)) (R (c true w))
    ∃ (U : ℕ → unitInterval → A × E × E) (V : unitInterval → A × E × E),
      (∀ n, MeasurePreserving (U n) (volume : Measure unitInterval)
        (μ.bind fun w => (Q' n w : Measure (A × E × E)))) ∧
      MeasurePreserving V (volume : Measure unitInterval) (μ.bind fun w => (R' w : Measure (A × E × E))) ∧
      ∀ᵐ u ∂(volume : Measure unitInterval), Tendsto (fun n => U n u) atTop (𝓝 (V u)) := by
  intro Q' R'
  have hK (i : Bool) (n : ℕ) : Measurable (fun w => Q (p i n w) (k n w)) :=
    (measurable_of_countable (fun z : ℕ × ℕ => Q z.1 z.2)).comp ((hp i n).prodMk (hk n))
  have hQ' (n : ℕ) : Measurable (fun w => (Q' n w : Measure (A × E × E))) :=
    measurable_siblingObservationLaw (hP n) (hK false n) (hK true n)
  have hR' : Measurable (fun w => (R' w : Measure (A × E × E))) :=
    measurable_siblingObservationLaw hP' (hR false) (hR true)
  apply exists_coupled_mixed_restart_observations μ hQ' hR'
  have he (i : Bool) := ae_tendsto_restartLaw_at_random_cutoff Q R hQ (hpar i)
  filter_upwards [hlim, he false, he true] with w hw h₀ h₁
  exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((continuous_diracProba.continuousAt.tendsto.comp hw).prodMk_nhds
      (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (h₀.prodMk_nhds h₁)))

/-- A seeded restart pair has exactly the averaged conditional
law at the selected countable code, jointly with the parent
observation. This identity tests the entire sampled rows. -/
theorem measurePreserving_restart_pair_of_countable_codes
    {W C A E V : Type*} [MeasurableSpace W] [MeasurableSpace C] [Countable C]
    [MeasurableSingletonClass C] [MeasurableSpace A] [MeasurableSpace E] [MeasurableSpace V]
    {μ : Measure W} [IsProbabilityMeasure μ] {σ : Measure V} [IsProbabilityMeasure σ]
    {P : W → A} (hP : Measurable P) {code : W → C} (hcode : Measurable code)
    (Q : Bool → C → ProbabilityMeasure E) (X : Bool → C → V → E)
    (hX : ∀ i c, MeasurePreserving (X i c) σ (Q i c : Measure E)) :
    MeasurePreserving
      (fun z : W × V × V => (P z.1, X false (code z.1) z.2.1, X true (code z.1) z.2.2))
      (μ.prod (σ.prod σ))
      (μ.bind fun w => (siblingObservationLaw (P w) (Q false (code w)) (Q true (code w)) :
        Measure (A × E × E))) := by
  let K (w : W) := siblingObservationLaw (P w) (Q false (code w)) (Q true (code w))
  let F (z : W × V × V) := (P z.1, X false (code z.1) z.2.1, X true (code z.1) z.2.2)
  have hK : Measurable (fun w => (K w : Measure (A × E × E))) :=
    measurable_siblingObservationLaw hP ((measurable_of_countable (Q false)).comp hcode)
      ((measurable_of_countable (Q true)).comp hcode)
  have hXm (i : Bool) : Measurable (fun z : C × V => X i z.1 z.2) :=
    measurable_from_prod_countable_right (fun k => (hX i k).measurable)
  have hF : Measurable F := (hP.comp measurable_fst).prodMk
    (((hXm false).comp ((hcode.comp measurable_fst).prodMk measurable_snd.fst)).prodMk
      ((hXm true).comp ((hcode.comp measurable_fst).prodMk measurable_snd.snd)))
  refine ⟨hF, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [Measure.lintegral_bind hK.aemeasurable hf.aemeasurable, lintegral_map hf hF]
  rw [lintegral_prod (fun z => f (F z)) (hf.comp hF).aemeasurable]
  apply lintegral_congr
  intro w
  let q₀ := (Q false (code w) : Measure E)
  let q₁ := (Q true (code w) : Measure E)
  let f₀ (z : E × E) := f (P w, z)
  have hf₀ : Measurable f₀ := hf.comp (measurable_const.prodMk measurable_id)
  have H := (hX false (code w)).prod (hX true (code w))
  change (∫⁻ v, f₀ (Prod.map (X false (code w)) (X true (code w)) v) ∂(σ.prod σ)) =
    ∫⁻ z, f z ∂((Measure.dirac (P w)).prod (q₀.prod q₁))
  rw [H.lintegral_comp hf₀, lintegral_prod f hf.aemeasurable]
  symm
  exact lintegral_dirac' _ (Measurable.lintegral_prod_right' hf)

end GrowthFragmentationMartingales.T68R
