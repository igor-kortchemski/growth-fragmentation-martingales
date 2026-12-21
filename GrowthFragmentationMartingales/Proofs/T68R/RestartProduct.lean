/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace GrowthFragmentationMartingales.T68R

/-- A finite family of conditionally independent restart laws can be appended
to a coupled prefix. Each filling is sampled at its own integer half-perimeter,
possibly determined by the entire prefix. The convergence of the restart
kernels at infinity is used along these random half-perimeters. -/
theorem tendsto_integral_restartProduct {Ω A E I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [Fintype I]
    [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ℕ → Ω → A} {Z : Ω → A} (hX : ∀ n, Measurable (X n))
    (hXZ : ∀ᵐ w ∂μ, Tendsto (fun n => X n w) atTop (𝓝 (Z w)))
    {p : ℕ → Ω → I → ℕ} (hp : ∀ n, Measurable (p n))
    (hpInf : ∀ᵐ w ∂μ, ∀ i, Tendsto (fun n => p n w i) atTop atTop)
    (Q : I → ℕ → ProbabilityMeasure E) (R : I → ProbabilityMeasure E)
    (hQ : ∀ i, Tendsto (Q i) atTop (𝓝 (R i))) (Φ : (A × (I → E)) →ᵇ ℝ) :
    Tendsto (fun n => ∫ w, ∫ v, Φ v ∂(((diracProba (X n w)).prod
      (ProbabilityMeasure.pi fun i => Q i (p n w i))) : Measure (A × (I → E))) ∂μ) atTop
      (𝓝 (∫ w, ∫ v, Φ v ∂(((diracProba (Z w)).prod (ProbabilityMeasure.pi R)) :
        Measure (A × (I → E))) ∂μ)) := by
  let eval (a : A) (m : I → ProbabilityMeasure E) :=
    ∫ v, Φ v ∂(((diracProba a).prod (ProbabilityMeasure.pi m)) : Measure (A × (I → E)))
  have he : Continuous (fun z : A × (I → ProbabilityMeasure E) => eval z.1 z.2) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction Φ).comp
      (ProbabilityMeasure.continuous_prod.comp
        ((continuous_diracProba.comp continuous_fst).prodMk
          (ProbabilityMeasure.continuous_pi.comp continuous_snd)))
  have hme : Measurable (fun z : A × (I → ℕ) => eval z.1 (fun i => Q i (z.2 i))) := by
    apply measurable_from_prod_countable_left
    intro k
    change Measurable (fun x => eval x (fun i => Q i (k i)))
    exact (he.comp (continuous_id.prodMk (continuous_const (y := fun i => Q i (k i))))).measurable
  change Tendsto (fun n => ∫ w, eval (X n w) (fun i => Q i (p n w i)) ∂μ) atTop
    (𝓝 (∫ w, eval (Z w) R ∂μ))
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖Φ‖)
  · intro n
    exact (hme.comp ((hX n).prodMk (hp n))).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply Eventually.of_forall
    intro w
    let P := (diracProba (X n w)).prod (ProbabilityMeasure.pi fun i => Q i (p n w i))
    have H := norm_integral_le_of_norm_le_const (μ := (P : Measure (A × (I → E))))
      (Eventually.of_forall fun v => Φ.norm_coe_le_norm v)
    simpa [P, eval, measureReal_def] using H
  · filter_upwards [hXZ, hpInf] with w hx hperim
    have hw : Tendsto (fun n i => Q i (p n w i)) atTop (𝓝 R) :=
      tendsto_pi_nhds.mpr fun i => (hQ i).comp (hperim i)
    have hew : Tendsto (fun z : A × (I → ProbabilityMeasure E) => eval z.1 z.2)
        (𝓝 (Z w, R)) (𝓝 (eval (Z w) R)) := he.continuousAt
    change Tendsto ((fun z : A × (I → ProbabilityMeasure E) => eval z.1 z.2) ∘
      (fun n => (X n w, fun i => Q i (p n w i)))) atTop (𝓝 (eval (Z w) R))
    exact hew.comp (hx.prodMk_nhds hw)

/-- Independent seeds realize a conditional product of restart kernels
at the integer perimeters selected by the current prefix. -/
theorem lintegral_random_restartProduct
    {W E I : Type*} [Fintype I] [MeasurableSpace W] [MeasurableSpace E]
    {V : I → Type*} [∀ i, MeasurableSpace (V i)]
    (μ : Measure W) [SigmaFinite μ] (σ : ∀ i, Measure (V i)) [∀ i, IsProbabilityMeasure (σ i)]
    (p : W → I → ℕ) (hp : Measurable p)
    (Q : I → ℕ → Measure E) [∀ i k, IsProbabilityMeasure (Q i k)]
    (X : ∀ i, ℕ → V i → E)
    (hX : ∀ i k, MeasurePreserving (X i k) (σ i) (Q i k))
    (Φ : (W × (I → E)) → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ w, Φ (w.1, fun i => X i (p w.1 i) (w.2 i)) ∂(μ.prod (Measure.pi σ)) =
      ∫⁻ a, ∫⁻ y, Φ (a, y) ∂Measure.pi (fun i => Q i (p a i)) ∂μ := by
  have hm (i : I) : Measurable (fun z : ℕ × V i => X i z.1 z.2) :=
    measurable_from_prod_countable_right (fun k => (hX i k).measurable)
  have he : Measurable (fun w : W × ((i : I) → V i) =>
      (w.1, fun i => X i (p w.1 i) (w.2 i))) :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun i => (hm i).comp
      (((measurable_pi_apply i).comp (hp.comp measurable_fst)).prodMk
        ((measurable_pi_apply i).comp measurable_snd)))
  have hmf : Measurable (fun w : W × ((i : I) → V i) =>
      Φ (w.1, fun i => X i (p w.1 i) (w.2 i))) := hΦ.comp he
  rw [lintegral_prod _ hmf.aemeasurable]
  refine lintegral_congr fun a => ?_
  have hmap := measurePreserving_pi σ (fun i => Q i (p a i)) (fun i => hX i (p a i))
  have hΦa : Measurable (fun y : I → E => Φ (a, y)) :=
    hΦ.comp (measurable_const.prodMk (measurable_id : Measurable (id : (I → E) → (I → E))))
  exact hmap.lintegral_comp hΦa

/-- A coupled extension converges almost surely when every restart is
sampled from an independent seed at a diverging random perimeter. -/
theorem ae_tendsto_random_restartProduct
    {W A E I : Type*} [Fintype I] [MeasurableSpace W] [TopologicalSpace A] [TopologicalSpace E]
    {V : I → Type*} [∀ i, MeasurableSpace (V i)]
    (μ : Measure W) [IsProbabilityMeasure μ]
    (σ : ∀ i, Measure (V i)) [∀ i, IsProbabilityMeasure (σ i)]
    {P : ℕ → W → A} {P' : W → A}
    (hP : ∀ᵐ w ∂μ, Tendsto (fun n => P n w) atTop (𝓝 (P' w)))
    (p : ℕ → W → I → ℕ)
    (hp : ∀ᵐ w ∂μ, ∀ i, Tendsto (fun n => p n w i) atTop atTop)
    (X : ∀ i, ℕ → V i → E) (Z : ∀ i, V i → E)
    (hX : ∀ i, ∀ᵐ v ∂σ i, Tendsto (fun k => X i k v) atTop (𝓝 (Z i v))) :
    ∀ᵐ w ∂μ.prod (Measure.pi σ),
      Tendsto (fun n => (P n w.1, fun i => X i (p n w.1 i) (w.2 i))) atTop
        (𝓝 (P' w.1, fun i => Z i (w.2 i))) := by
  have hπ : ∀ᵐ v ∂Measure.pi σ, ∀ i, Tendsto (fun k => X i k (v i)) atTop (𝓝 (Z i (v i))) :=
    ae_all_iff.mpr (fun i => Measure.tendsto_eval_ae_ae (i := i) (hX i))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hP, Measure.quasiMeasurePreserving_fst.ae hp,
    Measure.quasiMeasurePreserving_snd.ae hπ] with w hw hpw hseed
  exact hw.prodMk_nhds (tendsto_pi_nhds.mpr fun i => (hseed i).comp (hpw i))

/-- Inactive slots carry a fixed value. For a finite restart level the
activity decisions need only agree eventually, and the perimeter has to
diverge only in the limiting active slots. -/
theorem ae_tendsto_masked_restartProduct
    {W A E I : Type*} [Fintype I] [MeasurableSpace W] [TopologicalSpace A] [TopologicalSpace E]
    {V : I → Type*} [∀ i, MeasurableSpace (V i)]
    (μ : Measure W) [IsProbabilityMeasure μ]
    (σ : ∀ i, Measure (V i)) [∀ i, IsProbabilityMeasure (σ i)]
    {P : ℕ → W → A} {P' : W → A}
    (hP : ∀ᵐ w ∂μ, Tendsto (fun n => P n w) atTop (𝓝 (P' w)))
    (p : ℕ → W → I → ℕ) (active : ℕ → W → I → Bool) (active' : W → I → Bool)
    (hp : ∀ᵐ w ∂μ, ∀ i, active' w i = true →
      Tendsto (fun n => p n w i) atTop atTop)
    (ha : ∀ᵐ w ∂μ, ∀ i, ∀ᶠ n in atTop, active n w i = active' w i)
    (X : ∀ i, ℕ → V i → E) (Z : ∀ i, V i → E) (z : I → E)
    (hX : ∀ i, ∀ᵐ v ∂σ i, Tendsto (fun k => X i k v) atTop (𝓝 (Z i v))) :
    ∀ᵐ w ∂μ.prod (Measure.pi σ),
      Tendsto (fun n => (P n w.1, fun i => if active n w.1 i then X i (p n w.1 i) (w.2 i) else z i))
        atTop (𝓝 (P' w.1, fun i => if active' w.1 i then Z i (w.2 i) else z i)) := by
  have hπ : ∀ᵐ v ∂Measure.pi σ, ∀ i, Tendsto (fun k => X i k (v i)) atTop (𝓝 (Z i (v i))) :=
    ae_all_iff.mpr (fun i => Measure.tendsto_eval_ae_ae (i := i) (hX i))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hP, Measure.quasiMeasurePreserving_fst.ae hp,
    Measure.quasiMeasurePreserving_fst.ae ha, Measure.quasiMeasurePreserving_snd.ae hπ] with
    w hw hpw haw hseed
  refine hw.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
  cases he : active' w.1 i
  · simp only [Bool.false_eq_true, ite_false]
    exact tendsto_const_nhds.congr' ((haw i).mono fun n hn => by simp [hn, he])
  · simp only [ite_true]
    exact ((hseed i).comp (hpw i he)).congr' ((haw i).mono fun n hn => by simp [hn, he])

end GrowthFragmentationMartingales.T68R
