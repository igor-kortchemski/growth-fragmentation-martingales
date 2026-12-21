/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.RestartProduct
public import PlanarMapsGrowthFragmentations.Paths.LawRepresentation

public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

/-- Adjoin a finite independent row of sampled fillings. The perimeter
used in each slot is read from the revealed prefix. -/
@[expose] def appendRestartRow {A E I : Type*} {V : I → Type*}
    (p : A → I → ℕ) (X : ∀ i, ℕ → V i → E) (w : A × ((i : I) → V i)) : A × (I → E) :=
  (w.1, fun i => X i (p w.1 i) (w.2 i))

theorem measurable_appendRestartRow {A E I : Type*} [MeasurableSpace A] [MeasurableSpace E]
    {V : I → Type*} [∀ i, MeasurableSpace (V i)] {p : A → I → ℕ} (hp : Measurable p)
    {X : ∀ i, ℕ → V i → E} (hX : ∀ i k, Measurable (X i k)) :
    Measurable (appendRestartRow p X) := by
  refine measurable_fst.prodMk (measurable_pi_iff.mpr fun i => ?_)
  have hXi : Measurable (fun z : ℕ × V i => X i z.1 z.2) :=
    measurable_from_prod_countable_right (fun k => hX i k)
  exact hXi.comp
    ((((measurable_pi_apply i).comp hp).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

/-- The restarted extension has the law of the actual prefix and the
actual row of fillings if their observed rectangles have the conditional
product probabilities. This allows the actual fillings to be read from
the same ambient sample as the prefix. -/
theorem measurePreserving_appendRestartRow
    {W A E I : Type*} [Fintype I] [MeasurableSpace W] [MeasurableSpace A] [MeasurableSpace E]
    {V : I → Type*} [∀ i, MeasurableSpace (V i)]
    (μ : Measure W) [IsProbabilityMeasure μ] (σ : ∀ i, Measure (V i)) [∀ i, IsProbabilityMeasure (σ i)]
    {H : W → A} (hH : Measurable H) {Y : W → I → E} (hY : Measurable Y)
    {p : A → I → ℕ} (hp : Measurable p) (Q : I → ℕ → Measure E)
    [∀ i k, IsProbabilityMeasure (Q i k)] (X : ∀ i, ℕ → V i → E)
    (hX : ∀ i k, MeasurePreserving (X i k) (σ i) (Q i k))
    (hcond : ∀ S T, MeasurableSet S → MeasurableSet T →
      μ {w | H w ∈ S ∧ Y w ∈ T} =
        ∫⁻ a in S, Measure.pi (fun i => Q i (p a i)) T ∂(μ.map H)) :
    MeasurePreserving (appendRestartRow p X) ((μ.map H).prod (Measure.pi σ))
      (μ.map (fun w => (H w, Y w))) := by
  let : IsProbabilityMeasure (μ.map H) := (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).mpr inferInstance
  have hm := measurable_appendRestartRow hp (fun i k => (hX i k).measurable)
  let : IsProbabilityMeasure (((μ.map H).prod (Measure.pi σ)).map (appendRestartRow p X)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ⟨hm, Measure.ext_prod fun {S T} hs ht => ?_⟩
  let R := S ×ˢ T
  have hr : MeasurableSet R := hs.prod ht
  change (((μ.map H).prod (Measure.pi σ)).map (appendRestartRow p X)) R =
    (μ.map (fun w => (H w, Y w))) R
  rw [Measure.map_apply (hH.prodMk hY) hr]
  change (((μ.map H).prod (Measure.pi σ)).map (appendRestartRow p X)) R =
    μ {w | H w ∈ S ∧ Y w ∈ T}
  rw [hcond S T hs ht]
  let Φ := R.indicator (fun _ => (1 : ℝ≥0∞))
  have hΦ : Measurable Φ := measurable_const.indicator hr
  rw [← lintegral_indicator_one hr]
  change ∫⁻ v, Φ v ∂_ = _
  rw [lintegral_map' hΦ.aemeasurable hm.aemeasurable]
  change (∫⁻ w : A × ((i : I) → V i), Φ (w.1, fun i => X i (p w.1 i) (w.2 i)) ∂_) = _
  rw [lintegral_random_restartProduct (μ.map H) σ p hp Q X hX Φ hΦ]
  rw [← lintegral_indicator hs]
  apply lintegral_congr
  intro a
  by_cases ha : a ∈ S
  · rw [indicator_of_mem ha, ← lintegral_indicator_one ht]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ T <;> simp [Φ, R, ha, hy]
  · rw [indicator_of_notMem ha]
    have he : ∀ y : I → E, Φ (a, y) = 0 := by
      intro y
      simp [Φ, R, ha]
    simp_rw [he, lintegral_zero]

/-- A common probability space realizing every law and the limiting
law, with almost-sure convergence of the observations. -/
@[expose] def SequentialLawCoupling {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    (μ : ℕ → Measure A) (ν : Measure A) : Prop :=
  ∃ (W : Type) (_mW : MeasurableSpace W) (ρ : Measure W), IsProbabilityMeasure ρ ∧
    ∃ (Y : ℕ → W → A) (Z : W → A),
      (∀ n, MeasurePreserving (Y n) ρ (μ n)) ∧ MeasurePreserving Z ρ ν ∧
      ∀ᵐ w ∂ρ, Tendsto (fun n => Y n w) atTop (𝓝 (Z w))

/-- Extend a coupled observation by one row of restarts with a
conditional product law. The continuity condition is applied only
along the coupled prefix and at the seeds used for the row. -/
theorem SequentialLawCoupling.of_restartRow
    {W W' A E B : Type*} {I : Type} [Fintype I] [MeasurableSpace W] [MeasurableSpace W']
    [TopologicalSpace A] [MeasurableSpace A] [MeasurableSpace E]
    [TopologicalSpace B] [MeasurableSpace B]
    {V : I → Type} [∀ i, MeasurableSpace (V i)]
    (μ : ℕ → Measure W) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure W') [IsProbabilityMeasure ν]
    (σ : ∀ i, Measure (V i)) [∀ i, IsProbabilityMeasure (σ i)]
    {H : ℕ → W → A} (hH : ∀ n, Measurable (H n)) {H' : W' → A} (hH' : Measurable H')
    (hprefix : SequentialLawCoupling (fun n => (μ n).map (H n)) (ν.map H'))
    {Y : ℕ → W → I → E} (hY : ∀ n, Measurable (Y n))
    {Z : W' → I → E} (hZ : Measurable Z)
    {p : ℕ → A → I → ℕ} (hp : ∀ n, Measurable (p n))
    {p' : A → I → ℕ} (hp' : Measurable p')
    (Q : ℕ → I → ℕ → Measure E) [∀ n i k, IsProbabilityMeasure (Q n i k)]
    (R : I → ℕ → Measure E) [∀ i k, IsProbabilityMeasure (R i k)]
    (X : ℕ → ∀ i, ℕ → V i → E) (X' : ∀ i, ℕ → V i → E)
    (hX : ∀ n i k, MeasurePreserving (X n i k) (σ i) (Q n i k))
    (hX' : ∀ i k, MeasurePreserving (X' i k) (σ i) (R i k))
    (hcond : ∀ n S T, MeasurableSet S → MeasurableSet T →
      μ n {w | H n w ∈ S ∧ Y n w ∈ T} =
        ∫⁻ a in S, Measure.pi (fun i => Q n i (p n a i)) T ∂((μ n).map (H n)))
    (hcond' : ∀ S T, MeasurableSet S → MeasurableSet T →
      ν {w | H' w ∈ S ∧ Z w ∈ T} =
        ∫⁻ a in S, Measure.pi (fun i => R i (p' a i)) T ∂(ν.map H'))
    {G : ℕ → A × (I → E) → B} (hG : ∀ n, Measurable (G n))
    {G' : A × (I → E) → B} (hG' : Measurable G')
    (hstep : ∀ᵐ seed ∂Measure.pi σ, ∀ {a : ℕ → A} {a' : A},
      Tendsto a atTop (𝓝 a') →
      Tendsto (fun n => G n (appendRestartRow (p n) (X n) (a n, seed))) atTop
        (𝓝 (G' (appendRestartRow p' X' (a', seed))))) :
    SequentialLawCoupling (fun n => (μ n).map (fun w => G n (H n w, Y n w)))
      (ν.map (fun w => G' (H' w, Z w))) := by
  obtain ⟨O, mO, ρ, hρ, P, P', hP, hP', hlim⟩ := hprefix
  let : MeasurableSpace O := mO
  let : IsProbabilityMeasure ρ := hρ
  let S := (i : I) → V i
  let ρprod : Measure (O × S) := ρ.prod (Measure.pi σ)
  let Aₙ (n : ℕ) (w : O × S) := G n (appendRestartRow (p n) (X n) (P n w.1, w.2))
  let A' (w : O × S) := G' (appendRestartRow p' X' (P' w.1, w.2))
  refine ⟨O × S, inferInstance, ρprod, inferInstance, Aₙ, A', ?_, ?_, ?_⟩
  · intro n
    have H₁ := (hP n).prod (MeasurePreserving.id (Measure.pi σ))
    have H₂ := measurePreserving_appendRestartRow (μ n) σ (hH n) (hY n) (hp n)
      (Q n) (X n) (hX n) (hcond n)
    let e : W → A × (I → E) := fun w => (H n w, Y n w)
    have H₃ : MeasurePreserving (G n) ((μ n).map e) ((μ n).map (G n ∘ e)) :=
      ⟨hG n, Measure.map_map (hG n) ((hH n).prodMk (hY n))⟩
    exact H₃.comp (H₂.comp H₁)
  · have H₁ := hP'.prod (MeasurePreserving.id (Measure.pi σ))
    have H₂ := measurePreserving_appendRestartRow ν σ hH' hZ hp' R X' hX' hcond'
    let e : W' → A × (I → E) := fun w => (H' w, Z w)
    have H₃ : MeasurePreserving G' (ν.map e) (ν.map (G' ∘ e)) :=
      ⟨hG', Measure.map_map hG' (hH'.prodMk hZ)⟩
    exact H₃.comp (H₂.comp H₁)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hlim,
      Measure.quasiMeasurePreserving_snd.ae hstep] with w hw hs
    exact hs hw

/-- Iterate the conditional restart row along the actual observations
of successive generations, with a coupled initial observation. Each
next observation is a deterministic function of the actual current
history and its actual row of fillings. -/
theorem sequentialLawCoupling_restartDepth
    {W W' A E : Type*} {I : Type} [Fintype I] [MeasurableSpace W] [MeasurableSpace W']
    [TopologicalSpace A] [MeasurableSpace A] [MeasurableSpace E]
    {V : I → Type} [∀ i, MeasurableSpace (V i)]
    (μ : ℕ → Measure W) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure W') [IsProbabilityMeasure ν]
    (σ : ∀ i, Measure (V i)) [∀ i, IsProbabilityMeasure (σ i)]
    {H : ℕ → ℕ → W → A} (hH : ∀ D n, Measurable (H D n))
    {H' : ℕ → W' → A} (hH' : ∀ D, Measurable (H' D))
    (hbase : SequentialLawCoupling (fun n => (μ n).map (H 0 n)) (ν.map (H' 0)))
    {Y : ℕ → ℕ → W → I → E} (hY : ∀ D n, Measurable (Y D n))
    {Z : ℕ → W' → I → E} (hZ : ∀ D, Measurable (Z D))
    {p : ℕ → ℕ → A → I → ℕ} (hp : ∀ D n, Measurable (p D n))
    {p' : ℕ → A → I → ℕ} (hp' : ∀ D, Measurable (p' D))
    (Q : ℕ → ℕ → I → ℕ → Measure E) [∀ D n i k, IsProbabilityMeasure (Q D n i k)]
    (R : ℕ → I → ℕ → Measure E) [∀ D i k, IsProbabilityMeasure (R D i k)]
    (X : ℕ → ℕ → ∀ i, ℕ → V i → E) (X' : ℕ → ∀ i, ℕ → V i → E)
    (hX : ∀ D n i k, MeasurePreserving (X D n i k) (σ i) (Q D n i k))
    (hX' : ∀ D i k, MeasurePreserving (X' D i k) (σ i) (R D i k))
    (hcond : ∀ D n S T, MeasurableSet S → MeasurableSet T →
      μ n {w | H D n w ∈ S ∧ Y D n w ∈ T} =
        ∫⁻ a in S, Measure.pi (fun i => Q D n i (p D n a i)) T ∂((μ n).map (H D n)))
    (hcond' : ∀ D S T, MeasurableSet S → MeasurableSet T →
      ν {w | H' D w ∈ S ∧ Z D w ∈ T} =
        ∫⁻ a in S, Measure.pi (fun i => R D i (p' D a i)) T ∂(ν.map (H' D)))
    {G : ℕ → ℕ → A × (I → E) → A} (hG : ∀ D n, Measurable (G D n))
    {G' : ℕ → A × (I → E) → A} (hG' : ∀ D, Measurable (G' D))
    (hactual : ∀ D n, H (D + 1) n = fun w => G D n (H D n w, Y D n w))
    (hactual' : ∀ D, H' (D + 1) = fun w => G' D (H' D w, Z D w))
    (hstep : ∀ D, ∀ᵐ seed ∂Measure.pi σ, ∀ {a : ℕ → A} {a' : A},
      Tendsto a atTop (𝓝 a') →
      Tendsto (fun n => G D n (appendRestartRow (p D n) (X D n) (a n, seed))) atTop
        (𝓝 (G' D (appendRestartRow (p' D) (X' D) (a', seed))))) :
    ∀ D, SequentialLawCoupling (fun n => (μ n).map (H D n)) (ν.map (H' D)) := by
  intro D
  induction D with
  | zero => exact hbase
  | succ D ih =>
    simp_rw [hactual D, hactual' D]
    exact SequentialLawCoupling.of_restartRow μ ν σ (hH D) (hH' D) ih (hY D) (hZ D)
      (hp D) (hp' D) (Q D) (R D) (X D) (X' D) (hX D) (hX' D) (hcond D) (hcond' D)
      (hG D) (hG' D) (hstep D)

/-- A coupled law can be read through measurable observations that
preserve convergence along the coupled sequence. -/
theorem SequentialLawCoupling.map
    {A B : Type*} [TopologicalSpace A] [MeasurableSpace A] [TopologicalSpace B] [MeasurableSpace B]
    {μ : ℕ → Measure A} {ν : Measure A} (h : SequentialLawCoupling μ ν)
    {G : ℕ → A → B} {G' : A → B} (hG : ∀ n, Measurable (G n)) (hG' : Measurable G')
    (hlim : ∀ {a : ℕ → A} {a' : A}, Tendsto a atTop (𝓝 a') →
      Tendsto (fun n => G n (a n)) atTop (𝓝 (G' a'))) :
    SequentialLawCoupling (fun n => (μ n).map (G n)) (ν.map G') := by
  obtain ⟨O, mO, ρ, hρ, P, P', hP, hP', hc⟩ := h
  let : MeasurableSpace O := mO
  refine ⟨O, mO, ρ, hρ, fun n => G n ∘ P n, G' ∘ P', ?_, ?_, hc.mono fun _ hw => hlim hw⟩
  · intro n
    exact ⟨(hG n).comp (hP n).measurable, by
      rw [← Measure.map_map (hG n) (hP n).measurable, (hP n).map_eq]⟩
  · exact ⟨hG'.comp hP'.measurable, by rw [← Measure.map_map hG' hP'.measurable, hP'.map_eq]⟩

/-- The probability laws of a coupled convergent sequence converge
weakly. -/
theorem SequentialLawCoupling.tendsto
    {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    {μ : ℕ → ProbabilityMeasure A} {ν : ProbabilityMeasure A}
    (h : SequentialLawCoupling (fun n => (μ n : Measure A)) (ν : Measure A)) :
    Tendsto μ atTop (𝓝 ν) := by
  obtain ⟨O, mO, ρ, hρ, P, P', hP, hP', hc⟩ := h
  let : MeasurableSpace O := mO
  let : IsProbabilityMeasure ρ := hρ
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  have H (n : ℕ) : (∫ w, φ (P n w) ∂ρ) = ∫ a, φ a ∂(μ n : Measure A) := by
    have he : ρ.map (P n) = (μ n : Measure A) := (hP n).map_eq
    rw [← he, integral_map (hP n).measurable.aemeasurable]
    exact φ.continuous.aestronglyMeasurable
  have H' : (∫ w, φ (P' w) ∂ρ) = ∫ a, φ a ∂(ν : Measure A) := by
    rw [← hP'.map_eq, integral_map hP'.measurable.aemeasurable]
    exact φ.continuous.aestronglyMeasurable
  rw [← H']
  refine (tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖) (fun n =>
    (φ.continuous.measurable.comp (hP n).measurable).aestronglyMeasurable) (integrable_const _)
    (fun _ => ae_of_all _ fun w => φ.norm_coe_le_norm _) (hc.mono fun w hw =>
      (φ.continuous.tendsto (P' w)).comp hw)).congr H

open PlanarMapsGrowthFragmentations in
/-- The one-branch convergence in law supplies the initial coupled
path and any jointly converging marks. -/
theorem sequentialLawCoupling_of_tendstoInLawJoint
    {E M V W : Type*} [MetricSpace E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace V] [MeasurableSpace W]
    {μ : ℕ → Measure V} {ν : Measure W} [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    {Y : ℕ → V → ℝ≥0 → E} {Z : W → ℝ≥0 → E} {S : ℕ → V → M} {R : W → M}
    (h : TendstoInLawJoint atTop μ Y S ν Z R) :
    SequentialLawCoupling (fun n => (jointLaw (μ n) (Y n) (S n) : Measure (CadlagPath E × M)))
      (jointLaw ν Z R : Measure (CadlagPath E × M)) := by
  obtain ⟨U, V, hU, hV, hUlaw, hVlaw, hconv⟩ :=
    exists_tendsto_ae_of_standardBorel h.tendsto_jointLaw
  exact ⟨unitInterval, inferInstance, volume, inferInstance, U, V, fun n => ⟨hU n, hUlaw n⟩,
    ⟨hV, hVlaw⟩, hconv⟩

open PlanarMapsGrowthFragmentations in
/-- A coupled, law-identified finite-depth path gives convergence of
the actual observation in law. -/
theorem tendstoInLawJoint_of_sequentialLawCoupling
    {E M V W : Type*} [MetricSpace E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace V] [MeasurableSpace W]
    {μ : ℕ → Measure V} {ν : Measure W} [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    {Y : ℕ → V → ℝ≥0 → E} {Z : W → ℝ≥0 → E} {S : ℕ → V → M} {R : W → M}
    (hY : ∀ n, AEPath (μ n) (Y n)) (hZ : AEPath ν Z)
    (hS : ∀ n, AEMeasurable (S n) (μ n)) (hR : AEMeasurable R ν)
    (h : SequentialLawCoupling (fun n => (jointLaw (μ n) (Y n) (S n) : Measure (CadlagPath E × M)))
      (jointLaw ν Z R : Measure (CadlagPath E × M))) :
    TendstoInLawJoint atTop μ Y S ν Z R :=
  (tendstoInLawJoint_iff_tendsto hY hS hZ hR).mpr h.tendsto

end GrowthFragmentationMartingales.T68R
