/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.RestartIdentification
public import GrowthFragmentationMartingales.Proofs.T68R.RestartDelay

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

/-- Compose a coupled history with the conditional law of the restart
row. The discrete samples and the limiting samples may have different
carriers. The pathwise update is only tested on the chosen coupled
histories. -/
theorem sequentialLawCoupling_restart_step
    {O V : Type} {W W' A E F B : Type*}
    [MeasurableSpace O] [MeasurableSpace V] [MeasurableSpace W] [MeasurableSpace W']
    [MeasurableSpace A] [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace B] [TopologicalSpace B]
    {ρ : Measure O} [IsProbabilityMeasure ρ] {σ : Measure V} [IsProbabilityMeasure σ]
    {μ : ℕ → Measure W} {ν : Measure W'}
    {P : ℕ → O → A} {P' : O → A}
    {H : ℕ → W → A} {H' : W' → A}
    (hP : ∀ n, MeasurePreserving (P n) ρ ((μ n).map (H n)))
    (hP' : MeasurePreserving P' ρ (ν.map H'))
    (hH : ∀ n, Measurable (H n)) (hH' : Measurable H')
    {Y : ℕ → W → E} {Y' : W' → F}
    (hY : ∀ n, Measurable (Y n)) (hY' : Measurable Y')
    {draw : ℕ → A × V → A × E} {draw' : A × V → A × F}
    (hlaw : ∀ n, MeasurePreserving (draw n) (((μ n).map (H n)).prod σ)
      ((μ n).map (fun w => (H n w, Y n w))))
    (hlaw' : MeasurePreserving draw' ((ν.map H').prod σ) (ν.map (fun w => (H' w, Y' w))))
    {G : ℕ → A × E → B} {G' : A × F → B}
    (hG : ∀ n, Measurable (G n)) (hG' : Measurable G')
    {Z : ℕ → W → B} {Z' : W' → B}
    (hZ : ∀ n, Z n =ᵐ[μ n] fun w => G n (H n w, Y n w))
    (hZ' : Z' =ᵐ[ν] fun w => G' (H' w, Y' w))
    (hstep : ∀ᵐ w ∂ρ.prod σ,
      Tendsto (fun n => G n (draw n (P n w.1, w.2))) atTop (𝓝 (G' (draw' (P' w.1, w.2))))) :
    SequentialLawCoupling (fun n => (μ n).map (Z n)) (ν.map Z') := by
  refine ⟨O × V, inferInstance, ρ.prod σ, inferInstance,
    fun n w => G n (draw n (P n w.1, w.2)), fun w => G' (draw' (P' w.1, w.2)), ?_, ?_, hstep⟩
  · intro n
    change MeasurePreserving (fun w : O × V => G n (draw n (P n w.1, w.2)))
      (ρ.prod σ) ((μ n).map (Z n))
    rw [Measure.map_congr (hZ n)]
    have Hg : MeasurePreserving (G n) ((μ n).map (fun w => (H n w, Y n w)))
        ((μ n).map (fun w => G n (H n w, Y n w))) :=
      ⟨hG n, Measure.map_map (hG n) ((hH n).prodMk (hY n))⟩
    exact Hg.comp ((hlaw n).comp ((hP n).prod (MeasurePreserving.id σ)))
  · change MeasurePreserving (fun w : O × V => G' (draw' (P' w.1, w.2))) (ρ.prod σ) (ν.map Z')
    rw [Measure.map_congr hZ']
    have Hg : MeasurePreserving G' (ν.map (fun w => (H' w, Y' w)))
        (ν.map (fun w => G' (H' w, Y' w))) :=
      ⟨hG', Measure.map_map hG' (hH'.prodMk hY')⟩
    exact Hg.comp (hlaw'.comp (hP'.prod (MeasurePreserving.id σ)))

/-- The probability error in a finite row is controlled by the sum of
the individual error probabilities. This allows partial prefixes to
be repaired jointly without an independence assumption for the errors. -/
theorem tendsto_measure_finite_restart_errors {W I : Type*} [MeasurableSpace W] [Fintype I]
    (μ : ℕ → Measure W) (bad : ℕ → I → Set W)
    (h : ∀ i, Tendsto (fun n => μ n (bad n i)) atTop (𝓝 0)) :
    Tendsto (fun n => μ n (⋃ i, bad n i)) atTop (𝓝 0) := by
  classical
  have H (F : Finset I) : Tendsto (fun n => ∑ i ∈ F, μ n (bad n i)) atTop (𝓝 0) := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert i F hi ih =>
      simpa only [Finset.sum_insert hi, add_zero] using (h i).add ih
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (H Finset.univ)
    (fun _ => bot_le) fun n => ?_
  simpa only [tsum_fintype] using (measure_iUnion_le (μ := μ n) (bad n))

/-- The approximation step for paths and marks of a restart row.
Small errors are needed jointly with the split marks used by the next
row. A single event can contain all unmatched partial-prefix births. -/
theorem tendstoInLawJoint_of_restart_row_error
    {W W' E M : Type*} [MeasurableSpace W] [MeasurableSpace W']
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [CompleteSpace M] [TopologicalSpace.SeparableSpace M]
    {μ : ℕ → Measure W} {ν : Measure W'} [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    {Y A : ℕ → W → ℝ≥0 → E} {Z : W' → ℝ≥0 → E} {S R : ℕ → W → M} {U : W' → M}
    (h : TendstoInLawJoint atTop μ Y S ν Z U) (hA : ∀ n, AEPath (μ n) (A n))
    (hR : ∀ n, AEMeasurable (R n) (μ n))
    (bad : ℕ → Set W) (inPrefix : ℕ → W → ℝ≥0 → Prop)
    (hbad : Tendsto (fun n => μ n (bad n)) atTop (𝓝 0))
    (hagree : ∀ n, ∀ᵐ w ∂μ n, w ∉ bad n → ∀ t, ¬ inPrefix n w t → A n w t = Y n w t)
    (hprefix : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n => μ n {w | ∃ t ≤ T, inPrefix n w t ∧ ε < dist (Y n w t) (A n w t)})
        atTop (𝓝 0))
    (hmarks : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      μ n {w | w ∉ bad n ∧ ε < dist (S n w) (R n w)}) atTop (𝓝 0)) :
    TendstoInLawJoint atTop μ A R ν Z U := by
  refine h.slutsky hA hR ?_ ?_
  · intro T ε hε
    let B (n : ℕ) := {w | ∃ t ≤ T, inPrefix n w t ∧ ε < dist (Y n w t) (A n w t)}
    have H := hbad.add (hprefix T ε hε)
    rw [zero_add] at H
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => zero_le) fun n => ?_
    refine (measure_mono_ae ?_).trans (measure_union_le (bad n) (B n))
    filter_upwards [hagree n] with w hw ⟨t, ht, hd⟩
    by_cases hn : w ∈ bad n
    · exact Or.inl hn
    · refine Or.inr ⟨t, ht, ?_, hd⟩
      by_contra hnp
      rw [hw hn t hnp, dist_self] at hd
      exact hε.not_gt hd
  · intro ε hε
    let B (n : ℕ) := {w | w ∉ bad n ∧ ε < dist (S n w) (R n w)}
    have H := hbad.add (hmarks ε hε)
    rw [zero_add] at H
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => zero_le) fun n => ?_
    exact (measure_mono (show {w | ε < dist (S n w) (R n w)} ⊆ bad n ∪ B n from
      fun w hw => (em (w ∈ bad n)).elim Or.inl (fun hn => Or.inr ⟨hn, hw⟩))).trans
      (measure_union_le (bad n) (B n))

/-- Lift a marked path law by sampling a fresh seed at the current
state. Only limiting histories in the regular event are tested for
sequential continuity of the update. -/
theorem tendstoInLawJoint_of_seeded_restart_update
    {W W' E M E' M' : Type*} {V : Type}
    [MeasurableSpace W] [MeasurableSpace W'] [MeasurableSpace V]
    [MetricSpace E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace M] [CompleteSpace M] [TopologicalSpace.SeparableSpace M] [MeasurableSpace M] [BorelSpace M]
    [MetricSpace E'] [CompleteSpace E'] [TopologicalSpace.SeparableSpace E'] [MeasurableSpace E'] [BorelSpace E']
    [MetricSpace M'] [CompleteSpace M'] [TopologicalSpace.SeparableSpace M'] [MeasurableSpace M'] [BorelSpace M']
    {μ : ℕ → Measure W} {ν : Measure W'} [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    {σ : Measure V} [IsProbabilityMeasure σ]
    {Y : ℕ → W → ℝ≥0 → E} {Z : W' → ℝ≥0 → E} {S : ℕ → W → M} {R : W' → M}
    (h : TendstoInLawJoint atTop μ Y S ν Z R)
    {Y' : ℕ → W → ℝ≥0 → E'} {Z' : W' → ℝ≥0 → E'} {S' : ℕ → W → M'} {R' : W' → M'}
    (hY' : ∀ n, AEPath (μ n) (Y' n)) (hZ' : AEPath ν Z')
    (hS' : ∀ n, AEMeasurable (S' n) (μ n)) (hR' : AEMeasurable R' ν)
    {G : ℕ → (CadlagPath E × M) × V → CadlagPath E' × M'}
    {G' : (CadlagPath E × M) × V → CadlagPath E' × M'}
    (hG : ∀ n, MeasurePreserving (G n) ((jointLaw (μ n) (Y n) (S n) : Measure _).prod σ)
      (jointLaw (μ n) (Y' n) (S' n)))
    (hG' : MeasurePreserving G' ((jointLaw ν Z R : Measure _).prod σ) (jointLaw ν Z' R'))
    (hstep : ∀ᵐ w ∂(jointLaw ν Z R : Measure _).prod σ, ∀ {a : ℕ → CadlagPath E × M},
      Tendsto a atTop (𝓝 w.1) →
      Tendsto (fun n => G n (a n, w.2)) atTop (𝓝 (G' w))) :
    TendstoInLawJoint atTop μ Y' S' ν Z' R' := by
  obtain ⟨O, mO, ρ, hρ, P, P', hP, hP', hlim⟩ :=
    sequentialLawCoupling_of_tendstoInLawJoint h
  let : MeasurableSpace O := mO
  let : IsProbabilityMeasure ρ := hρ
  have H (n : ℕ) := (hG n).comp ((hP n).prod (MeasurePreserving.id σ))
  have H' := hG'.comp (hP'.prod (MeasurePreserving.id σ))
  apply tendstoInLawJoint_of_sequentialLawCoupling hY' hZ' hS' hR'
  refine ⟨O × V, inferInstance, ρ.prod σ, inferInstance, _, _, H, H', ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hlim,
    ((hP'.prod (MeasurePreserving.id σ)).quasiMeasurePreserving.ae hstep)] with w hw hgood
  exact hgood hw

end GrowthFragmentationMartingales.T68R
