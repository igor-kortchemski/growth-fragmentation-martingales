/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.CoupledRestartStep
public import GrowthFragmentationMartingales.Proofs.T68R.CellBinaryLimit

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

/-- A restart row produces the exact law of an approximation at the next
depth. The approximation can omit the partial prefix on the discrete
side, provided its path and mark errors vanish. -/
structure SeededRestartRow
    {W W' E M E' M' V : Type*}
    [MeasurableSpace W] [MeasurableSpace W'] [MeasurableSpace V]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [MetricSpace E'] [MeasurableSpace E'] [BorelSpace E']
    [MetricSpace M'] [MeasurableSpace M'] [BorelSpace M']
    (μ : ℕ → Measure W) (ν : Measure W') (σ : Measure V)
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (Y : ℕ → W → ℝ≥0 → E) (S : ℕ → W → M) (Z : W' → ℝ≥0 → E) (R : W' → M)
    (A : ℕ → W → ℝ≥0 → E') (U : ℕ → W → M') (B : W' → ℝ≥0 → E') (Q : W' → M') where
  approximation : ℕ → W → ℝ≥0 → E'
  approximationMark : ℕ → W → M'
  update : ℕ → (CadlagPath E × M) × V → CadlagPath E' × M'
  updateLimit : (CadlagPath E × M) × V → CadlagPath E' × M'
  map_law : ∀ n, MeasurePreserving (update n) ((jointLaw (μ n) (Y n) (S n) : Measure _).prod σ)
      (jointLaw (μ n) (approximation n) (approximationMark n))
  map_law_limit : MeasurePreserving updateLimit ((jointLaw ν Z R : Measure _).prod σ) (jointLaw ν B Q)
  sequential : ∀ᵐ w ∂(jointLaw ν Z R : Measure _).prod σ, ∀ {a : ℕ → CadlagPath E × M},
      Tendsto a atTop (𝓝 w.1) → Tendsto (fun n => update n (a n, w.2)) atTop (𝓝 (updateLimit w))
  aePath_approximation : ∀ n, AEPath (μ n) (approximation n)
  measurable_approximationMark : ∀ n, AEMeasurable (approximationMark n) (μ n)
  aePath_target : ∀ n, AEPath (μ n) (A n)
  measurable_targetMark : ∀ n, AEMeasurable (U n) (μ n)
  aePath_limit : AEPath ν B
  measurable_limitMark : AEMeasurable Q ν
  path_error : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
    Tendsto (fun n => μ n {w | ∃ t ≤ T, ε < dist (approximation n w t) (A n w t)}) atTop (𝓝 0)
  mark_error : ∀ (ε : ℝ), 0 < ε →
    Tendsto (fun n => μ n {w | ε < dist (approximationMark n w) (U n w)}) atTop (𝓝 0)

/-- Extend an actual marked observation by one row of restarts. -/
theorem SeededRestartRow.tendstoInLawJoint
    {W W' E M E' M' V : Type}
    [MeasurableSpace W] [MeasurableSpace W'] [MeasurableSpace V]
    [MetricSpace E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace M] [CompleteSpace M] [TopologicalSpace.SeparableSpace M] [MeasurableSpace M] [BorelSpace M]
    [MetricSpace E'] [CompleteSpace E'] [TopologicalSpace.SeparableSpace E'] [MeasurableSpace E'] [BorelSpace E']
    [MetricSpace M'] [CompleteSpace M'] [TopologicalSpace.SeparableSpace M'] [MeasurableSpace M'] [BorelSpace M']
    {μ : ℕ → Measure W} {ν : Measure W'} {σ : Measure V}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    {Y : ℕ → W → ℝ≥0 → E} {S : ℕ → W → M} {Z : W' → ℝ≥0 → E} {R : W' → M}
    {A : ℕ → W → ℝ≥0 → E'} {U : ℕ → W → M'} {B : W' → ℝ≥0 → E'} {Q : W' → M'}
    (row : SeededRestartRow μ ν σ Y S Z R A U B Q)
    (h : TendstoInLawJoint atTop μ Y S ν Z R) :
    TendstoInLawJoint atTop μ A U ν B Q :=
  (tendstoInLawJoint_of_seeded_restart_update h row.aePath_approximation row.aePath_limit
    row.measurable_approximationMark row.measurable_limitMark row.map_law row.map_law_limit
    row.sequential).slutsky row.aePath_target row.measurable_targetMark row.path_error row.mark_error

/-- Iterate restart rows for the actual finite binary observations.
The marks may vary with depth and can retain the history needed by the
next stopped conditional law. -/
theorem finiteBinaryCutoffAtLaws_of_seeded_restart_rows
    {W W' V : Type} [MeasurableSpace W] [MeasurableSpace W'] [MeasurableSpace V]
    {q : ℕ → NNReal} {c γ θ b : ℝ} {K : ℕ → ℕ}
    {μ : ℕ → Measure W} {ν : Measure W'} {σ : ℕ → Measure V}
    [∀ n, IsProbabilityMeasure (μ (n + 1))] [IsProbabilityMeasure ν]
    [∀ D, IsProbabilityMeasure (σ D)]
    {m : W → BMap} {ξ : W' → Ulam → Path} {ζ : W' → Ulam → ℝ≥0∞}
    {M : ℕ → Type} [∀ D, MetricSpace (M D)] [∀ D, CompleteSpace (M D)]
    [∀ D, TopologicalSpace.SeparableSpace (M D)] [∀ D, MeasurableSpace (M D)] [∀ D, BorelSpace (M D)]
    (S : ∀ D, ℕ → W → M D) (R : ∀ D, W' → M D)
    (hzero : TendstoInLawJoint atTop (fun n => μ (n + 1))
      (fun n w t (a : cutoffAddresses 0) => retainedLabelPathAt θ (K (n + 1)) (n + 1) (m w) t a.val)
      (S 0) ν (fun w t (a : cutoffAddresses 0) => scaledCellBinaryReadoutAt q c γ θ ξ ζ b w t a.val) (R 0))
    (rows : ∀ D, Nonempty (SeededRestartRow (fun n => μ (n + 1)) ν (σ D)
      (fun n w t (a : cutoffAddresses D) => retainedLabelPathAt θ (K (n + 1)) (n + 1) (m w) t a.val)
      (S D) (fun w t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ ξ ζ b w t a.val) (R D)
      (fun n w t (a : cutoffAddresses (D + 1)) => retainedLabelPathAt θ (K (n + 1)) (n + 1) (m w) t a.val)
      (S (D + 1)) (fun w t (a : cutoffAddresses (D + 1)) =>
        scaledCellBinaryReadoutAt q c γ θ ξ ζ b w t a.val) (R (D + 1)))) :
    FiniteBinaryCutoffAtLaws q c γ θ b K μ ν m ξ ζ := by
  have H (D : ℕ) : TendstoInLawJoint atTop (fun n => μ (n + 1))
      (fun n w t (a : cutoffAddresses D) => retainedLabelPathAt θ (K (n + 1)) (n + 1) (m w) t a.val)
      (S D) ν (fun w t (a : cutoffAddresses D) => scaledCellBinaryReadoutAt q c γ θ ξ ζ b w t a.val) (R D) := by
    induction D with
    | zero => exact hzero
    | succ D ih =>
      obtain ⟨row⟩ := rows D
      exact row.tendstoInLawJoint ih
  exact finiteBinaryCutoffAtLaws_intro fun D => (H D).tendstoInLaw

end GrowthFragmentationMartingales.T68R
