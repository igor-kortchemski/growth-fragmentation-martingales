/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.Normalization
public import GrowthFragmentationMartingales.Proofs.P66.RegularVariation
public import PlanarMapsGrowthFragmentations.Limit.ChainLimitLaw

public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

/-- Reindex the chain limit by its positive half-perimeter and remove the
pointwise addition of one in the state and the spatial normalization. -/
theorem tendstoInLaw_reindex_unshift_perimeter {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    {θ : ℝ} {μ : ℕ+ → Measure Ω} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ → Ω → ℕ} {Z : W → ℝ≥0 → ℝ}
    (h : SelfSimilarMarkovChains.TendstoInLaw atTop μ
      (fun n => SelfSimilarMarkovChains.rescaled (shiftedScale θ) n
        (fun k w => Nat.succPNat (P ((n : ℕ) - 1) k w))) ν Z) :
    PlanarMapsGrowthFragmentations.TendstoInLaw atTop (fun m => μ (Nat.succPNat (m + 1)))
      (fun m w t => (P (m + 1) ⌊(((m + 1 : ℕ) : ℝ) ^ θ * (t : ℝ))⌋₊ w : ℝ) / (m + 1 : ℕ)) ν Z := by
  let a (m : ℕ) := Nat.succPNat (m + 1)
  have ha : Tendsto a atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b : ℕ)] with m hm
    change (b : ℕ) ≤ m + 1 + 1
    omega
  have hl := PlanarMapsGrowthFragmentations.D61.tendstoInLaw_iff.mpr h
  have h' : PlanarMapsGrowthFragmentations.TendstoInLaw atTop (fun m => μ (a m))
      (fun m => SelfSimilarMarkovChains.rescaled (shiftedScale θ) (a m)
        (fun k w => Nat.succPNat (P ((a m : ℕ) - 1) k w))) ν Z := by
    exact ⟨fun m => hl.1 (a m), hl.2.1, fun m => hl.2.2.1 (a m), hl.2.2.2.1,
      fun f hf hb hc => (hl.2.2.2.2 f hf hb hc).comp ha⟩
  have hm : Tendsto (fun m : ℕ => m + 1) atTop atTop := tendsto_add_atTop_nat 1
  apply tendstoInLaw_unshift_perimeter hm
  convert h' using 1
  ext m w t
  unfold SelfSimilarMarkovChains.rescaled
  change _ = (↑(P ((m + 1 + 1) - 1)
    ⌊shiftedScale θ (m + 1 + 1) * (t : ℝ)⌋₊ w + 1) : ℝ) / ↑(m + 1 + 1)
  rw [Nat.add_sub_cancel, shiftedScale_succ θ (Nat.zero_lt_succ m)]
  push_cast
  ring

end GrowthFragmentationMartingales.P66
