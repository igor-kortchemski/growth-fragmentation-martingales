/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.HeightClock
public import GrowthFragmentationMartingales.Proofs.T68R.BirthClock

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.K4InverseSampling
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

/-- The coupled reciprocal clock and absorption hypotheses of `eq:cycleheight`
give height-path convergence jointly with finitely many matched split marks.
The first mark is the actual single-peel drop and the second is the activation
level of the split. The indices are supplied by the matching of peeling jumps. -/
theorem tendstoInLawJoint_cycleHeight_with_splitMarks
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω} [IsFiniteMeasure μ]
    {a c : ℕ → ℝ≥0} (ha : Tendsto a atTop atTop) (hc : Tendsto c atTop atTop)
    (h : ℕ → Ω → ℕ → ℕ) (u : ℕ → Ω → ℕ → ℝ)
    (x : Ω → ℝ≥0 → ℝ) (ζ B : Ω → ℝ≥0∞) (b : Ω → ℝ≥0 → ℝ≥0)
    (Z : Ω → ℝ≥0 → ℝ) (s : Ω → I → ℝ≥0) (i : ℕ → Ω → I → ℕ)
    (hY : ∀ l, AEPath μ (fun w => sampledPath (c l) (h l w) (u l w)))
    (hZ : AEPath μ Z)
    (hScaling : ∀ᵐ w ∂μ, ∃ align : ℕ → ℝ≥0 ≃o ℝ≥0,
      TendstoUniformly (fun l t => align l t) id atTop ∧
      (∀ T : ℝ≥0, TendstoUniformlyOn (fun l t => meshPath (a l) (u l w) (align l t))
        (x w) atTop (Iic T)) ∧ ∀ j, ∀ᶠ l in atTop, i l w j = ⌈a l * align l (s w j)⌉₊)
    (hClock : ∀ᵐ w ∂μ,
      (∀ l, Monotone (h l w)) ∧ IsCadlag (x w) ∧
      (∀ T ∈ beforeAbsorption (ζ w),
        TendstoUniformlyOn (fun l => meshPath (a l) (fun j => (h l w j : ℝ≥0) / c l))
          (b w) atTop (Iic T)) ∧
      ContinuousOn (b w) (beforeAbsorption (ζ w)) ∧ b w 0 = 0 ∧
      StrictMonoOn (b w) (beforeAbsorption (ζ w)) ∧ IsClockEndpoint (ζ w) (B w) (b w) ∧
      SmallAfterEntrance (fun l => u l w) ∧
      (B w < ⊤ → SmallBeforeAbsorption (ζ w) (x w)))
    (hInverse : ∀ᵐ w ∂μ, inverseClockPath (ζ w) (b w) (x w) = Z w)
    (hLive : ∀ᵐ w ∂μ, ∀ j, 0 < s w j ∧ s w j ∈ beforeAbsorption (ζ w) ∧ 0 < drop (x w) (s w j))
    (hS : ∀ l, AEMeasurable (fun w j =>
      (u l w (i l w j - 1) - u l w (i l w j), activationLevel (c l) (h l w) (i l w j))) μ)
    (hR : AEMeasurable (fun w j => (drop (x w) (s w j), b w (s w j))) μ) :
    TendstoInLawJoint atTop (fun _ => μ)
      (fun l w => sampledPath (c l) (h l w) (u l w))
      (fun l w j => (u l w (i l w j - 1) - u l w (i l w j),
        activationLevel (c l) (h l w) (i l w j))) μ Z
      (fun w j => (drop (x w) (s w j), b w (s w j))) := by
  apply tendstoInLawJoint_of_ae_tendsto hY hS hZ hR
  filter_upwards [hScaling, hClock, hInverse, hLive] with w hs hclock hinv hlive
  obtain ⟨align, halign, hpaths, hi⟩ := hs
  obtain ⟨hm, hx, hb, hbc, hb0, hbm, hB, hsmall, hEnd⟩ := hclock
  refine ⟨hinv ▸ j1Tendsto_inverseSampling ha hc hm hx ⟨align, halign, hpaths⟩
    hb hbc hb0 hbm hB hsmall hEnd, tendsto_pi_nhds.mpr fun j => ?_⟩
  obtain ⟨hpos, hj, hdrop⟩ := hlive j
  have H := tendsto_peelDrop_and_activationLevel ha hc (h := fun l => h l w) hx halign
    hpaths hb hbc hpos hj hdrop
  exact H.congr' ((hi j).mono fun n hn => by simp only [hn])

end GrowthFragmentationMartingales.T68R
