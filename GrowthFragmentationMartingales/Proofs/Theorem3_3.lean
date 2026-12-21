/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.T33.DaughterMeasure
public import GrowthFragmentationMartingales.Proofs.T33.Compensation
public import GrowthFragmentationMartingales.Proofs.T33.BirthSegment
public import GrowthFragmentationMartingales.Proofs.T33.BirthRank
public import GrowthFragmentationMartingales.Proofs.T33.BirthClock
public import GrowthFragmentationMartingales.Proofs.T33.EsscherCharacteristics
public import GrowthFragmentationMartingales.Proofs.T33.EsscherIncrements
public import GrowthFragmentationMartingales.Proofs.T33.EsscherHorizon
public import GrowthFragmentationMartingales.Proofs.T33.Reduction
public import GrowthFragmentationMartingales.Proofs.T33.PhysicalBirth
public import GrowthFragmentationMartingales.Proofs.T33.GenerationRecursion
public import GrowthFragmentationMartingales.Proofs.T33.NoSwitch
public import GrowthFragmentationMartingales.Proofs.T33.NoSwitchEsscher
public import GrowthFragmentationMartingales.Proofs.T33.ShiftedLaw
public import GrowthFragmentationMartingales.Proofs.T33.WeightedGeneration
public import GrowthFragmentationMartingales.Proofs.T33.GenerationEndpoints
public import GrowthFragmentationMartingales.Proofs.T33.SwitchLaw
public import GrowthFragmentationMartingales.Proofs.T33.SwitchClock
public import GrowthFragmentationMartingales.Proofs.T33.ConditionalIncrements
public import GrowthFragmentationMartingales.Proofs.T33.MarkedSwitches
public import GrowthFragmentationMartingales.Proofs.T33.SwitchTransform
public import GrowthFragmentationMartingales.Proofs.T33.MarkedSpine
public import GrowthFragmentationMartingales.Proofs.T33.SpineTime
public import GrowthFragmentationMartingales.Proofs.T33.CanonicalMother
public import GrowthFragmentationMartingales.Proofs.T33.SpineSplit
public import GrowthFragmentationMartingales.Proofs.T33.SpineRegeneration
public import GrowthFragmentationMartingales.Proofs.T33.SpineGenerations
public import GrowthFragmentationMartingales.Proofs.T33.ManyToOne

/-!
# The many-to-one formula (Theorem 3.3, `T1`)

Proof plan, with `w` a positive root of `c.kappa` and with negative jumps charged by `c.levy`.

1. Split `tiltedLevy c w` into the exponentially tilted mother measure and
   `N13.daughterLevy c w`. The latter has mass `ENNReal.ofReal (-(c.Psi w).toReal)`
   and exponential moments `c.daughterIntegral (q + w)`. The mother exponent
   is `(c.Psi (q + w)).toReal - (c.Psi w).toReal` on its finite domain
   (`N13.esscherCharacteristics_psi`).
2. For measurable `H : (ℝ≥0 × Path) × ℝ → ℝ≥0∞`,
   `N13.birthBiasedSegmentIntegral_eq_switchLaw` integrates `H` against the
   independent waiting time, Esscher mother history and logarithmic daughter mark.
   `N13.lintegral_physicalBirth_eq_esscher` transports the birth time and size to
   physical time. `N13.lintegral_live_relativePower_eq_esscher` gives the companion
   no-switch identity for bounded measurable tests of the cell size. It uses the
   weighted sum of future daughters from Proposition 2.2 (`P0`).
3. `N13.weightedGeneration_succ` expresses `weightedGeneration hξ α w x t (n + 1) f`
   as the first-switch integral of `weightedGeneration hξ α w z (t - b) n f`,
   where `b` and `z` are the physical birth time and daughter size.
   `N13.weightedGeneration_zero` supplies the mother term. The expected
   weighted population is `∑' n, weightedGeneration hξ α w x t n f`
   by `N13.tsum_weightedGeneration`.
4. `N13.isMarkedDriver_markedSpine` constructs `IsMarkedDriver c w η N ν`
   with the independent exponential switches of the preceding laws and the joint increment
   transform. `N13.kappa_toReal_eq_esscher_add_daughter` gives its exponent at
   count parameter one, and `N13.isDriver_of_isMarkedDriver` and
   `N13.shiftedKilledDriverLaw_eq` identify the needed marginal law.
   `N13.lintegral_spine_first_restart` splits off the first switch.
   `N13.spineGeneration_zero` and `N13.spineGeneration_succ` give the
   recursion for the physical-time observation on switch count `n`.
5. `N13.weightedGeneration_eq_spineGeneration` identifies the bounded-test
   slices generation by generation. `N13.tsum_spineSlice` sums them over the
   surviving marked path. `N13.weightedManyToOne_proof : N13.WeightedManyToOne`
   extends to all nonnegative measurable tests by monotone approximation.
   Apply `N13.theorem3_3_of_weighted` to obtain
   `theorem3_3_proof : Theorem3_3`.
-/

public section

namespace GrowthFragmentationMartingales

/-- Theorem 3.3 (`T1`), the many-to-one formula. -/
theorem theorem3_3_proof : Theorem3_3 :=
  N13.theorem3_3_of_weighted N13.weightedManyToOne_proof

end GrowthFragmentationMartingales
