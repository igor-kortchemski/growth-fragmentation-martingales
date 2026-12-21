/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.L23.WeightedMoments
public import GrowthFragmentationMartingales.Proofs.L23.Generations
public import GrowthFragmentationMartingales.Proofs.L23.ExponentialFunctional
public import GrowthFragmentationMartingales.Proofs.L23.Accumulation
public import GrowthFragmentationMartingales.Proofs.L23.JumpHistory
public import GrowthFragmentationMartingales.Proofs.L23.CappedMoments
public import GrowthFragmentationMartingales.Proofs.L23.DaughterMoment
public import GrowthFragmentationMartingales.Proofs.L23.ReproductionMoment
public import GrowthFragmentationMartingales.Proofs.L23.Scaling
public import GrowthFragmentationMartingales.Proofs.L23.SumMomentRecurrence
public import GrowthFragmentationMartingales.Proofs.L23.LimitMoments
public import GrowthFragmentationMartingales.Proofs.L23.SpineLaw
public import GrowthFragmentationMartingales.Proofs.L23.SpineNonLattice
public import GrowthFragmentationMartingales.Proofs.L23.SignedDefect
public import GrowthFragmentationMartingales.Proofs.L23.TailEquation
public import GrowthFragmentationMartingales.Proofs.L23.Unsmoothing
public import GrowthFragmentationMartingales.Proofs.L23.PowerDefect
public import GrowthFragmentationMartingales.Proofs.L23.PowerTailIntegral
public import GrowthFragmentationMartingales.Proofs.L23.IntegratedDefect
public import GrowthFragmentationMartingales.Proofs.L23.DefectMoments
public import GrowthFragmentationMartingales.Proofs.L23.PositivePair
public import GrowthFragmentationMartingales.Proofs.L23.IntrinsicDefect
public import GrowthFragmentationMartingales.Proofs.L23.IntrinsicTail
public import GrowthFragmentationMartingales.Proofs.L23.TailMoments

/-!
# Lemma 2.3 (`L5'`)

Write `p := ωp / ωm` and let the cell system have the stated Cramér roots.

* `N19.lintegral_driverJumpPowerSum_critical_lt_top` proves
  `(∫⁻ w, driverJumpPowerSum ωm (ξ w) (ζ w) ⊤ ^ p ∂μ) < ⊤`.
  Cap the accumulated jump sum and apply the ordered-sum inequality to its power.
  Killed predictable compensation bounds the cross term by the product of the capped
  lower power and the exponential functional. Hölder gives the moment of that functional
  using `Ψ(ωp) < 0` and absorbs the cross term uniformly in the cap. The sum of the
  individual jump powers has mean one at `ωp`.
* `N19.lemma2_3_part_i` proves
  `(∫⁻ w, genMartingale α x (ξ w) (ζ w) ωm 1 ^ p ∂μ) < ⊤`.
  The generation recursion applies the independent-mark estimate twice from the
  deterministic root to the grandchildren.
* `N19.lintegral_driverJumpPowerSum_lt_one` proves that the expected daughter power
  is strictly subcritical for `ωm < q < ωp`. The upper-root derivative gives strict
  negativity of the cumulant near `ωp`, and convex interpolation of the daughter
  moments extends the strict bound inward.
* `N19.lintegral_genLimit_rpow_lt_top` proves
  `(∫⁻ w, genLimit α x (ξ w) (ζ w) ωm ^ r ∂μ) < ⊤` for `0 < r < p`.
  The birth-mass martingale converges almost surely. For the uniform moment bound,
  condition on the Eve's reproduction in the finite-generation recursion and control
  the mixed terms by the preceding moment order. The coefficient of the highest
  moment is less than one by strict subcriticality.
* `N19.ae_genLimit_eq_weighted_subtree_limits` proves
  `∀ᵐ w ∂μ, W w = ∑' j, A j w * Wj j w` at unit initial size. Fatou on the
  countable daughter sum gives one inequality, and preservation of the unit mean gives
  equality. `N19.map_root_subtreeLimits` gives the independent copies and their joint
  independence from the Eve's driver.
* `N19.spineIncrementLaw` is the normalized log-weight measure. It has exponential
  moments on both sides of zero and finite positive mean. The compensation identity
  `N19.lintegral_spineIncrementLaw_eq_compensation` gives its representation through the
  killed driver occupation and the translated negative-jump marks.

* `N19.spineIncrementLaw_compl_lattice_pos` proves that for every `b > 0` the
  spine increment law gives positive mass to the complement of `b ℤ` when the Eve
  driver is non-lattice. Marked compensation and the independent lifetime reduce
  concentration of the log weights to concentration of the sampled Eve driver in
  a single coset. The starting value identifies that coset with the subgroup.
* `N19.weightedLogTail_two_defect_equation` proves
  `F t + (S t - L t) = (F t - L t) + ∫⁻ y, F (t - y) ∂ν`, with `F` the
  weighted total tail, `L` the weighted largest tail, and `S` the sum of the weighted
  daughter tails. The subcritical moment gives the exponential envelopes.
* `N19.tendsto_smoothTail_of_signed_equation` applies the signed key renewal
  theorem to a solution with integrable nonnegative defect parts. It returns the
  difference of their integrals times the ladder occupation and inverse ladder mean.
  `N19.tendsto_weightedTail_of_smoothTail` recovers the limit of the weighted tail.
* `N19.lintegral_logTail_defects_of_family` rewrites the two integrated excesses
  for a measurable family as expectations of differences of powers.
  `N19.rpow_tsum_sub_rpow_iSup_le` bounds the difference for the sum by mixed
  daughter terms. `N19.lintegral_indep_weighted_mixed_le` bounds their conditional
  expectation using only the unit mean and the moment of order `p - 1` when
  `p - 1 > 1`.

* `N19.lintegral_intrinsicDefects_lt` transfers the integrated excesses to the
  joint law of the daughter weights and independent subtree limits. The critical
  reproduction moment controls the mixed terms. Strict subcriticality and the
  unit mean give two positive weights with positive probability, and independence
  gives two positive contributions with positive probability. Strict comparison
  of the power sums gives a positive difference of the defect integrals.
* `N19.tendsto_unitLimit_weightedLogTail` applies the signed renewal limit and
  unsmoothing with this positive difference. The ladder height has strictly
  positive mean, and the occupation measure before ascent includes step zero.
* `lemma2_3_proof` scales the limit to general initial size and converts it to the
  survival ratio at real thresholds. The logarithmic layer-cake identity would
  give a finite integral of the weighted log tail if the critical moment were
  finite, whereas the positive limit makes that integral infinite. Comparison
  with the critical power gives divergence at all larger orders.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales

open N19
open N22 (expWeight weightedLogTail)

/-- Lemma 2.3 (`L5'`), in the frozen generation indexing. -/
theorem lemma2_3_proof : Lemma2_3 := by
  intro c p q α x had hm hx Ω _ μ ξ ζ h
  refine ⟨lemma2_3_part_i h hm had hx α, fun hnon => ?_⟩
  let := (h.isDriver []).isProbabilityMeasure
  let r := p / q
  let W (w : Ω) := genLimit α 1 (ξ w) (ζ w) q
  let V (w : Ω) := genLimit α x (ξ w) (ζ w) q
  let D := μ.map V
  let : IsProbabilityMeasure D := by unfold D; infer_instance
  have hr : 0 < r := div_pos had.2.1 hm.1
  have hW : AEMeasurable W μ := aemeasurable_genLimit h α 1 q
  have hV : AEMeasurable V μ := aemeasurable_genLimit h α x q
  obtain ⟨C, hC, hunit⟩ := tendsto_unitLimit_weightedLogTail h hm had α hnon
  have hxq := Real.rpow_pos_of_pos hx q
  let a := Real.log (x ^ q)
  have he : V =ᵐ[μ] fun w => expWeight a * W w := by
    have hh := ae_genLimit_eq_size_mul h ⟨hm.1.le, hm.2.2.1⟩ had.1 hm.1 hx α
    simpa only [expWeight, a, Real.exp_log hxq] using hh
  have hscaled := tendsto_weightedLogTail_map_scale hW hV he hunit
  have hpositive : 0 < Real.exp (r * a) * C := mul_pos (Real.exp_pos _) hC
  refine ⟨⟨_, hpositive, tendsto_survival_ratio_of_map hV hscaled⟩, fun s hs => ?_⟩
  refine ⟨fun hfin => ?_, fun hsub => lintegral_genLimit_rpow_lt_top h hm had hx α hs hsub⟩
  by_contra! hsr
  have hcrit : (∫⁻ y, y ^ r ∂D) = ⊤ :=
    lintegral_rpow_eq_top_of_positive_logTail hr hpositive hscaled
  have hVcrit : (∫⁻ w, V w ^ r ∂μ) = ⊤ := by
    have hm' : Measurable (fun y : ℝ≥0∞ => y ^ r) := measurable_id.pow_const r
    exact (lintegral_map' hm'.aemeasurable hV).symm.trans hcrit
  have hle (w : Ω) : V w ^ r ≤ 1 + V w ^ s := by
    rcases le_total (V w) 1 with hlow | hhigh
    · exact (ENNReal.rpow_le_one hlow hr.le).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le hhigh hsr).trans le_add_self
  have hh : (∫⁻ w, V w ^ r ∂μ) < ⊤ := by
    refine (lintegral_mono hle).trans_lt ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hfin⟩
  exact hh.ne hVcrit

end GrowthFragmentationMartingales
