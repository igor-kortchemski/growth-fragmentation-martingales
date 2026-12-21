/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.C67.StableBias
public import GrowthFragmentationMartingales.Proofs.C67.Index
public import GrowthFragmentationMartingales.Proofs.C67.TailOrder
public import GrowthFragmentationMartingales.Proofs.C67.UnpointedLimit
public import GrowthFragmentationMartingales.Proofs.C67.ClosedVolume
public import GrowthFragmentationMartingales.Proofs.C67.FiniteHorizon
public import GrowthFragmentationMartingales.Proofs.C67.DiscreteDrops
public import GrowthFragmentationMartingales.Proofs.C67.DropGeometry
public import GrowthFragmentationMartingales.Proofs.C67.DiskReplay
public import GrowthFragmentationMartingales.Proofs.C67.DiskStopped
public import GrowthFragmentationMartingales.Proofs.C67.DiskPerimeterLimit
public import GrowthFragmentationMartingales.Proofs.C67.DiskClosedVolume
public import GrowthFragmentationMartingales.Proofs.C67.DiskKernel
public import GrowthFragmentationMartingales.Proofs.C67.EndpointVolume
public import GrowthFragmentationMartingales.Proofs.C67.EndpointCell
public import GrowthFragmentationMartingales.Proofs.C67.TriangleStopped
public import GrowthFragmentationMartingales.Proofs.C67.TrianglePerimeter
public import GrowthFragmentationMartingales.Proofs.C67.TriangleDrops
public import GrowthFragmentationMartingales.Proofs.C67.TriangleFillingVolume
public import GrowthFragmentationMartingales.Proofs.C67.TriangleKernel
public import GrowthFragmentationMartingales.Proofs.C67.MovingVolume
public import GrowthFragmentationMartingales.Proofs.C67.FrozenKernel
public import GrowthFragmentationMartingales.Proofs.C67.PerimeterFibre
public import GrowthFragmentationMartingales.Proofs.C67.FiniteFillingLaws
public import GrowthFragmentationMartingales.Proofs.C67.RankedFillingLimit
public import GrowthFragmentationMartingales.Proofs.C67.TriangleRankedTail
public import GrowthFragmentationMartingales.Proofs.C67.DiskRankedTail
public import GrowthFragmentationMartingales.Proofs.C67.RankedSmoothingTail
public import GrowthFragmentationMartingales.Proofs.C67.CanonicalArea
public import GrowthFragmentationMartingales.Proofs.C67.PopulationLaw
public import GrowthFragmentationMartingales.Proofs.C67.PopulationRealization
public import GrowthFragmentationMartingales.Proofs.C67.UnorderedJumps
public import GrowthFragmentationMartingales.Proofs.C67.JumpReflection
public import GrowthFragmentationMartingales.Proofs.C67.ReflectionRemainder
public import GrowthFragmentationMartingales.Proofs.C67.ReflectionDriver
public import GrowthFragmentationMartingales.Proofs.C67.FirstReflection
public import GrowthFragmentationMartingales.Proofs.C67.ReflectionRanks
public import GrowthFragmentationMartingales.Proofs.C67.ReflectionAssembly
public import GrowthFragmentationMartingales.Proofs.C67.ReflectionRenewal
public import GrowthFragmentationMartingales.Proofs.C67.ReflectionMass
public import GrowthFragmentationMartingales.Proofs.C67.ReflectionLaplace
public import GrowthFragmentationMartingales.Proofs.C67.ReflectionCutData
public import GrowthFragmentationMartingales.Proofs.C67.ReflectionRows
public import GrowthFragmentationMartingales.Proofs.C67.ReflectionReassembly
public import GrowthFragmentationMartingales.Proofs.C67.ReflectionCutLaw
public import GrowthFragmentationMartingales.Proofs.C67.ReflectionIntegrate
public import GrowthFragmentationMartingales.Proofs.C67.ReflectionTransport
public import GrowthFragmentationMartingales.Proofs.C67.ReflectionContraction
public import GrowthFragmentationMartingales.Proofs.C67.ReflectionAtom
public import GrowthFragmentationMartingales.Proofs.C67.ReflectionHistoryLaw
public import GrowthFragmentationMartingales.Proofs.C67.Admissible
public import GrowthFragmentationMartingales.Proofs.C67.Smoothing
public import GrowthFragmentationMartingales.Proofs.C67.DaughterMoments
public import GrowthFragmentationMartingales.Proofs.C67.AreaSmoothingLaw
public import GrowthFragmentationMartingales.Proofs.C67.AreaLaplace
public import GrowthFragmentationMartingales.Proofs.ExistsKappaThetaCell

/-!
# Proof of `Corollary6_7`

Proof plan for Corollary 6.7 (`cor:area`).

1. Use public enumeration, filling, and driver APIs for the endpoint and
   the mean comparison. Obtain probability laws `P` of the form
   `(P : Measure ℝ) = reciprocalBias ρ 1` as the limits
   `Tendsto (normalizedVolume hq) atTop (𝓝 P)` and, at the endpoint,
   `Tendsto normalizedTriangleVolume atTop (𝓝 P)`. The candidate
   `stableAreaLaw ρ` has mass one and mean one.

2. At a deterministic horizon of the stopped largest-only run, use
   `disk_closed_filling_mixture_le` for bipartite disks and
   `triangle_closed_filling_volume_le` for the triangulation fibres.
   These compare the increasing test of the sum of frozen volumes to
   the same test of the whole disk. The replay theorem gives one exhaustive
   bipartite algorithm with the same locally largest path, so apply
   `tendstoInLaw_stoppedDiskPerimeter (h66 : Proposition6_6)`.
   In the triangulation case, apply the marked transition law to
   `isLargestCycleChain_trianglePolicy (hp : 1 ≤ p) :
     IsLargestCycleChain (boltzmann p) p (trianglePerimeterObservation p)`.
   Proposition 9 then gives `tendstoInLaw_stoppedTrianglePerimeter`.

3. On the coupled bipartite paths, use `tendsto_frozen_disk_volumeLaw`:
   for finitely many distinct positive live drops before a horizon,
   `∃ d P, (P : Measure ℝ) = reciprocalBias ρ 1 ∧ … ∧
     Tendsto (fun n => weightedVolumeLaw (fun j => ((d n j : ℝ) / ((n : ℝ) + 1)) ^ (θ + 1 / 2))
       (fun j => normalizedVolume hq (d n j - 1))) atTop (𝓝 …)`.
   Each selected perimeter comes from a distinct hole in the same stopped
   frontier. The endpoint analogue is `tendsto_frozen_triangle_volumeLaw`.
   Use `weightedVolumeLaw_tail_le_of_embedding` to compare each selected
   sum with the full frontier kernel. Integrate the upper bound along
   the stopped histories. Use the countable support of the exact
   discrete paths in `integrated_volume_tail_le_of_countably_supported_paths`.
   The resulting finite bounds are `disk_ranked_volume_tail_le` and
   `triangle_ranked_volume_tail_le`. Increase the horizons and rank
   sets using `smoothing_tail_of_ranked_volume_tails`. This gives
   `∀ r, areaSmoothingLaw μ W (stableAreaLaw ρ) (Set.Ioi r) ≤
      stableAreaLaw ρ (Set.Ioi r)`.

4. Use `area_smoothing_targets_of_tail` for the two mean-one fixed points
   and the strictly contracting power moment. Apply
   `areaLaplaceDiscrepancy_smoothing_le` and
   `smoothing_discrepancy_eq_zero` in `area_law_of_tail` to identify
   `μ.map G = stableAreaLaw ρ`. Use `lintegral_genLimit_of_area_law`
   for the integral form of the conclusion. Together these prove
   `area_law_of_kappaThetaCell (h66 : Proposition6_6)`.

5. Under a common cumulant, `map_splitRatios_eq_of_kappaTheta` gives
   equality of the unordered split intensities and
   `symmetric_data_eq_of_kappaTheta` identifies the Gaussian component
   and the drift in the common shifted representation. The Lévy
   pushforward is `map_largestLogRatio_eq_of_kappaThetaCell`, and the
   corresponding compensation identity is `drift_eq_of_largestLogRatio`.
   Construct two drivers on the common residual path and finite marked
   clock with `exists_reflected_drivers`:
   `∃ Q M, 0 < r ∧ J = ENNReal.ofReal r • (M : Measure ℝ) ∧
     IsDriver B … Q ∧ IsDriver c … (Q.prod (markedSwitchLaw M)) ∧
     IsDriver cL … (Q.prod (markedSwitchLaw M))`.
   Use `homogeneous_firstReflection_split` and `firstReflection_swap_ratios`
   to identify the two sizes at the cut, and `map_firstReflection_restart`
   to replace the tail with an independent sample. Apply
   `lintegral_assemble_before_reflection` and `lintegral_assemble_after_reflection`
   to put the ordinary births in common prefix ranks and draw independent
   daughter rows. Use `reflectionMass_scale` for the homogeneous mass identity
   `reflectionMass q x t D = reflectionPower q x * reflectionMass q 1 t D`.
   Use `rootAssemblyMass_rootRows` to identify a full array observation
   with its root and daughter rows, and `map_reflectionRootRows` to split
   their law as `(μ.map (drivingArray h)).map reflectionRootRows = K.prod N`.
   Prove the conditional equality `lintegral_cutAssemblyMass` separately
   before and after the first cut, then integrate the restarted root law.
   Interpret the cut by the measure identity
   `ν.map (reflectionMass q 1 t) =
     (K.prod (Measure.infinitePi fun _ : ℕ => ν)).map
       (Function.uncurry (reflectionCutMass q t))`, with `K` the law of
   the stopped residual path, mark and cut age. Use
   `lintegral_reflectionCutMass_reflect` to exchange the two continuation rows.
   With this common kernel, `reflectionLaplace_cut` gives
   `F t l = ∫ p, A t l p * ∏' i, F (u t p i) (l * w t p i) ∂K`.
   At the lower root, `reflectionCut_mean` identifies the expected
   continuation weight as one minus the retained mother's expected weight.
   Use `reflectionAtom_uniform_pos` on a bounded horizon, then apply
   `map_reflectionMass_eq_of_cut` for finite-horizon
   uniqueness and obtain
   `μ.map (fun w => popSum 0 1 (ξ w) (ζ w) q t) =
     μL.map (fun w => popSum 0 1 (ξL w) (ζL w) q t)`.
   Apply `map_genLimit_eq_of_homogeneous_marginals (h37 : Theorem3_7)`
   to these laws at each `n : ℕ`.

6. The assembly with a supplied population-law equality is
   `corollary6_7_of_population_transport`. Discharge that equality
   to obtain `corollary6_7_of : Proposition6_6 → Theorem3_7 → Corollary6_7`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace GrowthFragmentationMartingales.C67

private theorem tendsto_integral_homogeneous_genLimit (h37 : Theorem3_7)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {ωm ωp : ℝ} (ha : c.IsAdmissible ωp)
    (hm : c.IsLowerRoot ωm ωp) (α : ℝ) (f : ℝ≥0∞ →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ w, f (popSum 0 1 (ξ w) (ζ w) ωm n) ∂μ) atTop
      (𝓝 (∫ w, f (genLimit α 1 (ξ w) (ζ w) ωm) ∂μ)) := by
  let := (h.isDriver []).isProbabilityMeasure
  obtain ⟨A, _, hA⟩ := existsAreaMeasure_proof c ωp ωm 0 1 ha hm zero_lt_one Ω μ ξ ζ h
  have he := ((h37 c ωp ωm 0 1 ha hm zero_lt_one Ω μ ξ ζ h A hA).2 le_rfl).2.2
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.measurable.comp (N26.measurable_popSum h 0 1 ωm n)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun w => f.norm_coe_le_norm _) ?_
  filter_upwards [he, ae_genLimit_index_eq h α 0 1 ωm] with w hw hw'
  rw [hw']
  have hn : Tendsto (fun n : ℕ => (n : ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop
  exact f.continuous.continuousAt.tendsto.comp (hw.comp hn)

/-- One-time laws of the homogeneous population sums at the integer
times suffice for area-law transport. -/
theorem map_genLimit_eq_of_homogeneous_marginals (h37 : Theorem3_7)
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {c c' : Characteristics}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ξ' : Ω' → Ulam → Path} {ζ' : Ω' → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) (h' : IsCellDriving c' ξ' ζ' μ')
    {ωm ωp : ℝ} (ha : c.IsAdmissible ωp) (ha' : c'.IsAdmissible ωp)
    (hm : c.IsLowerRoot ωm ωp) (hm' : c'.IsLowerRoot ωm ωp)
    (hlaw : ∀ n : ℕ, μ.map (fun w => popSum 0 1 (ξ w) (ζ w) ωm n) =
      μ'.map (fun w => popSum 0 1 (ξ' w) (ζ' w) ωm n)) (α α' : ℝ) :
    μ.map (fun w => genLimit α 1 (ξ w) (ζ w) ωm) =
      μ'.map (fun w => genLimit α' 1 (ξ' w) (ζ' w) ωm) := by
  let := (h.isDriver []).isProbabilityMeasure
  let := (h'.isDriver []).isProbabilityMeasure
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (N26.measurable_genLimit h α 1 ωm).aemeasurable
    f.continuous.measurable.aestronglyMeasurable,
    integral_map (N26.measurable_genLimit h' α' 1 ωm).aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
  have he (n : ℕ) : (∫ w, f (popSum 0 1 (ξ w) (ζ w) ωm n) ∂μ) =
      ∫ w, f (popSum 0 1 (ξ' w) (ζ' w) ωm n) ∂μ' := by
    rw [← integral_map (N26.measurable_popSum h 0 1 ωm n).aemeasurable
      f.continuous.measurable.aestronglyMeasurable,
      ← integral_map (N26.measurable_popSum h' 0 1 ωm n).aemeasurable
        f.continuous.measurable.aestronglyMeasurable, hlaw n]
  exact tendsto_nhds_unique (tendsto_integral_homogeneous_genLimit h37 h ha hm α f)
    ((tendsto_integral_homogeneous_genLimit h37 h' ha' hm' α' f).congr (fun n => (he n).symm))

/-- The population transport is immediate when no negative jump
requires exchanging the mother and daughter. -/
theorem map_homogeneous_popSum_eq_of_no_reflected_jumps {θ : ℝ} (hθ : 1 / 2 < θ)
    {c cL : Characteristics}
    (hκ : ∀ q ∈ Ioo θ (2 * θ + 1), c.kappa q = (kappaTheta θ q : EReal))
    (hL : IsKappaThetaCell θ cL) (hJ : c.levy (Iio (-Real.log 2)) = 0)
    {Ω ΩL : Type} [MeasurableSpace Ω] [MeasurableSpace ΩL]
    {μ : Measure Ω} {μL : Measure ΩL}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ξL : ΩL → Ulam → Path} {ζL : ΩL → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) (hcL : IsCellDriving cL ξL ζL μL) (q : ℝ) (t : ℝ≥0) :
    μ.map (fun w => popSum 0 1 (ξ w) (ζ w) q t) =
      μL.map (fun w => popSum 0 1 (ξL w) (ζL w) q t) := by
  cases eq_of_no_reflected_jumps hθ hκ hL hJ
  have he := map_popSum_eq_of_isCellDriving h hcL 0 1 q (fun _ : Unit => t)
  have he' := congrArg (Measure.map (fun f : Unit → ℝ≥0∞ => f ())) he
  rw [Measure.map_map (measurable_pi_apply ()) (Measurable.of_eval fun _ =>
    N26.measurable_popSum h 0 1 q t),
    Measure.map_map (measurable_pi_apply ()) (Measurable.of_eval fun _ =>
      N26.measurable_popSum hcL 0 1 q t)] at he'
  exact he'

/-- Equality in law of the homogeneous population observations transfers
the area law from the locally largest representation to the given one. -/
theorem area_law_of_homogeneous_transport (h66 : Proposition6_6) (h37 : Theorem3_7)
    {θ : ℝ} (hθ : θ ∈ Ioc (1 / 2 : ℝ) (3 / 2))
    {c cL : Characteristics}
    (hκ : ∀ q ∈ Ioo θ (2 * θ + 1), c.kappa q = (kappaTheta θ q : EReal))
    (hL : IsKappaThetaCell θ cL)
    {Ω ΩL : Type} [MeasurableSpace Ω] [MeasurableSpace ΩL]
    {μ : Measure Ω} {μL : Measure ΩL}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ξL : ΩL → Ulam → Path} {ζL : ΩL → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) (hcL : IsCellDriving cL ξL ζL μL)
    (hlaw : ∀ n : ℕ, μ.map (fun w => popSum 0 1 (ξ w) (ζ w) (θ + 1 / 2) n) =
      μL.map (fun w => popSum 0 1 (ξL w) (ζL w) (θ + 1 / 2) n))
    {ρ : Measure ℝ} (hρ : IsPositiveStable (1 / (θ + 1 / 2)) ρ) (α : ℝ) :
    μ.map (fun w => genLimit α 1 (ξ w) (ζ w) (θ + 1 / 2)) = stableAreaLaw ρ := by
  obtain ⟨ha, hm⟩ := admissible_of_kappaTheta (h.isDriver []) hθ.1 hκ
  obtain ⟨haL, hmL⟩ := admissible_of_kappaTheta (hcL.isDriver []) hθ.1 hL.2.2
  exact (map_genLimit_eq_of_homogeneous_marginals h37 h hcL ha haL hm hmL hlaw α 0).trans
    (area_law_of_kappaThetaCell h66 hθ hL hcL hρ 0)

/-- Corollary 6.7 follows once the homogeneous population-law transport
for arbitrary realizations of the cumulant has been established. -/
theorem corollary6_7_of_population_transport (h66 : Proposition6_6) (h37 : Theorem3_7)
    (htransport : ∀ θ ∈ Ioc (1 / 2 : ℝ) (3 / 2), ∀ c cL : Characteristics,
      (∀ q ∈ Ioo θ (2 * θ + 1), c.kappa q = (kappaTheta θ q : EReal)) →
      IsKappaThetaCell θ cL →
      ∀ (Ω ΩL : Type) [MeasurableSpace Ω] [MeasurableSpace ΩL]
        (μ : Measure Ω) (μL : Measure ΩL)
        (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞)
        (ξL : ΩL → Ulam → Path) (ζL : ΩL → Ulam → ℝ≥0∞),
      IsCellDriving c ξ ζ μ → IsCellDriving cL ξL ζL μL →
      ∀ n : ℕ, μ.map (fun w => popSum 0 1 (ξ w) (ζ w) (θ + 1 / 2) n) =
        μL.map (fun w => popSum 0 1 (ξL w) (ζL w) (θ + 1 / 2) n)) :
    Corollary6_7 := by
  intro θ hθ c hκ α Ω mΩ μ ξ ζ h ρ hρ g hg
  obtain ⟨cL, hL⟩ := existsKappaThetaCell_proof θ hθ
  obtain ⟨ΩL, mΩL, μL, ξL, ζL, hcL⟩ := existsCellDriving_proof cL
  have hlaw := htransport θ hθ c cL hκ hL Ω ΩL μ μL ξ ζ ξL ζL h hcL
  exact lintegral_genLimit_of_area_law h α (θ + 1 / 2)
    (area_law_of_homogeneous_transport h66 h37 hθ hκ hL h hcL hlaw hρ α) hg

/-- Corollary 6.7 (cor:area). -/
theorem corollary6_7_of : Proposition6_6 → Theorem3_7 → Corollary6_7 := by
  intro h66 h37
  apply corollary6_7_of_population_transport h66 h37
  intro θ hθ c cL hκ hL Ω ΩL mΩ mΩL μ μL ξ ζ ξL ζL h hcL n
  by_cases hJ : c.levy (Iio (-Real.log 2)) = 0
  · exact map_homogeneous_popSum_eq_of_no_reflected_jumps hθ.1 hκ hL hJ h hcL _ n
  · exact map_homogeneous_popSum_eq_of_reflected_jumps hθ.1 hκ hL hJ h hcL n

end GrowthFragmentationMartingales.C67
