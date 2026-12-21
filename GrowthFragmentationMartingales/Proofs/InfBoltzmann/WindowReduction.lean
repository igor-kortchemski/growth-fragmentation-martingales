/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.CylinderTransfer

public section

open MeasureTheory Set Filter PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.UIPT
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.InfBoltzmann

/-- Finite histories with a glued window displaying every face incident to
the smaller ball can carry arbitrarily close to all of the finite law. -/
@[expose] def GluedWindowCoverage (q : ℕ → ℝ≥0) (ℓ : ℕ) (A : EdgePeelingAlgorithm) : Prop :=
  ∀ s (ε : ℝ), 0 < ε → ∃ n r, s ≤ r ∧ ∃ F : Finset (History A n ℓ),
    (∀ e ∈ F, ∃ x : allMapClasses ℓ, historyEvent A n x = e.val ∧
      (∀ d ∈ near (Quotient.out x.val).toRootedMap r, P63.IsGlued (A.explore (Quotient.out x.val) n) d) ∧
      (∀ d ∈ near (Quotient.out x.val).toRootedMap s, FaceVisible (Quotient.out x.val).toRootedMap r d)) ∧
    ∀ᶠ N in atTop, 1 - ε < (boltzmannSized q ℓ N).real (historyUnion F)

/-- Glued windows of arbitrarily high probability suffice for convergence
to a probability law on bipartite maps. -/
theorem exists_infiniteBoltzmann_of_glued_window_coverage [Nonempty BMap]
    {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (A : EdgePeelingAlgorithm) (hcover : GluedWindowCoverage q ℓ A) :
    ∃ μ : Measure BMap, IsInfiniteBoltzmann q ℓ μ := by
  classical
  have hex (s : ℕ) := exists_normalized_cylinder_limits hq A (ℓ := ℓ) s
  have hs (s : ℕ) : ∃ p : Ball s → ℝ≥0∞, (∑' b, p b = 1) ∧ ∀ b : Ball s,
      Tendsto (fun N => boltzmannSized q ℓ N (P63.mapCylinder s b.out)) atTop (𝓝 (p b)) := by
    apply hex s
    intro ε hε
    obtain ⟨n, r, hsr, F, hcert, hmass⟩ := hcover s ε hε
    refine ⟨n, F, fun e he => ?_, hmass⟩
    obtain ⟨x, hx, hg, _⟩ := hcert e he
    let m := Quotient.out x.val
    let b : Ball s := Quotient.mk (P63.allBallSetoid s) m
    have hb : b.out.toRootedMap.AgreeUpTo s m.toRootedMap :=
      Quotient.exact (s := P63.allBallSetoid s) (Quotient.out_eq b)
    refine ⟨b, fun u hu => ?_⟩
    have hu' := historyEvent_subset_cylinder A n r x hg (hx.symm ▸ hu)
    exact (agreeUpTo_equivalence s).trans hb (agreeUpTo_mono hsr hu')
  choose p hp hlim using hs
  apply exists_infiniteBoltzmann_of_cylinder_limits p hp hlim
  intro s a ha
  have hafin := ne_top_of_lt (ha.trans ENNReal.one_lt_top)
  have haR : a.toReal < 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono ENNReal.one_ne_top ha
  obtain ⟨n, r, hsr, F, hcert, hmass⟩ := hcover s (1 - a.toReal) (sub_pos.mpr haR)
  refine ⟨r, hsr, ?_⟩
  let S := Quotient.mk (P63.allBallSetoid (r + 1)) ⁻¹' closedFaceBalls s r
  have hsub : historyUnion F ⊆ S := by
    intro u hu
    obtain ⟨e, he, hu⟩ := mem_iUnion₂.mp hu
    obtain ⟨x, hx, hg, hv⟩ := hcert e he
    exact historyEvent_subset_closedFaceBalls A n hsr x hg hv (hx.symm ▸ hu)
  filter_upwards [hmass] with N hN
  have hfin : boltzmannSized q ℓ N S ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (subset_univ S)).trans
      (P63.boltzmannSized_univ_le_one q ℓ N))
  rw [sub_sub_cancel] at hN
  exact (ENNReal.toReal_le_toReal hafin hfin).mp (hN.le.trans (measureReal_mono hsub hfin))

end GrowthFragmentationMartingales.InfBoltzmann
