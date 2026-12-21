/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.Projective

public section

open MeasureTheory Set Filter PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.UIPT
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.InfBoltzmann

private theorem cylinder_eq_ball_fiber (r : ℕ) (b : Ball r) :
    P63.mapCylinder r b.out = Quotient.mk (P63.allBallSetoid r) ⁻¹' {b} := by
  ext m
  change b.out.toRootedMap.AgreeUpTo r m.toRootedMap ↔ Quotient.mk (P63.allBallSetoid r) m = b
  have he : b.out.toRootedMap.AgreeUpTo r m.toRootedMap ↔
      Quotient.mk (P63.allBallSetoid r) b.out = Quotient.mk (P63.allBallSetoid r) m :=
    ⟨fun h => Quotient.sound (s := P63.allBallSetoid r) h,
      fun h => Quotient.exact (s := P63.allBallSetoid r) h⟩
  rw [he, Quotient.out_eq, eq_comm]

private theorem measure_ball_partition (μ : Measure BMap) (r : ℕ) (S : Set (Ball r)) :
    μ (Quotient.mk (P63.allBallSetoid r) ⁻¹' S) =
      ∑' b, S.indicator (fun a => μ (P63.mapCylinder r a.out)) b := by
  classical
  let G (a : Ball r) := P63.mapCylinder r a.out
  have hG (a : Ball r) : G a = Quotient.mk (P63.allBallSetoid r) ⁻¹' {a} :=
    cylinder_eq_ball_fiber r a
  have hd : Pairwise fun i j : S => Disjoint (G i.val) (G j.val) := by
    intro i j hij
    rw [hG, hG]
    apply Set.disjoint_left.mpr
    intro m hm hn
    exact hij (Subtype.ext ((Set.mem_singleton_iff.mp hm).symm.trans (Set.mem_singleton_iff.mp hn)))
  have he : Quotient.mk (P63.allBallSetoid r) ⁻¹' S = ⋃ a : S, G a.val := by
    ext m
    simp only [mem_preimage, mem_iUnion, hG, mem_singleton_iff]
    exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨a, ha⟩ => ha.symm ▸ a.property⟩
  rw [he, measure_iUnion hd]
  · exact tsum_subtype S (fun a => μ (G a))
  · intro a
    exact MeasurableSpace.measurableSet_generateFrom ⟨r, a.val.out, rfl⟩

private theorem tendsto_sized_ball_event {q : ℕ → ℝ≥0} {ℓ r : ℕ} (p : Ball r → ℝ≥0∞)
    (hmass : ∑' b, p b = 1)
    (hlim : ∀ b : Ball r,
      Tendsto (fun N => boltzmannSized q ℓ N (P63.mapCylinder r b.out)) atTop (𝓝 (p b)))
    (S : Set (Ball r)) :
    Tendsto (fun N => boltzmannSized q ℓ N (Quotient.mk (P63.allBallSetoid r) ⁻¹' S)) atTop
      (𝓝 (∑' b, S.indicator p b)) := by
  have hsum (N : ℕ) : (∑' b : Ball r, boltzmannSized q ℓ N (P63.mapCylinder r b.out)) ≤ 1 := by
    have hu := measure_ball_partition (boltzmannSized q ℓ N) r univ
    rw [preimage_univ, indicator_univ] at hu
    rw [← hu]
    exact P63.boltzmannSized_univ_le_one q ℓ N
  have ht := tendsto_tsum_indicator_of_tendsto
    (fun N (b : Ball r) => boltzmannSized q ℓ N (P63.mapCylinder r b.out)) p hsum hmass hlim S
  exact ht.congr (fun N => (measure_ball_partition (boltzmannSized q ℓ N) r S).symm)

/-- Normalized pointwise limits on ball classes automatically satisfy the
restriction identities, by convergence of the mass of each parent fiber. -/
theorem cylinder_limits_consistent {q : ℕ → ℝ≥0} {ℓ : ℕ} (p : ∀ r, Ball r → ℝ≥0∞)
    (hmass : ∀ r, ∑' b, p r b = 1)
    (hlim : ∀ r (b : Ball r),
      Tendsto (fun N => boltzmannSized q ℓ N (P63.mapCylinder r b.out)) atTop (𝓝 (p r b))) :
    ∀ r b, p r b = ∑' a, {a : Ball (r + 1) | ballParent r a = b}.indicator (p (r + 1)) a := by
  intro r b
  have ht := tendsto_sized_ball_event (p (r + 1)) (hmass (r + 1)) (hlim (r + 1))
    {a | ballParent r a = b}
  have he : Quotient.mk (P63.allBallSetoid (r + 1)) ⁻¹'
      {a | ballParent r a = b} = P63.mapCylinder r b.out := by
    rw [cylinder_eq_ball_fiber]
    rfl
  rw [he] at ht
  exact tendsto_nhds_unique (hlim r b) ht

/-- Normalized cylinder limits extend to a probability law on coherent
sequences of balls. -/
theorem exists_ball_law_of_cylinder_limits [Nonempty BMap] {q : ℕ → ℝ≥0} {ℓ : ℕ}
    (p : ∀ r, Ball r → ℝ≥0∞) (hmass : ∀ r, ∑' b, p r b = 1)
    (hlim : ∀ r (b : Ball r),
      Tendsto (fun N => boltzmannSized q ℓ N (P63.mapCylinder r b.out)) atTop (𝓝 (p r b))) :
    ∃ ν : Measure BallPath, IsProbabilityMeasure ν ∧ ∀ r b, ν {x | x.val r = b} = p r b := by
  let (r : ℕ) : Nonempty (Ball r) := ⟨Quotient.mk _ (Classical.arbitrary BMap)⟩
  exact exists_measure_of_consistent ballParent p hmass (cylinder_limits_consistent p hmass hlim)

/-- The ball classes whose radius-`r` data display all faces meeting radius `s`. -/
@[expose] def closedFaceBalls (s r : ℕ) : Set (Ball (r + 1)) :=
  {b | ∀ d ∈ near b.out.toRootedMap s, FaceVisible b.out.toRootedMap r d}

/-- If arbitrarily large fractions of each finite law have a bounded
window displaying the faces, the coherent limit law sees complete faces
almost surely. -/
theorem ae_ballsCloseFaces_of_finite_laws {q : ℕ → ℝ≥0} {ℓ : ℕ}
    (p : ∀ r, Ball r → ℝ≥0∞) (hmass : ∀ r, ∑' b, p r b = 1)
    (hlim : ∀ r (b : Ball r),
      Tendsto (fun N => boltzmannSized q ℓ N (P63.mapCylinder r b.out)) atTop (𝓝 (p r b)))
    (hwindow : ∀ s (a : ℝ≥0∞), a < 1 → ∃ r ≥ s, ∀ᶠ N in atTop,
      a ≤ boltzmannSized q ℓ N (Quotient.mk (P63.allBallSetoid (r + 1)) ⁻¹' closedFaceBalls s r))
    (ν : Measure BallPath) [IsProbabilityMeasure ν]
    (hν : ∀ r b, ν {x | x.val r = b} = p r b) :
    ∀ᵐ x ∂ν, BallsCloseFaces x := by
  classical
  unfold BallsCloseFaces
  rw [ae_all_iff]
  intro s
  let G (r : ℕ) : Set BallPath := (fun x => x.val (r + 1)) ⁻¹' closedFaceBalls s r
  let S : Set BallPath := ⋃ r : {r : ℕ // s ≤ r}, G r.val
  have hmG (r : ℕ) : MeasurableSet (G r) :=
    ((measurable_pi_apply (r + 1)).comp measurable_subtype_coe)
      (show MeasurableSet (closedFaceBalls s r) from MeasurableSpace.measurableSet_top)
  have he : {x : BallPath | ∃ r ≥ s, ∀ d ∈ near (x.val (r + 1)).out.toRootedMap s,
      FaceVisible (x.val (r + 1)).out.toRootedMap r d} = S := by
    ext x
    simp only [S, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, h⟩, fun ⟨r, h⟩ => ⟨r.val, r.property, h⟩⟩
  change {x : BallPath | ∃ r ≥ s, ∀ d ∈ near (x.val (r + 1)).out.toRootedMap s,
      FaceVisible (x.val (r + 1)).out.toRootedMap r d} ∈ ae ν
  have hmS : MeasurableSet S := MeasurableSet.iUnion fun r => hmG r.val
  rw [he, mem_ae_iff_prob_eq_one hmS]
  apply le_antisymm ((measure_mono (subset_univ S)).trans_eq measure_univ)
  apply le_of_forall_lt_imp_le_of_dense
  intro a ha
  obtain ⟨r, hr, hw⟩ := hwindow s a ha
  have hg : G r = ⋃ b : closedFaceBalls s r, {x : BallPath | x.val (r + 1) = b.val} := by
    ext x
    simp only [G, mem_preimage, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨b, hb⟩ => hb.symm ▸ b.property⟩
  have hd : Pairwise fun i j : closedFaceBalls s r =>
      Disjoint {x : BallPath | x.val (r + 1) = i.val} {x : BallPath | x.val (r + 1) = j.val} :=
    fun i j hij => Set.disjoint_left.mpr fun _ hi hj => hij (Subtype.ext (hi.symm.trans hj))
  have hG : ν (G r) = ∑' b, (closedFaceBalls s r).indicator (p (r + 1)) b := by
    rw [hg, measure_iUnion hd]
    · simp_rw [hν]
      exact tsum_subtype _ _
    · intro b
      exact ((measurable_pi_apply (r + 1)).comp measurable_subtype_coe) (measurableSet_singleton _)
  have ht := tendsto_sized_ball_event (p (r + 1)) (hmass (r + 1)) (hlim (r + 1))
    (closedFaceBalls s r)
  have hle : a ≤ ν (G r) := hG.symm ▸ ge_of_tendsto ht hw
  exact hle.trans (measure_mono (subset_iUnion (fun j : {r : ℕ // s ≤ r} => G j.val) ⟨r, hr⟩))

/-- The cylinder limits define an infinite Boltzmann law as soon as the
coherent path law displays all face cycles almost surely. -/
theorem exists_infiniteBoltzmann_of_cylinder_limits [Nonempty BMap] {q : ℕ → ℝ≥0} {ℓ : ℕ}
    (p : ∀ r, Ball r → ℝ≥0∞) (hmass : ∀ r, ∑' b, p r b = 1)
    (hlim : ∀ r (b : Ball r),
      Tendsto (fun N => boltzmannSized q ℓ N (P63.mapCylinder r b.out)) atTop (𝓝 (p r b)))
    (hwindow : ∀ s (a : ℝ≥0∞), a < 1 → ∃ r ≥ s, ∀ᶠ N in atTop,
      a ≤ boltzmannSized q ℓ N (Quotient.mk (P63.allBallSetoid (r + 1)) ⁻¹' closedFaceBalls s r)) :
    ∃ μ : Measure BMap, IsInfiniteBoltzmann q ℓ μ := by
  obtain ⟨ν, hν, hmarg⟩ := exists_ball_law_of_cylinder_limits p hmass hlim
  let : IsProbabilityMeasure ν := hν
  obtain ⟨μ, hμ, hμb⟩ := exists_map_law_of_ball_law ν
    (ae_ballsCloseFaces_of_finite_laws p hmass hlim hwindow ν hmarg)
  refine ⟨μ, hμ, fun r m => ?_⟩
  let b : Ball r := Quotient.mk (P63.allBallSetoid r) m
  have hb : b.out.toRootedMap.AgreeUpTo r m.toRootedMap :=
    Quotient.exact (s := P63.allBallSetoid r) (Quotient.out_eq b)
  have he : P63.mapCylinder r b.out = P63.mapCylinder r m := by
    ext u
    exact ⟨fun h => (agreeUpTo_equivalence r).trans ((agreeUpTo_equivalence r).symm hb) h,
      (agreeUpTo_equivalence r).trans hb⟩
  change Tendsto (fun N => boltzmannSized q ℓ N (P63.mapCylinder r m)) atTop
    (𝓝 (μ (P63.mapCylinder r m)))
  rw [← he, hμb, hmarg]
  exact hlim r b

end GrowthFragmentationMartingales.InfBoltzmann
