/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.BallDetermination

public section

open MeasureTheory Set Filter PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.UIPT
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.InfBoltzmann

/-- A finite collection of disjoint histories, viewed as an event. -/
@[expose] def historyUnion {A : EdgePeelingAlgorithm} {n ℓ : ℕ} (F : Finset (History A n ℓ)) : Set BMap :=
  ⋃ e ∈ F, e.val

private theorem measurableSet_historyUnion {A : EdgePeelingAlgorithm} {n ℓ : ℕ}
    (F : Finset (History A n ℓ)) : MeasurableSet (historyUnion F) :=
  MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun (_ : e ∈ F) =>
    measurableSet_history A n ℓ e

private theorem sized_ne_top (q : ℕ → ℝ≥0) (ℓ N : ℕ) (S : Set BMap) :
    boltzmannSized q ℓ N S ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (subset_univ S)).trans
    (P63.boltzmannSized_univ_le_one q ℓ N))

/-- The probability of a finite union of histories converges. -/
theorem tendsto_historyUnion {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {A : EdgePeelingAlgorithm} {n ℓ : ℕ} (F : Finset (History A n ℓ)) :
    ∃ a : ℝ, Tendsto (fun N => (boltzmannSized q ℓ N).real (historyUnion F)) atTop (𝓝 a) := by
  obtain ⟨p, hp⟩ := exists_history_limits hq A n ℓ
  have hp_le (e : History A n ℓ) : p e ≤ 1 :=
    le_of_tendsto' (hp e) (fun N => (measure_mono (subset_univ e.val)).trans
      (P63.boltzmannSized_univ_le_one q ℓ N))
  have hl (e : History A n ℓ) : Tendsto (fun N => (boltzmannSized q ℓ N).real e.val) atTop
      (𝓝 (p e).toReal) :=
    (ENNReal.continuousAt_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hp_le e))).tendsto.comp (hp e)
  refine ⟨∑ e ∈ F, (p e).toReal, (tendsto_finsetSum F (fun e _ => hl e)).congr ?_⟩
  intro N
  exact (measureReal_biUnion_finset (fun i _ j _ hij => history_pairwise_disjoint A n ℓ hij)
    (fun e _ => measurableSet_history A n ℓ e) (fun e _ => sized_ne_top q ℓ N e.val)).symm

/-- An event has a size-conditioned limit if, to any precision, finitely
many histories decide it and jointly carry at least that much mass. -/
theorem exists_limit_of_history_decisions {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm) {ℓ : ℕ} (S : Set BMap)
    (hcover : ∀ ε : ℝ, 0 < ε → ∃ n, ∃ F : Finset (History A n ℓ),
      (∀ e ∈ F, e.val ⊆ S ∨ e.val ⊆ Sᶜ) ∧
        ∀ᶠ N in atTop, 1 - ε < (boltzmannSized q ℓ N).real (historyUnion F)) :
    ∃ a : ℝ≥0∞, Tendsto (fun N => boltzmannSized q ℓ N S) atTop (𝓝 a) := by
  classical
  let f (N : ℕ) := (boltzmannSized q ℓ N).real S
  have hf : CauchySeq f := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨n, F, hdec, hmass⟩ := hcover (ε / 4) (by linarith)
    let G := F.filter fun e => e.val ⊆ S
    let B := historyUnion F
    let D := historyUnion G
    have hDS : D ⊆ S := by
      intro u hu
      obtain ⟨e, he, hu⟩ := mem_iUnion₂.mp hu
      exact (Finset.mem_filter.mp he).2 hu
    have hSD : S \ D ⊆ univ \ B := by
      rintro u ⟨hu, hn⟩
      refine ⟨mem_univ _, fun h => ?_⟩
      obtain ⟨e, he, h⟩ := mem_iUnion₂.mp h
      rcases hdec e he with heS | heSc
      · exact hn (mem_iUnion₂.mpr ⟨e, Finset.mem_filter.mpr ⟨he, heS⟩, h⟩)
      · exact heSc h hu
    obtain ⟨a, ha⟩ := tendsto_historyUnion hq G
    have hbound : ∀ᶠ N in atTop, dist (f N) ((boltzmannSized q ℓ N).real D) < ε / 4 := by
      filter_upwards [hmass] with N hN
      let μ := boltzmannSized q ℓ N
      have hμ : μ.real univ ≤ 1 := by
        rw [measureReal_def, ← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top (P63.boltzmannSized_univ_le_one q ℓ N)
      have hle := measureReal_mono (μ := μ) hSD (sized_ne_top q ℓ N _)
      rw [measureReal_sdiff hDS (measurableSet_historyUnion G) (sized_ne_top q ℓ N _),
        measureReal_sdiff (subset_univ B) (measurableSet_historyUnion F) (sized_ne_top q ℓ N _)] at hle
      change dist (μ.real S) (μ.real D) < ε / 4
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hDS (sized_ne_top q ℓ N S)))]
      change 1 - ε / 4 < μ.real B at hN
      linarith
    have hda : ∀ᶠ N in atTop, dist ((boltzmannSized q ℓ N).real D) a < ε / 4 :=
      (Metric.tendsto_nhds.mp ha) _ (by linarith)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hbound.and hda)
    refine ⟨N₀, fun i hi j hj => ?_⟩
    have hi' := (dist_triangle (f i) ((boltzmannSized q ℓ i).real D) a)
    have hj' := (dist_triangle (f j) ((boltzmannSized q ℓ j).real D) a)
    have hij := dist_triangle_right (f i) (f j) a
    have hbi := hN₀ i hi
    have hbj := hN₀ j hj
    linarith [hbi.1, hbi.2, hbj.1, hbj.2]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hf
  refine ⟨ENNReal.ofReal a, (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ha).congr ?_⟩
  intro N
  exact ENNReal.ofReal_toReal (sized_ne_top q ℓ N S)

/-- Tightness in finite unions of histories that determine a radius gives
both pointwise convergence and total mass one at that radius. -/
theorem exists_normalized_cylinder_limits {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (A : EdgePeelingAlgorithm) {ℓ : ℕ} (r : ℕ)
    (hcover : ∀ ε : ℝ, 0 < ε → ∃ n, ∃ F : Finset (History A n ℓ),
      (∀ e ∈ F, ∃ b : Ball r, e.val ⊆ P63.mapCylinder r b.out) ∧
        ∀ᶠ N in atTop, 1 - ε < (boltzmannSized q ℓ N).real (historyUnion F)) :
    ∃ p : Ball r → ℝ≥0∞, (∑' b, p b = 1) ∧ ∀ b : Ball r,
      Tendsto (fun N => boltzmannSized q ℓ N (P63.mapCylinder r b.out)) atTop (𝓝 (p b)) := by
  classical
  let C (b : Ball r) := P63.mapCylinder r b.out
  have hd : Pairwise fun i j : Ball r => Disjoint (C i) (C j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro u hi hj
    apply hij
    exact (Quotient.out_eq i).symm.trans ((Quotient.sound (s := P63.allBallSetoid r)
      ((agreeUpTo_equivalence r).trans hi ((agreeUpTo_equivalence r).symm hj))).trans (Quotient.out_eq j))
  have hex (b : Ball r) : ∃ t, Tendsto (fun N => boltzmannSized q ℓ N (C b)) atTop (𝓝 t) := by
    apply exists_limit_of_history_decisions hq A (C b)
    intro ε hε
    obtain ⟨n, F, hdec, hm⟩ := hcover ε hε
    refine ⟨n, F, fun e he => ?_, hm⟩
    obtain ⟨j, hj⟩ := hdec e he
    by_cases hjb : j = b
    · exact Or.inl (hjb ▸ hj)
    · exact Or.inr (hj.trans (Set.disjoint_left.mp (hd hjb)))
  choose p hp using hex
  refine ⟨p, ?_, hp⟩
  have hsum (G : Finset (Ball r)) (N : ℕ) :
      boltzmannSized q ℓ N (⋃ b ∈ G, C b) =
        ∑ b ∈ G, boltzmannSized q ℓ N (C b) :=
    measure_biUnion_finset (fun _ _ _ _ hij => hd hij) (fun b _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨r, b.out, rfl⟩)
  have ht (G : Finset (Ball r)) :
      Tendsto (fun N => ∑ b ∈ G, boltzmannSized q ℓ N (C b)) atTop (𝓝 (∑ b ∈ G, p b)) :=
    tendsto_finsetSum G (fun b _ => hp b)
  apply le_antisymm
  · rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro G
    apply le_of_tendsto' (ht G)
    intro N
    rw [← hsum]
    exact (measure_mono (subset_univ _)).trans (P63.boltzmannSized_univ_le_one q ℓ N)
  · apply le_of_forall_lt_imp_le_of_dense
    intro t ht1
    have htfin := ne_top_of_lt (ht1.trans ENNReal.one_lt_top)
    have htR : t.toReal < 1 := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_strict_mono ENNReal.one_ne_top ht1
    obtain ⟨n, F, hdec, hm⟩ := hcover (1 - t.toReal) (sub_pos.mpr htR)
    choose b hb using hdec
    let G := F.attach.image (fun e : F => b e.val e.property)
    have hsub : historyUnion F ⊆ ⋃ j ∈ G, C j := by
      intro u hu
      obtain ⟨e, he, hu⟩ := mem_iUnion₂.mp hu
      exact mem_iUnion₂.mpr ⟨b e he, Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩, hb e he hu⟩
    have hw : ∀ᶠ N in atTop, t ≤ ∑ j ∈ G, boltzmannSized q ℓ N (C j) := by
      filter_upwards [hm] with N hN
      rw [sub_sub_cancel] at hN
      rw [← hsum]
      have h := hN.le.trans (measureReal_mono hsub (sized_ne_top q ℓ N _))
      exact ENNReal.toReal_le_toReal htfin (sized_ne_top q ℓ N _) |>.mp h
    exact (ge_of_tendsto (ht G) hw).trans (ENNReal.sum_le_tsum G)

end GrowthFragmentationMartingales.InfBoltzmann
