/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.Ranking
public import PlanarMapsGrowthFragmentations.Paths.Ell3Basic
public import PlanarMapsGrowthFragmentations.Paths.LawApprox

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

instance (p : ℝ) : CompleteSpace (EllDec p) := by
  have hc : IsClosed {x : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal (max 1 p)) |
      Antitone (x : ℕ → ℝ) ∧ ∀ i, 0 ≤ x i} := by
    rw [show {x : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal (max 1 p)) |
        Antitone (x : ℕ → ℝ) ∧ ∀ i, 0 ≤ x i} =
      (⋂ a : {a : ℕ × ℕ // a.1 ≤ a.2}, {x | x a.1.2 ≤ x a.1.1}) ∩
        ⋂ i : ℕ, {x | 0 ≤ x i} by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff]
      exact ⟨fun ⟨ha, hb⟩ => ⟨fun a => ha a.2, hb⟩,
        fun ⟨ha, hb⟩ => ⟨fun i j hij => ha ⟨(i, j), hij⟩, hb⟩⟩]
    refine (isClosed_iInter fun a => ?_).inter (isClosed_iInter fun i => ?_)
    · exact isClosed_le (lp.lipschitzWith_one_eval _ a.1.2).continuous
        (lp.lipschitzWith_one_eval _ a.1.1).continuous
    · exact isClosed_le continuous_const (lp.lipschitzWith_one_eval _ i).continuous
  exact hc.isComplete.completeSpace_coe

instance (p : ℝ) : TopologicalSpace.SeparableSpace (EllDec p) := by
  let _ := NodeB2.separableSpace_lp_real ℕ (ENNReal.ofReal (max 1 p)) ENNReal.ofReal_ne_top
  let _ : SecondCountableTopology (lp (fun _ : ℕ => ℝ) (ENNReal.ofReal (max 1 p))) :=
    UniformSpace.secondCountable_of_separable _
  change TopologicalSpace.SeparableSpace {x : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal (max 1 p)) //
    Antitone (x : ℕ → ℝ) ∧ ∀ i, 0 ≤ x i}
  infer_instance

/-- An upper bound for the removed power mass controls the outer probability of a
large ranking error uniformly over the time interval. The index type can depend on time. -/
theorem measure_rankFamily_error_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : ℝ} (hp : 1 ≤ p) {J : Ω → ℝ≥0 → Type*}
    (x z : (w : Ω) → (t : ℝ≥0) → J w t → ℝ) (M : Ω → ℝ≥0 → ℝ)
    (h : ∀ᵐ w ∂μ, ∀ t,
      (∀ j, 0 ≤ z w t j) ∧ (∀ j, z w t j ≤ x w t j) ∧
      (Summable fun j => x w t j ^ p) ∧
      (∑' j, x w t j ^ p) - (∑' j, z w t j ^ p) ≤ M w t)
    (T : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    μ {w | ∃ t ≤ T, η < dist (rankFamily p (z w t)) (rankFamily p (x w t))} ≤
      μ {w | ∃ t ≤ T, η ^ p < M w t} := by
  refine measure_mono_ae ?_
  filter_upwards [h] with w hw
  rintro ⟨t, ht, hdist⟩
  obtain ⟨hz, hle, hs, hM⟩ := hw t
  have hb := (T68.dist_rankFamily_rpow_le_of_le hp _ _ hz hle hs).trans hM
  rw [dist_comm] at hb
  exact ⟨t, ht, (Real.rpow_lt_rpow hη.le hdist (zero_lt_one.trans_le hp)).trans_le hb⟩

/-- Finite labelled population convergence passes to its decreasing ranking. -/
theorem tendstoInLaw_rankFamily_finite {J Ω Ω' : Type*} [Fintype J] [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : ℕ → Measure Ω} {ν : Measure Ω'} [∀ n, IsProbabilityMeasure (μ n)]
    [IsProbabilityMeasure ν] {p : ℝ} (hp : 1 ≤ p)
    {Y : ℕ → Ω → ℝ≥0 → J → ℝ} {Z : Ω' → ℝ≥0 → J → ℝ}
    (h : TendstoInLaw atTop μ Y ν Z)
    (hY : ∀ n, ∀ᵐ w ∂μ n, ∀ t j, 0 ≤ Y n w t j)
    (hZ : ∀ᵐ w ∂ν, ∀ t j, 0 ≤ Z w t j) :
    TendstoInLaw atTop μ (fun n w t => rankFamily p (Y n w t)) ν
      (fun w t => rankFamily p (Z w t)) := by
  have hc := h.postcomp (continuous_rankFamily_posPart (J := J) hp)
  have he {f : ℝ≥0 → J → ℝ} (hf : ∀ t j, 0 ≤ f t j) :
      (fun t => rankFamily p fun j => max 0 (f t j)) = fun t => rankFamily p (f t) :=
    funext fun t => congrArg (rankFamily p) (funext fun j => max_eq_right (hf t j))
  refine ⟨fun n => ⟨((hc.aePath n).congr ((hY n).mono fun _ => he)).1, aemeasurable_const⟩,
    ⟨(hc.aePath_limit.congr (hZ.mono fun _ => he)).1, aemeasurable_const⟩,
    fun n => ((hc.aePath n).congr ((hY n).mono fun _ => he)).2,
    (hc.aePath_limit.congr (hZ.mono fun _ => he)).2, ?_⟩
  intro Φ hΦ hΦb hΦc
  have hlim := hc.2.2.2.2 Φ hΦ hΦb hΦc
  have hleft (n : ℕ) :
      (∫ w, Φ ((fun t => rankFamily p fun j => max 0 (Y n w t j)), ()) ∂μ n) =
        ∫ w, Φ ((fun t => rankFamily p (Y n w t)), ()) ∂μ n :=
    integral_congr_ae ((hY n).mono fun _ hw => congrArg (fun f => Φ (f, ())) (he hw))
  have hright :
      (∫ w, Φ ((fun t => rankFamily p fun j => max 0 (Z w t j)), ()) ∂ν) =
        ∫ w, Φ ((fun t => rankFamily p (Z w t)), ()) ∂ν :=
    integral_congr_ae (hZ.mono fun _ hw => congrArg (fun f => Φ (f, ())) (he hw))
  rw [hright] at hlim
  exact hlim.congr hleft

/-- Convergence together for ranked populations with time-dependent sets of labels.
Each truncated family uses the full set of present labels with removed pieces set to zero.
The two probability bounds use only the power mass removed by the truncation. -/
theorem tendstoInLaw_rankFamily_of_cutoffs {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : ℕ → Measure Ω} {ν : Measure Ω'} [∀ n, IsProbabilityMeasure (μ n)]
    [IsProbabilityMeasure ν] {p : ℝ} (hp : 1 ≤ p)
    {J : ℕ → Ω → ℝ≥0 → Type*} {K : Ω' → ℝ≥0 → Type*}
    (x : (n : ℕ) → (w : Ω) → (t : ℝ≥0) → J n w t → ℝ)
    (z : (w : Ω') → (t : ℝ≥0) → K w t → ℝ)
    (x' : ℕ → (n : ℕ) → (w : Ω) → (t : ℝ≥0) → J n w t → ℝ)
    (z' : ℕ → (w : Ω') → (t : ℝ≥0) → K w t → ℝ)
    (M : ℕ → ℕ → Ω → ℝ≥0 → ℝ) (N : ℕ → Ω' → ℝ≥0 → ℝ)
    (hX : ∀ n, AEPath (μ n) fun w t => rankFamily p (x n w t))
    (hZ : AEPath ν fun w t => rankFamily p (z w t))
    (hcut : ∀ k, TendstoInLaw atTop μ (fun n w t => rankFamily p (x' k n w t)) ν
      (fun w t => rankFamily p (z' k w t)))
    (hx : ∀ k n, ∀ᵐ w ∂μ n, ∀ t,
      (∀ j, 0 ≤ x' k n w t j) ∧ (∀ j, x' k n w t j ≤ x n w t j) ∧
      (Summable fun j => x n w t j ^ p) ∧
      (∑' j, x n w t j ^ p) - (∑' j, x' k n w t j ^ p) ≤ M k n w t)
    (hz : ∀ k, ∀ᵐ w ∂ν, ∀ t,
      (∀ j, 0 ≤ z' k w t j) ∧ (∀ j, z' k w t j ≤ z w t j) ∧
      (Summable fun j => z w t j ^ p) ∧
      (∑' j, z w t j ^ p) - (∑' j, z' k w t j ^ p) ≤ N k w t)
    (hM : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun k => limsup (fun n => μ n {w | ∃ t ≤ T, ε < M k n w t}) atTop) atTop (𝓝 0))
    (hN : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun k => ν {w | ∃ t ≤ T, ε < N k w t}) atTop (𝓝 0)) :
    TendstoInLaw atTop μ (fun n w t => rankFamily p (x n w t)) ν
      (fun w t => rankFamily p (z w t)) := by
  refine tendstoInLawJoint_of_approx (m := atTop) hX (fun _ => aemeasurable_const)
    hZ aemeasurable_const hcut ?_ ?_ ?_ ?_
  · intro T η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hM T (η ^ p) (Real.rpow_pos_of_pos hη _)) (fun _ => zero_le) fun k => ?_
    exact limsup_le_limsup (Eventually.of_forall fun n =>
      measure_rankFamily_error_le (μ n) hp _ _ _ (hx k n) T hη)
  · intro η hη
    have hz' : limsup (fun _ : ℕ => (0 : ℝ≥0∞)) atTop = 0 := limsup_const_bot
    simp [hη.not_gt, hz']
  · intro T η hη
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hN T (η ^ p) (Real.rpow_pos_of_pos hη _)) (fun _ => zero_le) fun k =>
        measure_rankFamily_error_le ν hp _ _ _ (hz k) T hη
  · intro η hη
    simp [hη.not_gt]

end GrowthFragmentationMartingales.T68R
