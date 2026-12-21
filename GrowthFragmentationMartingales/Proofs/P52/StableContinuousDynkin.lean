/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StableContinuousStop

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology ZeroAtInfty
open BGW.Skorokhod BGW.StableTrees BGW.Probability.Feller BGW.Probability.Levy

namespace GrowthFragmentationMartingales.P52

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Path} {θ ρ C : ℝ}

private theorem stableAlive_eventually_right (hX : IsStableProcess θ ρ C X μ)
    (z : ℝ) (s : ℝ≥0) (w : Ω) :
    ∀ᶠ t in 𝓝[>] s, w ∈ stableAlive hX z t ↔ w ∈ stableAlive hX z s := by
  let p := stableCadlagPath hX w
  have ha (t : ℝ≥0) : w ∈ stableAlive hX z t ↔ -z < runningInfLoc p t := by
    change 0 < z + runningInfLoc p t ↔ _
    constructor <;> intro hh <;> linarith
  by_cases hw : w ∈ stableAlive hX z s
  · obtain ⟨b, hb, hbs⟩ := exists_between ((ha s).mp hw)
    have hval : b < p.1 s := hbs.trans_le (runningInfLoc_le_eval p s ⟨s, le_rfl⟩)
    have he : ∀ᶠ t in 𝓝[>] s, b < p.1 t :=
      (p.2.isRightContinuous s).eventually (isOpen_Ioi.mem_nhds hval)
    obtain ⟨u, hsu, hu⟩ := (nhdsGT_basis s).mem_iff.mp he
    filter_upwards [Ioo_mem_nhdsGT hsu] with t ht
    refine iff_of_true ((ha t).mpr (hb.trans_le (le_runningInfLoc p t fun r => ?_))) hw
    by_cases hrs : (r : ℝ≥0) ≤ s
    · exact hbs.le.trans (runningInfLoc_le_eval p s ⟨r, hrs⟩)
    · exact (hu ⟨lt_of_not_ge hrs, r.2.trans_lt ht.2⟩).le
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine iff_of_false (fun h => hw ((ha s).mpr ?_)) hw
    exact ((ha t).mp h).trans_le (runningInfLoc_antitone p ht.le)

theorem measurable_stableAlive_joint (hX : IsStableProcess θ ρ C X μ) (z : ℝ) :
    MeasurableSet {p : ℝ≥0 × Ω | p.2 ∈ stableAlive hX z p.1} :=
  measurableSet_lt measurable_const ((measurable_stable_inf_joint hX).const_add z)

theorem measurable_stableValue_joint (hX : IsStableProcess θ ρ C X μ) (x : ℝ) :
    Measurable (fun p : ℝ≥0 × Ω => x + X p.2 p.1) :=
  (DLoc.measurable_eval₂.comp (((measurable_stableCadlagPath hX).comp measurable_snd).prodMk
    measurable_fst)).const_add x

/-- The expected test on the killed row is measurable and right-continuous in time. -/
theorem stableLiveIntegral_regular (hX : IsStableProcess θ ρ C X μ) (z x : ℝ)
    (g : C₀(ℝ, ℝ)) :
    let F (t : ℝ≥0) := ∫ w in stableAlive hX z t, g (x + X w t) ∂μ
    Measurable F ∧ IsRightContinuous F ∧ ∀ t, ‖F t‖ ≤ ‖g‖ := by
  let := hX.isProbabilityMeasure
  let F (t : ℝ≥0) := ∫ w in stableAlive hX z t, g (x + X w t) ∂μ
  let J (t : ℝ≥0) (w : Ω) := (stableAlive hX z t).indicator (fun u => g (x + X u t)) w
  have hJ : Measurable (fun p : ℝ≥0 × Ω => J p.1 p.2) :=
    (g.continuous.measurable.comp (measurable_stableValue_joint hX x)).indicator
      (measurable_stableAlive_joint hX z)
  have he (t : ℝ≥0) : F t = ∫ w, J t w ∂μ :=
    (integral_indicator (measurableSet_stableAlive hX z t)).symm
  have hb (t : ℝ≥0) (w : Ω) : ‖J t w‖ ≤ ‖g‖ := by
    unfold J
    by_cases hw : w ∈ stableAlive hX z t
    · rw [indicator_of_mem hw]
      exact g.toBCF.norm_coe_le_norm _
    · rw [indicator_of_notMem hw, norm_zero]
      exact norm_nonneg _
  change Measurable F ∧ IsRightContinuous F ∧ ∀ t, ‖F t‖ ≤ ‖g‖
  refine ⟨?_, ?_, ?_⟩
  · rw [show F = (fun t => ∫ w, J t w ∂μ) from funext he]
    exact hJ.stronglyMeasurable.integral_prod_right'.measurable
  · intro s
    have hl : Tendsto (fun t => ∫ w, J t w ∂μ) (𝓝[>] s) (𝓝 (∫ w, J s w ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖)
        (Eventually.of_forall fun t => (hJ.comp measurable_prodMk_left).aestronglyMeasurable)
        (Eventually.of_forall fun t => ae_of_all _ (hb t)) (integrable_const _) ?_
      refine ae_of_all _ fun w => ?_
      by_cases hw : w ∈ stableAlive hX z s
      · have ht := ((hX.cadlag w).isRightContinuous s).tendsto.const_add x
        have hgoal := g.continuous.continuousAt.tendsto.comp ht
        rw [show J s w = g (x + X w s) from indicator_of_mem hw _]
        refine hgoal.congr' ?_
        filter_upwards [stableAlive_eventually_right hX z s w] with t ht'
        change g (x + X w t) = J t w
        exact (indicator_of_mem (ht'.mpr hw) (fun u : Ω => g (x + X u t))).symm
      · rw [show J s w = 0 from indicator_of_notMem hw _]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [stableAlive_eventually_right hX z s w] with t ht'
        exact (indicator_of_notMem (mt ht'.mp hw) (fun u : Ω => g (x + X u t))).symm
    change Tendsto F (𝓝[>] s) (𝓝 (F s))
    rw [show F = (fun t => ∫ w, J t w ∂μ) from funext he]
    exact hl
  · intro t
    rw [he]
    simpa using norm_integral_le_of_norm_le_const (ae_of_all (μ := μ) (hb t))

/-- The stopped Dynkin identity obtained from uniform grids for smooth tests of the
actual stable process, with a finite horizon and a lower barrier. -/
theorem stable_continuous_dynkin (hX : IsStableProcess θ ρ C X μ) (hθ : 0 < θ)
    (hC : 0 < C) (hphase : |θ * (1 / 2 - ρ)| < 1 / 2)
    (S : C0FellerSemigroup ℝ) (hS : ∀ t f x, S.op t f x = ∫ ω, f (x + X ω t) ∂μ)
    (A : C₀(ℝ, ℝ) → C₀(ℝ, ℝ)) (hA : IsGeneratorCoreOn S A levyCore)
    {f : C₀(ℝ, ℝ)} (hf : f ∈ levyCore) {x a : ℝ} (hax : a < x) (T : ℝ≥0) :
    (∫ w, f (x + X w (stableCappedPassage hX x a T w)) ∂μ) =
      f x + ∫ t in Ioc (0 : ℝ) (T : ℝ),
        (∫ w in stableAlive hX (x - a) t.toNNReal, A f (x + X w t.toNNReal) ∂μ) := by
  let := hX.isProbabilityMeasure
  by_cases hT : T = 0
  · subst T
    have he (w : Ω) : stableCappedPassage hX x a 0 w = 0 :=
      le_antisymm (stableCappedPassage_le hX x a 0 w) zero_le
    simp [he, hX.zero, integral_const]
  have hT' : 0 < T := pos_iff_ne_zero.mpr hT
  let Q (n : ℕ) (w : Ω) := f (x + X w (uniformTime T n
    (uniformCeil T n (stableCappedPassage hX x a T w))))
  let P (w : Ω) := f (x + X w (stableCappedPassage hX x a T w))
  let G (t : ℝ≥0) := ∫ w in stableAlive hX (x - a) t, A f (x + X w t) ∂μ
  let L (n : ℕ) := ∫ w, Q n w ∂μ
  let R (n : ℕ) := f x + ∑ i ∈ Finset.range (n + 1), (uniformWidth T n : ℝ) * G (uniformTime T n i)
  have hP : Tendsto L atTop (𝓝 (∫ w, P w ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n =>
        ae_of_all _ fun w => f.toBCF.norm_coe_le_norm _) (integrable_const _) ?_
    · have hq : Measurable (fun w => uniformTime T n (uniformCeil T n (stableCappedPassage hX x a T w))) :=
        (measurable_of_countable (uniformTime T n)).comp (Nat.measurable_ceil.comp
          ((measurable_stableCappedPassage hX x a T).coe_nnreal_real.div_const (uniformWidth T n : ℝ)))
      exact (f.continuous.measurable.comp ((measurable_stableValue_joint hX x).comp
        (hq.prodMk measurable_id))).aestronglyMeasurable
    · refine ae_of_all _ fun w => ?_
      have ht := (continuousWithinAt_Ioi_iff_Ici.mp ((hX.cadlag w).isRightContinuous _)).tendsto.comp
        (tendsto_uniformTime_ceil hT' (stableCappedPassage hX x a T w))
      exact f.continuous.continuousAt.tendsto.comp (ht.const_add x)
  obtain ⟨hG, hGr, hGb⟩ := stableLiveIntegral_regular hX (x - a) x (A f)
  have hR : Tendsto R atTop (𝓝 (f x + ∫ t in Ioc (0 : ℝ) (T : ℝ), G t.toNNReal)) :=
    (tendsto_uniform_left_sum T hT' hG hGr hGb).const_add _
  have hgrid (n : ℕ) :
      L n = ∫ w, f (x + X w (uniformTime T n
        (lowerGridStop hX x a (uniformTime T n) (n + 1) w))) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_uniformGridStop_eq_ceil hX hθ hC hphase hax hT'] with w hw
    simp only [Q, hw n]
  change (∫ w, P w ∂μ) = f x + _
  have hz : ‖(∫ w, P w ∂μ) - (f x + ∫ t in Ioc (0 : ℝ) (T : ℝ), G t.toNNReal)‖ ≤ 0 := by
    apply le_of_forall_gt
    intro ε hε
    apply lt_of_le_of_lt (b := ε / 2) _ (by linarith)
    let e : ℝ := (ε / 2) / (T : ℝ)
    have he : 0 < e := div_pos (half_pos hε) (by exact_mod_cast hT')
    obtain ⟨δ, hδ, herror⟩ := stable_grid_dynkin_lower_barrier_error hX S hS A hA hf x a he
    apply le_of_tendsto (hP.sub hR |>.norm)
    filter_upwards [(tendsto_uniformWidth T).eventually (gt_mem_nhds hδ)] with n hn
    have hh := herror (uniformTime T n) (uniformTime_mono T n) (uniformTime_zero T n)
      (n + 1) (fun i _ => by rwa [uniformTime_sub])
    dsimp only [e] at hh
    rw [uniformTime_end, div_mul_cancel₀ _ (by exact_mod_cast hT : (T : ℝ) ≠ 0)] at hh
    simpa only [hgrid n, R, G, uniformTime_sub] using hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))

end GrowthFragmentationMartingales.P52
