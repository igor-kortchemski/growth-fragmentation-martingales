/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.SideAgeEvaluation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

theorem summable_power_of_powerDifference {J : Type*} {a b : J → ℝ} {q : ℝ}
    (hb : ∀ j, 0 ≤ b j) (h0 : (∑' j, ENNReal.ofReal (b j ^ q)) ≠ ⊤)
    (hD : (∑' j, ENNReal.ofReal |a j ^ q - b j ^ q|) ≠ ⊤) :
    Summable fun j => (a j ^ q).toNNReal := by
  apply ENNReal.tsum_coe_ne_top_iff_summable.mp
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hD, h0⟩) ?_
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro j
  rw [← ENNReal.ofReal_add (abs_nonneg _) (Real.rpow_nonneg (hb j) _)]
  exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (a j ^ q - b j ^ q)])

theorem tendsto_lqDist_rankedAtom_of_ennreal_powerDifference {ι J : Type*} {l : Filter ι}
    {a : ι → J → ℝ} {b : J → ℝ} {q : ℝ} (hq : 0 < q)
    (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ j, 0 ≤ b j)
    (h0 : (∑' j, ENNReal.ofReal (b j ^ q)) ≠ ⊤)
    (hD : Tendsto (fun i => ∑' j, ENNReal.ofReal |a i j ^ q - b j ^ q|) l (𝓝 0)) :
    Tendsto (fun i => lqDist q (rankedAtom (pointPopulation (a i))) (rankedAtom (pointPopulation b))) l (𝓝 0) := by
  let D (i : ι) := ∑' j, ENNReal.ofReal |a i j ^ q - b j ^ q|
  have hD' : ∀ᶠ i in l, D i ≠ ⊤ :=
    (hD.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < 1 by simp))).mono
      fun _ hh => ne_top_of_le_ne_top ENNReal.one_ne_top hh.le
  refine tendsto_lqDist_rankedAtom_of_powerL1 hq hb (ENNReal.tsum_coe_ne_top_iff_summable.mp h0) ?_ ?_
  · exact hD'.mono fun i hi => ⟨ha i, summable_power_of_powerDifference hb h0 hi⟩
  have H : Tendsto (ENNReal.toReal ∘ D) l (𝓝 (ENNReal.toReal 0)) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hD
  rw [ENNReal.toReal_zero] at H
  refine H.congr' ?_
  filter_upwards [hD'] with i hi
  have hm (j : J) : 0 ≤ |a i j ^ q - b j ^ q| := abs_nonneg _
  have hs : Summable (fun j => |a i j ^ q - b j ^ q|) := by
    exact (ENNReal.summable_toReal hi).congr fun j => ENNReal.toReal_ofReal (hm j)
  change (D i).toReal = _
  unfold D
  rw [← ENNReal.ofReal_tsum_of_nonneg hm hs, ENNReal.toReal_ofReal (tsum_nonneg hm)]

/-- Integrated convergence of the absolute coordinate power differences
suffices for convergence of any bounded Lipschitz ranked test of finitely
many observation times. -/
theorem tendsto_integral_rankedTests_of_powerDifference {Ω ι J : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {l : Filter ι} [l.IsCountablyGenerated]
    [Countable J] {k : ℕ} {a : ι → Ω → Fin k → J → ℝ} {b : Ω → Fin k → J → ℝ}
    {q : ℝ} (hq : 0 < q) (ha : ∀ i w h j, 0 ≤ a i w h j) (hb : ∀ w h j, 0 ≤ b w h j)
    (ham : ∀ i h j, Measurable (fun w => a i w h j))
    (hbm : ∀ h j, Measurable (fun w => b w h j))
    (h0 : ∀ᵐ w ∂μ, ∀ h, (∑' j, ENNReal.ofReal (b w h j ^ q)) ≠ ⊤)
    (hL : ∀ h, Tendsto (fun i => ∫⁻ w, ∑' j, ENNReal.ofReal |a i w h j ^ q - b w h j ^ q| ∂μ)
      l (𝓝 0))
    {g : (Fin k → ℕ → ℝ) → ℝ} (hg : Measurable g)
    (hgb : ∃ C, ∀ v, |g v| ≤ C)
    (hLip : ∃ L, ∀ v v', (∀ h, Summable fun j => |v h j| ^ q) →
      (∀ h, Summable fun j => |v' h j| ^ q) →
      |g v - g v'| ≤ L * ⨆ h, lqDist q (v h) (v' h)) :
    Tendsto (fun i => ∫ w, g (fun h => rankedAtom (pointPopulation (a i w h))) ∂μ) l
      (𝓝 (∫ w, g (fun h => rankedAtom (pointPopulation (b w h))) ∂μ)) := by
  classical
  obtain ⟨C, hC⟩ := hgb
  obtain ⟨L, hLips⟩ := hLip
  let D (i : ι) (h : Fin k) (w : Ω) := ∑' j, ENNReal.ofReal |a i w h j ^ q - b w h j ^ q|
  let F (i : ι) (w : Ω) := ∑ h, D i h w
  have hDm (i : ι) (h : Fin k) : Measurable (D i h) := by
    exact Measurable.tsum fun j =>
      (continuous_abs.measurable.comp (((ham i h j).pow_const q).sub ((hbm h j).pow_const q))).ennreal_ofReal
  have hF (i : ι) : Measurable (F i) := Finset.measurable_sum _ fun h _ => hDm i h
  have hConv : Tendsto (fun i => ∫⁻ w, F i w ∂μ) l (𝓝 0) := by
    have H (i : ι) : (∫⁻ w, F i w ∂μ) = ∑ h, ∫⁻ w, D i h w ∂μ :=
      lintegral_finsetSum _ (fun h _ => (hDm i h))
    simp_rw [H]
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun h _ => hL h)
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hm' (n : ℕ) : ∃ m : ℕ, n ≤ m ∧
      (∫⁻ w, F (ns m) w ∂μ) < (2 : ℝ≥0∞)⁻¹ ^ n := by
    exact ((eventually_ge_atTop n).and ((hConv.comp hns).eventually
      (Iio_mem_nhds (pos_iff_ne_zero.mpr (pow_ne_zero n (ENNReal.inv_ne_zero.mpr (by norm_num))))))).exists
  choose ms hms hmsL using hm'
  have hFin : (∫⁻ w, ∑' n, F (ns (ms n)) w ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum (fun n => (hF _).aemeasurable)]
    apply ne_top_of_le_ne_top (b := ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n)
    · rw [ENNReal.tsum_geometric]
      norm_num
    · exact ENNReal.tsum_le_tsum fun n => (hmsL n).le
  have hae : ∀ᵐ w ∂μ, (∑' n, F (ns (ms n)) w) ≠ ⊤ :=
    (ae_lt_top (Measurable.tsum (fun n => hF _)) hFin).mono fun _ hw => hw.ne
  have hboundD (i : ι) (h : Fin k) (w : Ω) : D i h w ≤ F i w :=
    Finset.single_le_sum (f := fun h => D i h w) (fun _ _ => zero_le) (Finset.mem_univ _)
  let A (i : ι) (w : Ω) := fun h => rankedAtom (pointPopulation (a i w h))
  let B (w : Ω) := fun h => rankedAtom (pointPopulation (b w h))
  have hs (w : Ω) (hw : (∑' n, F (ns (ms n)) w) ≠ ⊤)
      (h0w : ∀ h, (∑' j, ENNReal.ofReal (b w h j ^ q)) ≠ ⊤) (n : ℕ) (h : Fin k) :
      Summable (fun j => (a (ns (ms n)) w h j ^ q).toNNReal) :=
    summable_power_of_powerDifference (hb _ _) (h0w h)
      (ne_top_of_le_ne_top hw ((hboundD _ _ _).trans (ENNReal.le_tsum (f := fun m => F (ns (ms m)) w) n)))
  have hs₀ (w : Ω) (h0w : ∀ h, (∑' j, ENNReal.ofReal (b w h j ^ q)) ≠ ⊤) (h : Fin k) :
      Summable (fun j => (b w h j ^ q).toNNReal) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (h0w h)
  have hAm (n : ℕ) : AEMeasurable (g ∘ A (ns (ms n))) μ := by
    exact (hg.comp (Measurable.of_eval fun h => Measurable.of_eval fun j =>
      (measurable_rankedAtom j).comp (measurable_sum_measure fun i =>
        measurable_liveAtom.comp (ham _ h i)))).aemeasurable
  have ht : ∀ᵐ w ∂μ, Tendsto (fun n => g (A (ns (ms n)) w)) atTop (𝓝 (g (B w))) := by
    filter_upwards [hae, h0] with w hw hw₀
    have hDist (h : Fin k) : Tendsto
        (fun n => lqDist q (A (ns (ms n)) w h) (B w h)) atTop (𝓝 0) := by
      apply tendsto_lqDist_rankedAtom_of_ennreal_powerDifference hq
        (fun n => ha _ _ _) (hb _ _) (hw₀ h)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hw) (fun _ => zero_le)
        (fun n => hboundD _ _ _)
    have hsup : Tendsto (fun n => ⨆ h, lqDist q (A (ns (ms n)) w h) (B w h))
        atTop (𝓝 0) := by
      by_cases hne : Nonempty (Fin k)
      · let _ := hne
        let j₀ := Classical.choice hne
        apply tendsto_order.mpr
        refine ⟨?_, ?_⟩
        · intro a ha'
          filter_upwards [(hDist j₀).eventually (Ioi_mem_nhds ha')] with n hn
          exact hn.trans_le (le_ciSup (Finite.bddAbove_range
            (fun h : Fin k => lqDist q (A (ns (ms n)) w h) (B w h))) j₀)
        · intro a ha'
          have hAll : ∀ᶠ n in atTop, ∀ h : Fin k,
              lqDist q (A (ns (ms n)) w h) (B w h) ≤ a / 2 :=
            Filter.eventually_all.mpr fun h => ((hDist h).eventually
              (Iio_mem_nhds (half_pos ha'))).mono fun _ h' => h'.le
          exact hAll.mono fun _ h' => (ciSup_le h').trans_lt (half_lt_self ha')
      · let _ : IsEmpty (Fin k) := not_nonempty_iff.mp hne
        simp only [iSup_of_empty', Real.sSup_empty]
        exact tendsto_const_nhds
    have hdiff : Tendsto (fun n => |g (A (ns (ms n)) w) - g (B w)|) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (show Tendsto (fun n => L * ⨆ h, lqDist q (A (ns (ms n)) w h) (B w h))
          atTop (𝓝 0) by simpa only [mul_zero] using hsup.const_mul L)
        (fun _ => abs_nonneg _)
      intro n
      apply hLips
      · intro h
        exact (rankedAtom_pointPopulation_power _ (ha _ _ _) hq (hs w hw hw₀ n h)).1
      · intro h
        exact (rankedAtom_pointPopulation_power _ (hb _ _) hq (hs₀ w hw₀ h)).1
    exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using hdiff)
  refine ⟨ms, ?_⟩
  exact tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => (hAm n).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun w => by simpa only [Real.norm_eq_abs] using hC (A _ w)) ht

end GrowthFragmentationMartingales.N28
