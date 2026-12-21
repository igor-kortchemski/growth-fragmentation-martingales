/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.JumpMatching
public import GrowthFragmentationMartingales.Proofs.T68R.BirthAddresses

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68R

/-- At a matched birth, the ancestral survival test is stable if the
limiting prefix either stays uniformly above the cutoff or visits
strictly below it. The discrete observations run over the whole earlier
prefix, including the actual matched activation. -/
theorem eventually_aligned_survival_iff {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    {c : ℕ → ℝ≥0 ≃o ℝ≥0} {t : ℝ≥0} {b : ℝ} {bn : ℕ → ℝ}
    (hpath : TendstoUniformlyOn (fun n s => f n (c n s)) g atTop (Iic t))
    (hb : Tendsto bn atTop (𝓝 b))
    (hgap : (∃ η > 0, ∀ s ≤ t, b + η ≤ g s) ∨ ∃ s ≤ t, g s < b) :
    ∀ᶠ n in atTop, (∀ s ≤ c n t, bn n < f n s) ↔ (∀ s ≤ t, b < g s) := by
  rcases hgap with ⟨η, hη, hplus⟩ | ⟨s, hs, hminus⟩
  · have hcont : ∀ s ≤ t, b < g s := fun s hs =>
      (lt_add_of_pos_right _ hη).trans_le (hplus s hs)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hpath (η / 3) (by positivity),
      Metric.tendsto_nhds.mp hb (η / 3) (by positivity)] with n hn hn'
    refine iff_of_true (fun u hu => ?_) hcont
    let s := (c n).symm u
    have hs : s ≤ t := (c n).le_iff_le.mp (by simpa [s] using hu)
    have hnear := hn s hs
    have hdiv := hplus s hs
    rw [Real.dist_eq, abs_lt] at hnear hn'
    rw [show (c n) s = u from (c n).apply_symm_apply u] at hnear
    linarith [hnear.1, hnear.2, hn'.1, hn'.2]
  · have hcont : ¬ (∀ s ≤ t, b < g s) := fun h => hminus.not_ge (h s hs).le
    have hlim := hpath.tendsto_at hs
    filter_upwards [hlim.eventually_lt hb hminus] with n hn
    exact iff_of_false (fun h => hn.not_ge (h (c n s) ((c n).monotone hs)).le) hcont

/-- Match simultaneously all retained birth decisions on a finite set
of candidate times of one watch. Both daughters must exceed the cutoff
and the entire ancestral segment must pass the survival test. -/
theorem eventually_aligned_retainedBirth_iff {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (hf : ∀ n, IsCadlag (f n)) (hg : IsCadlag g)
    {c : ℕ → ℝ≥0 ≃o ℝ≥0} {T : ℝ≥0} {F : Finset ℝ≥0} (hF : ∀ t ∈ F, t ≤ T)
    (hpath : TendstoUniformlyOn (fun n s => f n (c n s)) g atTop (Iic T))
    {b : ℝ} (hb : 0 < b) (havoid : ∀ t ≤ T, drop g t ≠ b)
    (hmargin : ∀ t ∈ F, (∃ η > 0, ∀ s ≤ t, b + η ≤ g s) ∨ ∃ s ≤ t, g s < b)
    {bDrop bValue : ℕ → ℝ} (hDrop : Tendsto bDrop atTop (𝓝 b))
    (hValue : Tendsto bValue atTop (𝓝 b)) :
    ∀ᶠ n in atTop, ∀ t ∈ F,
      (bDrop n < drop (f n) (c n t) ∧ ∀ s ≤ c n t, bValue n < f n s) ↔
        (b < drop g t ∧ ∀ s ≤ t, b < g s) := by
  have H : ∀ᶠ n in atTop, ∀ t ∈ F,
      (∀ s ≤ c n t, bValue n < f n s) ↔ (∀ s ≤ t, b < g s) := by
    rw [Filter.eventually_all_finset]
    intro t ht
    exact eventually_aligned_survival_iff (hpath.mono (Iic_subset_Iic.mpr (hF t ht)))
      hValue (hmargin t ht)
  filter_upwards [eventually_aligned_drop_above_iff hf hg hpath hb havoid hDrop, H]
    with n hn hs t ht
  exact and_congr (hn t (hF t ht)) (hs t ht)

/-- A finite word of matched birth marks gives the same history at
aligned times, once the cutoff decisions agree. -/
theorem filter_matched_birthWord {I A : Type*} (l : List I) (label : I → A)
    {τ τ' : I → ℝ≥0} {c : ℝ≥0 ≃o ℝ≥0} (hτ : ∀ i ∈ l, τ' i = c (τ i))
    {keep keep' : I → Bool} (hk : ∀ i ∈ l, keep' i = keep i) (t : ℝ≥0) :
    (l.filter fun i => keep' i && decide (τ' i ≤ c t)).map label =
      (l.filter fun i => keep i && decide (τ i ≤ t)).map label := by
  congr 1
  apply List.filter_congr
  intro i hi
  rw [hk i hi, hτ i hi]
  simp only [c.le_iff_le]

/-- If the retained cut occurs at a matched split, the very same clock
aligns the coordinate which stops there. -/
theorem j1Tendsto_erased_at_aligned_split {E : Type*} [PseudoMetricSpace E] [Zero E]
    {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E} {c : ℕ → ℝ≥0 ≃o ℝ≥0}
    (hc : TendstoUniformly (fun n t => c n t) id atTop)
    (hpath : ∀ T, TendstoUniformlyOn (fun n t => f n (c n t)) g atTop (Iic T))
    {d : ℕ → ℝ≥0} {s : ℝ≥0} (hs : ∀ᶠ n in atTop, c n s = d n) :
    J1Tendsto (fun n t => if t < d n then f n t else 0) (fun t => if t < s then g t else 0) := by
  refine ⟨c, hc, fun T => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hs, Metric.tendstoUniformlyOn_iff.mp (hpath T) ε hε] with n hn hnear t ht
  rw [← hn]
  simpa only [(c n).lt_iff_lt] using (show
    dist (if t < s then g t else 0) (if t < s then f n (c n t) else 0) < ε from by
      split
      · exact hnear t ht
      · rw [dist_self]
        exact hε)

/-- For one path, only countably many levels occur as an infimum on a
compact interval with rational right endpoint. -/
@[expose] def rationalPrefixInfima (f : ℝ≥0 → ℝ) : Set ℝ :=
  range fun r : ℚ => sInf (f '' Iic (r : ℝ).toNNReal)

theorem rationalPrefixInfima_countable (f : ℝ≥0 → ℝ) : (rationalPrefixInfima f).Countable :=
  countable_range _

/-- At every time where the value differs from a level outside the
rational prefix infima, the survival decision has a uniform strict
margin or a strictly subthreshold witness. The use of a rational
endpoint after the observation accounts for unattained left limits. -/
theorem prefix_gap_of_not_mem_rationalPrefixInfima {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    {t : ℝ≥0} {b : ℝ} (hb : b ∉ rationalPrefixInfima f) (ht : f t ≠ b) :
    (∃ η > 0, ∀ s ≤ t, b + η ≤ f s) ∨ ∃ s ≤ t, f s < b := by
  by_cases H : ∀ s ≤ t, b < f s
  · have H0 := (hf.isRightContinuous t).tendsto (Ioi_mem_nhds (H t le_rfl))
    obtain ⟨v, htv, hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp H0
    obtain ⟨r, _, htr, hrv⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).mp htv
    let R := (r : ℝ).toNNReal
    have hR : ∀ s ≤ R, b ≤ f s := fun s hs =>
      (le_or_gt s t).elim (fun h => (H s h).le) (fun h => (hv ⟨h, hs.trans_lt hrv⟩).le)
    let w := sInf (f '' Iic R)
    have hne : (f '' Iic R).Nonempty := ⟨f 0, mem_image_of_mem f (show (0 : ℝ≥0) ∈ Iic R by simp)⟩
    have hw : b ≤ w := le_csInf hne (by
      rintro _ ⟨s, hs, rfl⟩
      exact hR s hs)
    have hw' : b < w := hw.lt_of_ne (fun he => hb ⟨r, he.symm⟩)
    have hfin : BddBelow (f '' Iic R) := ⟨b, by
      rintro _ ⟨s, hs, rfl⟩
      exact hR s hs⟩
    refine Or.inl ⟨w - b, sub_pos.mpr hw', fun s hs => ?_⟩
    have he : b + (w - b) = w := by ring
    rw [he]
    exact csInf_le hfin ⟨s, hs.trans htr.le, rfl⟩
  · push Not at H
    obtain ⟨s, hs, hb'⟩ := H
    by_cases H : f t < b
    · exact Or.inr ⟨t, le_rfl, H⟩
    · have hft : b < f t := (le_of_not_gt H).lt_of_ne ht.symm
      have hst : s < t := hs.lt_of_ne (fun he => hft.not_ge (he ▸ hb'))
      obtain ⟨r, _, hsr, hrt⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).mp hst
      let R := (r : ℝ).toNNReal
      have hc : IsCompact (Iic R) := by rw [← Icc_bot]; exact isCompact_Icc
      have hw : sInf (f '' Iic R) ≤ b := (csInf_le
        (isBounded_image_of_isCadlag_of_isCompact hf hc).bddBelow ⟨s, hsr.le, rfl⟩).trans hb'
      have hlt : sInf (f '' Iic R) < b := hw.lt_of_ne (fun he => hb ⟨r, he⟩)
      obtain ⟨_, ⟨s', hs', rfl⟩, h⟩ := exists_lt_of_csInf_lt (s := f '' Iic R)
        ⟨f 0, mem_image_of_mem f (show (0 : ℝ≥0) ∈ Iic R by simp)⟩ hlt
      exact Or.inr ⟨s', hs'.trans hrt.le, h⟩

/-- For a right-continuous path, a uniform lower bound on a compact
prefix is determined by rational evaluations and the endpoint.
Rational times are clamped to include the endpoint. -/
theorem prefix_lower_bound_iff_rational {f : ℝ≥0 → ℝ} (hf : IsRightContinuous f)
    (a : ℝ) (t : ℝ≥0) :
    (∀ s ≤ t, a ≤ f s) ↔ ∀ r : ℚ, a ≤ f (min (r : ℝ).toNNReal t) := by
  refine ⟨fun h r => h _ (min_le_right _ _), fun h s hs => ?_⟩
  by_contra! hlt
  by_cases he : s = t
  · obtain ⟨r, hr⟩ := exists_rat_gt (t : ℝ)
    have hr' : t ≤ (r : ℝ).toNNReal := NNReal.le_toNNReal_of_coe_le hr.le
    have H := h r
    rw [min_eq_right hr', ← he] at H
    exact hlt.not_ge H
  · obtain ⟨u, hsu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((hf s).tendsto (Iio_mem_nhds hlt))
    obtain ⟨r, _, hsr, hru⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).mp
      (lt_min hsu (lt_of_le_of_ne hs he))
    exact (hu ⟨hsr, hru.trans_le (min_le_left _ _)⟩).not_ge (by
      simpa only [min_eq_left (hru.le.trans (min_le_right _ _))] using h r)

/-- For a measurable random observation time, a prefix with a
strict positive margin above the cutoff is a measurable event. -/
theorem measurableSet_has_prefix_margin_at_cutoff
    {W : Type*} [MeasurableSpace W] {f : W → ℝ≥0 → ℝ} {t : W → ℝ≥0}
    (ht : Measurable t) (hf : Measurable (fun z : W × ℝ≥0 => f z.1 z.2))
    (hrc : ∀ w, IsRightContinuous (f w)) {b : W → ℝ} (hb : Measurable b) :
    MeasurableSet {w | ∃ η > 0, ∀ s ≤ t w, b w + η ≤ f w s} := by
  have he : {w | ∃ η > 0, ∀ s ≤ t w, b w + η ≤ f w s} =
      ⋃ e : ℚ, ⋂ r : ℚ, {w | 0 < (e : ℝ) ∧ b w + (e : ℝ) ≤ f w (min (r : ℝ).toNNReal (t w))} := by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨η, hη, hbound⟩
      obtain ⟨e, he, heη⟩ := exists_rat_btwn hη
      exact ⟨e, fun r => ⟨he, (add_le_add_right heη.le (b w)).trans (hbound _ (min_le_right _ _))⟩⟩
    · rintro ⟨e, he⟩
      exact ⟨e, (he 0).1, (prefix_lower_bound_iff_rational (hrc w) _ _).mpr fun r => (he r).2⟩
  rw [he]
  refine MeasurableSet.iUnion fun e => MeasurableSet.iInter fun r => ?_
  exact (MeasurableSet.const _).inter (measurableSet_le (hb.add_const _)
    (hf.comp (measurable_id.prodMk (measurable_const.min ht))))

theorem measurableSet_has_prefix_margin
    {W : Type*} [MeasurableSpace W] {f : W → ℝ≥0 → ℝ} {t : W → ℝ≥0}
    (ht : Measurable t) (hf : Measurable (fun z : W × ℝ≥0 => f z.1 z.2))
    (hrc : ∀ w, IsRightContinuous (f w)) (b : ℝ) :
    MeasurableSet {w | ∃ η > 0, ∀ s ≤ t w, b + η ≤ f w s} :=
  measurableSet_has_prefix_margin_at_cutoff ht hf hrc measurable_const

/-- With almost-sure strict separation on retained prefixes, the
strict cutoff test at a measurable random observation has an almost
everywhere measurable version. -/
theorem aemeasurable_prefix_survival_indicator
    {W : Type*} [MeasurableSpace W] {μ : Measure W} {f : W → ℝ≥0 → ℝ} {t : W → ℝ≥0}
    (ht : Measurable t) (hf : Measurable (fun z : W × ℝ≥0 => f z.1 z.2))
    (hrc : ∀ w, IsRightContinuous (f w)) (b : ℝ)
    (hgap : ∀ᵐ w ∂μ, (∀ s ≤ t w, b < f w s) → ∃ η > 0, ∀ s ≤ t w, b + η ≤ f w s) :
    AEMeasurable ({w | ∀ s ≤ t w, b < f w s}.indicator (fun _ => (1 : ℝ))) μ := by
  let S := {w | ∃ η > 0, ∀ s ≤ t w, b + η ≤ f w s}
  have hM : Measurable (S.indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator (measurableSet_has_prefix_margin ht hf hrc b)
  refine hM.aemeasurable.congr ?_
  filter_upwards [hgap] with w hw
  have H : (∃ η > 0, ∀ s ≤ t w, b + η ≤ f w s) ↔ (∀ s ≤ t w, b < f w s) :=
    ⟨fun ⟨η, hη, h⟩ s hs => (lt_add_of_pos_right _ hη).trans_le (h s hs), hw⟩
  change (if (∃ η > 0, ∀ s ≤ t w, b + η ≤ f w s) then (1 : ℝ) else 0) =
    (if (∀ s ≤ t w, b < f w s) then 1 else 0)
  by_cases h : ∀ s ≤ t w, b < f w s
  · exact (ite_eq_left (H.mpr h)).trans (ite_eq_left h).symm
  · exact (ite_eq_right (fun hh => h (H.mp hh))).trans (ite_eq_right h).symm

end GrowthFragmentationMartingales.T68R
