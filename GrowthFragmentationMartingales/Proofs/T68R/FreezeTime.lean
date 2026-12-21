/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.GoodCutoffs
public import GrowthFragmentationMartingales.Proofs.T68R.JointCutoff
public import GrowthFragmentationMartingales.Proofs.T68R.RestartBirth

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped NNReal ENNReal Classical Topology

namespace GrowthFragmentationMartingales.T68R

open Corollary19Node

/-- First freeze at a half-perimeter at or below the cutoff. -/
@[expose] noncomputable def watchFreezeTime (b : ℝ) (g : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  entrance b g fun t => (t : ℝ≥0∞)

theorem watchFreezeTime_le_of_le {b : ℝ} {g : ℝ≥0 → ℝ} {t : ℝ≥0} (ht : g t ≤ b) :
    watchFreezeTime b g ≤ (t : ℝ≥0∞) := iInf_le_of_le t (iInf_le _ ht)

theorem le_watchFreezeTime_of_forall_lt {b : ℝ} {g : ℝ≥0 → ℝ} {t : ℝ≥0}
    (ht : ∀ s < t, b < g s) : (t : ℝ≥0∞) ≤ watchFreezeTime b g := by
  apply le_iInf
  intro s
  apply le_iInf
  intro hs
  exact ENNReal.coe_le_coe.mpr (le_of_not_gt fun h => (ht s h).not_ge hs)

theorem exists_le_of_watchFreezeTime_lt {b : ℝ} {g : ℝ≥0 → ℝ} {t : ℝ≥0}
    (ht : watchFreezeTime b g < (t : ℝ≥0∞)) : ∃ s < t, g s ≤ b := by
  by_contra! h
  exact ht.not_ge (le_watchFreezeTime_of_forall_lt h)

/-- A finite freeze time is attained at a right-continuous watch. -/
theorem watchFreezeTime_attained {b : ℝ} {g : ℝ≥0 → ℝ} (hg : IsRightContinuous g)
    {t : ℝ≥0} (ht : watchFreezeTime b g = (t : ℝ≥0∞)) : g t ≤ b := by
  by_contra! h
  obtain ⟨u, htu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((hg t).tendsto (Ioi_mem_nhds h))
  have H : (u : ℝ≥0∞) ≤ watchFreezeTime b g := by
    apply le_watchFreezeTime_of_forall_lt
    intro s hs
    rcases lt_trichotomy s t with hst | rfl | hts
    · exact lt_of_not_ge fun hs' => (ENNReal.coe_lt_coe.mpr hst).not_ge
        (ht.symm.trans_le (watchFreezeTime_le_of_le hs'))
    · exact h
    · exact hu ⟨hts, hs⟩
  exact (ENNReal.coe_lt_coe.mpr htu).not_ge (H.trans_eq ht)

/-- Before the freeze, each compact prefix has a uniform margin, for
cutoffs outside the rational prefix infima. -/
theorem prefix_gap_before_watchFreezeTime {b : ℝ} {g : ℝ≥0 → ℝ} (hg : IsCadlag g)
    (hb : b ∉ rationalPrefixInfima g) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < watchFreezeTime b g) :
    ∃ η > 0, ∀ s ≤ t, b + η ≤ g s := by
  have H (s : ℝ≥0) (hs : s ≤ t) : b < g s :=
    lt_of_not_ge fun h => ht.not_ge ((watchFreezeTime_le_of_le h).trans (ENNReal.coe_le_coe.mpr hs))
  exact (prefix_gap_of_not_mem_rationalPrefixInfima hg hb (H t le_rfl).ne').resolve_right
    (fun ⟨s, hs, h⟩ => h.not_ge (H s hs).le)

/-- Strict undershoots occur by every time strictly after the freeze.
This assertion uses a rational prefix infimum, including when the
first hit itself is continuous. -/
theorem strict_undershoot_after_watchFreezeTime {b : ℝ} {g : ℝ≥0 → ℝ} (hg : IsCadlag g)
    (hb : b ∉ rationalPrefixInfima g) {t : ℝ≥0}
    (ht : watchFreezeTime b g < (t : ℝ≥0∞)) : ∃ s < t, g s < b := by
  obtain ⟨u, hu, hgu⟩ := exists_le_of_watchFreezeTime_lt ht
  obtain ⟨r, _, hur, hrt⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).mp hu
  let R := (r : ℝ).toNNReal
  have hc : IsCompact (Iic R) := by rw [← Icc_bot]; exact isCompact_Icc
  have hi : sInf (g '' Iic R) ≤ b := (csInf_le
    (isBounded_image_of_isCadlag_of_isCompact hg hc).bddBelow ⟨u, hur.le, rfl⟩).trans hgu
  have hi' : sInf (g '' Iic R) < b := hi.lt_of_ne (fun he => hb ⟨r, he⟩)
  obtain ⟨_, ⟨s, hs, rfl⟩, h⟩ := exists_lt_of_csInf_lt (s := g '' Iic R)
    ⟨g 0, mem_image_of_mem g (show (0 : ℝ≥0) ∈ Iic R by simp)⟩ hi'
  exact ⟨s, hs.trans_lt hrt, h⟩

/-- Moving cutoffs have convergent first freeze times under local
uniform alignment. The result includes a limiting time at infinity. -/
theorem tendsto_watchFreezeTime {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ} (hg : IsCadlag g)
    {c : ℕ → ℝ≥0 ≃o ℝ≥0} (hc : TendstoUniformly (fun n t => c n t) id atTop)
    (hpath : ∀ T, TendstoUniformlyOn (fun n t => f n (c n t)) g atTop (Iic T))
    {b : ℝ} (hb : b ∉ rationalPrefixInfima g) {bn : ℕ → ℝ} (hbn : Tendsto bn atTop (𝓝 b)) :
    Tendsto (fun n => watchFreezeTime (bn n) (f n)) atTop (𝓝 (watchFreezeTime b g)) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨s, hls, hst⟩ := exists_between hl
    have hs : s ≠ ⊤ := ne_top_of_lt hst
    let T := s.toNNReal
    have he : (T : ℝ≥0∞) = s := ENNReal.coe_toNNReal hs
    have hp := prefix_gap_before_watchFreezeTime hg hb (he.symm ▸ hst)
    have hpos : ∀ᶠ n in atTop, ∀ u ≤ c n T, bn n < f n u := by
      have H := eventually_aligned_survival_iff (hpath T) hbn (Or.inl hp)
      obtain ⟨η, hη, hgap⟩ := hp
      exact H.mono fun n hn => hn.mpr (fun u hu => (lt_add_of_pos_right _ hη).trans_le (hgap u hu))
    have htend : Tendsto (fun n => (c n T : ℝ≥0∞)) atTop (𝓝 s) := by
      simpa only [he, id_eq, Function.comp_def] using (ENNReal.continuous_coe.tendsto T).comp (hc.tendsto_at T)
    filter_upwards [hpos, htend.eventually (Ioi_mem_nhds hls)] with n hn hn'
    exact (mem_Ioi.mp hn').trans_le (le_watchFreezeTime_of_forall_lt fun u hu => hn u hu.le)
  · intro u hu
    obtain ⟨s, hts, hsu⟩ := exists_between hu
    have hs : s ≠ ⊤ := ne_top_of_lt hsu
    let T := s.toNNReal
    have he : (T : ℝ≥0∞) = s := ENNReal.coe_toNNReal hs
    obtain ⟨v, hv, hgv⟩ := strict_undershoot_after_watchFreezeTime hg hb (he.symm ▸ hts)
    have H := ((hpath T).tendsto_at hv.le).eventually_lt hbn hgv
    have htend : Tendsto (fun n => (c n T : ℝ≥0∞)) atTop (𝓝 s) := by
      simpa only [he, id_eq, Function.comp_def] using (ENNReal.continuous_coe.tendsto T).comp (hc.tendsto_at T)
    filter_upwards [H, htend.eventually (Iio_mem_nhds hsu)] with n hn hn'
    exact ((watchFreezeTime_le_of_le hn.le).trans
      (ENNReal.coe_le_coe.mpr ((c n).monotone hv.le))).trans_lt hn'

/-- A retained split has a large daughter and a surviving watched prefix. -/
@[expose] def WatchRetainedSplit (a b : ℝ) (g : ℝ≥0 → ℝ) (t : ℝ≥0) : Prop :=
  a < drop g t ∧ ∀ s ≤ t, b < g s

/-- All split tests on a compact window match under the same clock,
including the survival tests before the large jumps. -/
theorem eventually_aligned_watchRetainedSplit_iff
    {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ} (hf : ∀ n, IsCadlag (f n)) (hg : IsCadlag g)
    {c : ℕ → ℝ≥0 ≃o ℝ≥0} {T : ℝ≥0}
    (hpath : TendstoUniformlyOn (fun n t => f n (c n t)) g atTop (Iic T))
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g)
    {bDrop bValue : ℕ → ℝ} (hDrop : Tendsto bDrop atTop (𝓝 b))
    (hValue : Tendsto bValue atTop (𝓝 b)) :
    ∀ᶠ n in atTop, ∀ t ≤ T,
      WatchRetainedSplit (bDrop n) (bValue n) (f n) (c n t) ↔ WatchRetainedSplit b b g t := by
  have hav (t : ℝ≥0) (_ : t ≤ T) : drop g t ≠ b := by
    intro he
    have hj : Function.leftLim g t ≠ g t := by
      intro h
      have hz : drop g t = 0 := sub_eq_zero.mpr h
      exact hb.ne' (he.symm.trans hz)
    exact (hreg.2.2 t hj.symm).2.2 he.symm
  have hfinite : {t : ℝ≥0 | t ≤ T ∧ b < drop g t}.Finite := by
    apply (BGW.Skorokhod.finite_setOf_jump_gt_cadlag hg hb T).subset
    intro t ht
    exact ⟨ht.1, ht.2.trans_le (by rw [BGW.Skorokhod.jumpSize, drop, abs_sub_comm]; exact le_abs_self _)⟩
  have hm (t : ℝ≥0) (ht : t ∈ hfinite.toFinset) :
      (∃ η > 0, ∀ s ≤ t, b + η ≤ g s) ∨ ∃ s ≤ t, g s < b := by
    have hd := (hfinite.mem_toFinset.mp ht).2
    have hj : Function.leftLim g t ≠ g t := by
      intro he
      have hz : drop g t = 0 := sub_eq_zero.mpr he
      exact hb.not_gt (hz ▸ hd)
    exact prefix_gap_of_not_mem_rationalPrefixInfima hg hreg.1 (hreg.2.2 t hj.symm).1.symm
  filter_upwards [eventually_aligned_drop_above_iff hf hg hpath hb hav hDrop,
    eventually_aligned_retainedBirth_iff hf hg (fun t ht => (hfinite.mem_toFinset.mp ht).1)
      hpath hb hav hm hDrop hValue] with n hn hgood t ht
  by_cases hd : b < drop g t
  · exact hgood t (hfinite.mem_toFinset.mpr ⟨ht, hd⟩)
  · exact iff_of_false (fun h => hd ((hn t ht).mp h.1)) (fun h => hd h.1)

/-- The first retained split is preserved exactly by the common clock. -/
theorem eventually_aligned_first_watchRetainedSplit
    {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ} (hf : ∀ n, IsCadlag (f n)) (hg : IsCadlag g)
    {c : ℕ → ℝ≥0 ≃o ℝ≥0} {t : ℝ≥0}
    (hpath : TendstoUniformlyOn (fun n s => f n (c n s)) g atTop (Iic t))
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g)
    (ht : WatchRetainedSplit b b g t) (hfirst : ∀ s < t, ¬ WatchRetainedSplit b b g s)
    {bDrop bValue : ℕ → ℝ} (hDrop : Tendsto bDrop atTop (𝓝 b))
    (hValue : Tendsto bValue atTop (𝓝 b)) :
    ∀ᶠ n in atTop,
      WatchRetainedSplit (bDrop n) (bValue n) (f n) (c n t) ∧
        ∀ s < c n t, ¬ WatchRetainedSplit (bDrop n) (bValue n) (f n) s := by
  filter_upwards [eventually_aligned_watchRetainedSplit_iff hf hg hpath hb hreg hDrop hValue]
    with n hn
  refine ⟨(hn t le_rfl).mpr ht, fun s hs h => ?_⟩
  let u := (c n).symm s
  have hu : u < t := (c n).lt_iff_lt.mp (by simpa [u] using hs)
  exact hfirst u hu ((hn u hu.le).mp (by simpa [u] using h))

/-- If the freeze happens by a jump, regularity supplies a uniform gap
over the entire surviving prefix, including near its right endpoint. -/
theorem gap_at_jump_watchFreezeTime {g : ℝ≥0 → ℝ} (hg : IsCadlag g)
    {b : ℝ} (hreg : RegularWatchCutoff b g) {s : ℝ≥0}
    (hs : watchFreezeTime b g = (s : ℝ≥0∞)) (hj : drop g s ≠ 0) :
    ∃ δ > 0, (∀ t < s, b + δ ≤ g t) ∧ g s < b - δ := by
  have hp : ∀ t < s, b < g t := fun t ht => lt_of_not_ge fun h =>
    (ENNReal.coe_lt_coe.mpr ht).not_ge (hs.symm.trans_le (watchFreezeTime_le_of_le h))
  have hs₀ : 0 < s := by
    by_contra! h
    have he := le_antisymm h zero_le
    exact hj (by rw [he, drop, leftLim_eq_of_isBot isBot_zero, sub_self])
  have hj' : g s ≠ Function.leftLim g s := fun he => hj (sub_eq_zero.mpr he.symm)
  have hlo : b < Function.leftLim g s := by
    let : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs₀⟩
    have h := ge_of_tendsto (hg.tendsto_nhdsLT_leftLim s)
      (Filter.Eventually.mono self_mem_nhdsWithin fun t ht => (hp t ht).le)
    exact h.lt_of_ne (hreg.2.2 s hj').2.1
  have hhi : g s < b :=
    (watchFreezeTime_attained hg.isRightContinuous hs).lt_of_ne (hreg.2.2 s hj').1.symm
  let η := (Function.leftLim g s - b) / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hnb : ∀ᶠ t in 𝓝[<] s, b + η < g t :=
    (hg.tendsto_nhdsLT_leftLim s).eventually (Ioi_mem_nhds (by dsimp [η]; linarith))
  obtain ⟨u, hus, hu⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hs₀).mp hnb
  have hut : (u : ℝ≥0∞) < watchFreezeTime b g := hs.symm ▸ ENNReal.coe_lt_coe.mpr hus
  obtain ⟨ρ, hρ, hgap⟩ := prefix_gap_before_watchFreezeTime hg hreg.1 hut
  let δ := min (min ρ η) ((b - g s) / 2)
  have hδ₁ : δ ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₃ : δ ≤ (b - g s) / 2 := min_le_right _ _
  refine ⟨δ, lt_min (lt_min hρ hη) (by positivity), fun t ht => ?_, by linarith⟩
  rcases le_or_gt t u with h | h
  · exact (add_le_add_right hδ₁ b).trans (hgap t h)
  · exact (add_le_add_right hδ₂ b).trans (hu ⟨h, ht⟩).le

private noncomputable def activationMask (s : ℝ≥0) : ℝ≥0 → ℝ :=
  fromBirth s (fun _ => 1)

private theorem activationMask_apply (s t : ℝ≥0) :
    activationMask s t = (if t < s then 0 else 1) := by
  by_cases h : s ≤ t
  · rw [activationMask, fromBirth, ite_eq_left h, ite_eq_right h.not_gt]
  · rw [activationMask, fromBirth, ite_eq_right h, ite_eq_left (lt_of_not_ge h)]

private theorem isCadlag_activationMask (s : ℝ≥0) : IsCadlag (activationMask s) :=
  isCadlag_fromBirth _ IsCadlag.const

private theorem drop_activationMask {s t : ℝ≥0} (hs : 0 < s) :
    drop (activationMask s) t = if t = s then -1 else 0 := by
  rcases lt_trichotomy t s with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne]
    by_cases hzero : t = 0
    · rw [hzero, drop, leftLim_eq_of_isBot isBot_zero, sub_self]
    · let : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_of_ne_zero hzero⟩
      have hl : Function.leftLim (activationMask s) t = 0 := by
        apply leftLim_eq_of_tendsto
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact ((activationMask_apply s u).trans (ite_eq_left ((mem_Iio.mp hu).trans hlt))).symm
      rw [drop, hl, activationMask_apply, ite_eq_left hlt, sub_self]
  · exact (drop_fromBirth_at hs (fun _ => 1)).trans (ite_eq_left rfl).symm
  · rw [ite_eq_right hgt.ne', activationMask, drop_fromBirth_of_lt IsCadlag.const hgt]
    by_cases hz : t - s = 0
    · rw [hz, drop, leftLim_eq_of_isBot isBot_zero, sub_self]
    · let : (𝓝[<] (t - s)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_of_ne_zero hz⟩
      rw [drop, leftLim_eq_of_tendsto (tendsto_const_nhds : Tendsto (fun _ : ℝ≥0 => (1 : ℝ))
        (𝓝[<] (t - s)) (𝓝 1)), sub_self]

/-- At a positive time where the limit watch has no jump, the stopping
activation and the original watch can be aligned jointly. -/
theorem j1Tendsto_erased_at_continuous_stop {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (hf : ∀ n, IsCadlag (f n)) (hg : IsCadlag g) (h : J1Tendsto f g)
    {d : ℕ → ℝ≥0} {s : ℝ≥0} (hs : 0 < s) (hd : Tendsto d atTop (𝓝 s))
    (hno : drop g s = 0) :
    J1Tendsto (fun n t => if t < d n then f n t else 0) (fun t => if t < s then g t else 0) := by
  have hconst : J1Tendsto (fun (_ : ℕ) (_ : ℝ≥0) => (1 : ℝ)) (fun _ => 1) := by
    refine ⟨fun _ => OrderIso.refl _, ?_, fun _ => ?_⟩
    · exact Metric.tendstoUniformly_iff.mpr fun ε hε =>
        Eventually.of_forall fun _ _ => by simpa using hε
    · exact (tendsto_const_nhds (x := (1 : ℝ))).tendstoUniformlyOn_const _
  obtain ⟨a, ha, hmask, _⟩ := j1Tendsto_fromBirth hconst hs hd
  let F : Bool → ℕ → ℝ≥0 → ℝ := fun i => Bool.rec f (fun n => activationMask (d n)) i
  let G : Bool → ℝ≥0 → ℝ := fun i => Bool.rec g (activationMask s) i
  have hjoint : J1Tendsto (fun n t i => F i n t) (fun t i => G i t) := by
    apply j1Tendsto_pi_of_shared_activation
    · intro i n
      cases i
      · exact hf n
      · exact isCadlag_activationMask _
    · intro i
      cases i
      · exact hg
      · exact isCadlag_activationMask _
    · intro i
      cases i
      · exact h
      · exact ⟨a, ha, hmask⟩
    · intro i j t hij hi hj
      have H (hp : drop g t ≠ 0) (hm : drop (activationMask s) t ≠ 0) : False := by
        by_cases ht : t = s
        · exact hp (ht ▸ hno)
        · exact hm (by rw [drop_activationMask hs, ite_eq_right ht])
      cases i <;> cases j
      · exact (hij rfl).elim
      · exact (H hi hj).elim
      · exact (H hj hi).elim
      · exact (hij rfl).elim
  obtain ⟨c, hc, hpaths⟩ := hjoint
  have H (i : Bool) (T : ℝ≥0) :
      TendstoUniformlyOn (fun n t => F i n (c n t)) (G i) atTop (Iic T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hpaths T) ε hε] with n hn t ht
    exact (dist_le_pi_dist _ _ i).trans_lt (hn t ht)
  have hdrop : ∀ᶠ n in atTop, (1 / 2 : ℝ) < |drop (activationMask (d n)) (d n)| := by
    filter_upwards [hd.eventually (Ioi_mem_nhds hs)] with n hn
    rw [drop_activationMask hn, ite_eq_left rfl, abs_neg, abs_one]
    norm_num
  have hcd := eventually_clock_eq_of_jump (fun n => isCadlag_activationMask (d n))
    (isCadlag_activationMask s) hc (H true) hd (by norm_num) hdrop
  exact j1Tendsto_erased_at_aligned_split hc (H false) hcd

/-- Stopping a watch at its first freeze is sequentially continuous
at a regular cutoff below the starting value. -/
theorem j1Tendsto_erased_at_watchFreezeTime
    {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ} (hf : ∀ n, IsCadlag (f n)) (hg : IsCadlag g)
    (h : J1Tendsto f g) {b : ℝ} (hreg : RegularWatchCutoff b g) (hstart : b < g 0)
    {bn : ℕ → ℝ} (hbn : Tendsto bn atTop (𝓝 b)) :
    J1Tendsto (fun n t => if (t : ℝ≥0∞) < watchFreezeTime (bn n) (f n) then f n t else 0)
      (fun t => if (t : ℝ≥0∞) < watchFreezeTime b g then g t else 0) := by
  obtain ⟨c, hc, hp⟩ := h
  have htend := tendsto_watchFreezeTime hg hc hp hreg.1 hbn
  rcases eq_or_ne (watchFreezeTime b g) ⊤ with ht | hfin
  · refine ⟨c, hc, fun T => ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have H := htend.eventually_const_lt (show ((T + 1 : ℝ≥0) : ℝ≥0∞) < watchFreezeTime b g by
      rw [ht]; exact ENNReal.coe_lt_top)
    have hcT := (hc.tendsto_at T).eventually_lt_const (lt_add_of_pos_right T zero_lt_one)
    filter_upwards [H, hcT, Metric.tendstoUniformlyOn_iff.mp (hp T) ε hε] with n hn hn' hpath t htT
    have hr : (c n t : ℝ≥0∞) < watchFreezeTime (bn n) (f n) :=
      (ENNReal.coe_lt_coe.mpr (((c n).monotone htT).trans_lt hn')).trans hn
    rw [ite_eq_left hr, ht, ite_eq_left ENNReal.coe_lt_top]
    exact hpath t htT
  · let s := (watchFreezeTime b g).toNNReal
    have hs : watchFreezeTime b g = (s : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
    have hs₀ : 0 < s := by
      by_contra! hle
      have he := le_antisymm hle zero_le
      exact hstart.not_ge (watchFreezeTime_attained hg.isRightContinuous (he ▸ hs))
    by_cases hj : drop g s = 0
    · let d (n : ℕ) := (watchFreezeTime (bn n) (f n)).toNNReal
      have hd : Tendsto d atTop (𝓝 s) := (ENNReal.tendsto_toNNReal hfin).comp htend
      have hnfin := htend.eventually_ne hfin
      obtain ⟨c', hc', hstop⟩ := j1Tendsto_erased_at_continuous_stop hf hg ⟨c, hc, hp⟩ hs₀ hd hj
      refine ⟨c', hc', fun T => ?_⟩
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hnfin, Metric.tendstoUniformlyOn_iff.mp (hstop T) ε hε] with n hn ht t htT
      have he : watchFreezeTime (bn n) (f n) = (d n : ℝ≥0∞) := (ENNReal.coe_toNNReal hn).symm
      simpa only [he, hs, ENNReal.coe_lt_coe] using ht t htT
    · obtain ⟨δ, hδ, hbefore, hcross⟩ := gap_at_jump_watchFreezeTime hg hreg hs hj
      obtain ⟨a, ha, he⟩ :=
        (tendsto_entrance_and_j1Tendsto_erased_of_jump_passage ⟨c, hc, hp⟩
          hbn hδ hbefore hcross).2
      refine ⟨a, ha, fun T => ?_⟩
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (he T) ε hε] with n hn t ht
      rw [hs]
      have hnear := hn t ht
      by_cases hts : t < s
      · rw [ite_eq_left (ENNReal.coe_lt_coe.mpr hts)]
        rwa [ite_eq_left hts] at hnear
      · rw [ite_eq_right (fun h => hts (ENNReal.coe_lt_coe.mp h))]
        rwa [ite_eq_right hts] at hnear

/-- First freeze or retained split of a watch. The two thresholds
allow the discrete daughter size to differ from the watched drop. -/
@[expose] noncomputable def watchRetainedStop (a b : ℝ) (g : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  min (watchFreezeTime b g) (⨅ t : ℝ≥0, ⨅ _ : WatchRetainedSplit a b g t, (t : ℝ≥0∞))

theorem watchRetainedStop_eq_of_first_split {a b : ℝ} {g : ℝ≥0 → ℝ} {s : ℝ≥0}
    (hs : WatchRetainedSplit a b g s) (hfirst : ∀ t < s, ¬ WatchRetainedSplit a b g t) :
    watchRetainedStop a b g = (s : ℝ≥0∞) := by
  refine le_antisymm ((min_le_right _ _).trans (iInf_le_of_le s (iInf_le _ hs))) ?_
  refine le_min (le_watchFreezeTime_of_forall_lt fun t ht => hs.2 t ht.le) ?_
  exact le_iInf fun t => le_iInf fun ht => ENNReal.coe_le_coe.mpr (le_of_not_gt fun h => hfirst t h ht)

private theorem watchRetainedStop_eq_of_no_split {a b : ℝ} {g : ℝ≥0 → ℝ}
    (h : ∀ t, ¬ WatchRetainedSplit a b g t) : watchRetainedStop a b g = watchFreezeTime b g := by
  refine min_eq_left ?_
  exact le_iInf fun t => le_iInf fun ht => (h t ht).elim

theorem exists_first_watchRetainedSplit {g : ℝ≥0 → ℝ} (hg : IsCadlag g)
    {a b : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : WatchRetainedSplit a b g T) :
    ∃ t, WatchRetainedSplit a b g t ∧ ∀ u < t, ¬ WatchRetainedSplit a b g u := by
  have hfinite : {t : ℝ≥0 | t ≤ T ∧ WatchRetainedSplit a b g t}.Finite := by
    apply (BGW.Skorokhod.finite_setOf_jump_gt_cadlag hg ha T).subset
    intro t ht
    exact ⟨ht.1, ht.2.1.trans_le (by rw [BGW.Skorokhod.jumpSize, drop, abs_sub_comm]; exact le_abs_self _)⟩
  have hn : hfinite.toFinset.Nonempty := ⟨T, hfinite.mem_toFinset.mpr ⟨le_rfl, hT⟩⟩
  let t := hfinite.toFinset.min' hn
  obtain ⟨ht, ht'⟩ := hfinite.mem_toFinset.mp (Finset.min'_mem _ hn)
  refine ⟨t, ht', fun u hu h => hu.not_ge ?_⟩
  exact Finset.min'_le _ _ (hfinite.mem_toFinset.mpr ⟨hu.le.trans ht, h⟩)

/-- Depth-zero stopped observations of aligned watches converge at a
regular cutoff below the initial size. A first retained split uses the
original clock, while a continuous freeze uses a shared activation. -/
theorem j1Tendsto_erased_at_watchRetainedStop
    {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ} (hf : ∀ n, IsCadlag (f n)) (hg : IsCadlag g)
    (h : J1Tendsto f g) {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g) (hstart : b < g 0)
    {bDrop bValue : ℕ → ℝ} (hDrop : Tendsto bDrop atTop (𝓝 b))
    (hValue : Tendsto bValue atTop (𝓝 b)) :
    J1Tendsto (fun n t => if (t : ℝ≥0∞) < watchRetainedStop (bDrop n) (bValue n) (f n) then f n t else 0)
      (fun t => if (t : ℝ≥0∞) < watchRetainedStop b b g then g t else 0) := by
  obtain ⟨c, hc, hp⟩ := h
  by_cases hs : ∃ t, WatchRetainedSplit b b g t
  · obtain ⟨T, hT⟩ := hs
    obtain ⟨s, hs, hfirst⟩ := exists_first_watchRetainedSplit hg hb hT
    have H := eventually_aligned_first_watchRetainedSplit hf hg (hp s) hb hreg hs hfirst hDrop hValue
    rw [watchRetainedStop_eq_of_first_split hs hfirst]
    refine ⟨c, hc, fun R => ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [H, Metric.tendstoUniformlyOn_iff.mp (hp R) ε hε] with n hn hnear t ht
    rw [watchRetainedStop_eq_of_first_split hn.1 hn.2]
    by_cases hts : t < s
    · rw [ite_eq_left (ENNReal.coe_lt_coe.mpr hts),
        ite_eq_left (ENNReal.coe_lt_coe.mpr ((c n).strictMono hts))]
      exact hnear t ht
    · rw [ite_eq_right (fun h => hts (ENNReal.coe_lt_coe.mp h)),
        ite_eq_right (fun h => hts ((c n).lt_iff_lt.mp (ENNReal.coe_lt_coe.mp h))), dist_self]
      exact hε
  · push Not at hs
    rw [watchRetainedStop_eq_of_no_split hs]
    have hfreeze := tendsto_watchFreezeTime hg hc hp hreg.1 hValue
    have hnone (T : ℝ≥0) : ∀ᶠ n in atTop,
        ∀ t ≤ c n T, ¬ WatchRetainedSplit (bDrop n) (bValue n) (f n) t := by
      filter_upwards [eventually_aligned_watchRetainedSplit_iff hf hg (hp T) hb hreg hDrop hValue]
        with n hn t ht h
      let u := (c n).symm t
      have hu : u ≤ T := (c n).le_iff_le.mp (by simpa [u] using ht)
      exact hs u ((hn u hu).mp (by simpa [u] using h))
    rcases eq_or_ne (watchFreezeTime b g) ⊤ with ht | hfin
    · refine ⟨c, hc, fun R => ?_⟩
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have H := hfreeze.eventually_const_lt (show ((R + 1 : ℝ≥0) : ℝ≥0∞) < watchFreezeTime b g by
        rw [ht]; exact ENNReal.coe_lt_top)
      have hcR := (hc.tendsto_at R).eventually_lt_const (lt_add_of_pos_right R zero_lt_one)
      filter_upwards [H, hcR, hnone (R + 1), Metric.tendstoUniformlyOn_iff.mp (hp R) ε hε] with
        n hn hn' hnosplit hpath t htR
      have htc : c n t < c n (R + 1) := (c n).strictMono (htR.trans_lt (lt_add_of_pos_right R zero_lt_one))
      have hcut : (c n t : ℝ≥0∞) < watchRetainedStop (bDrop n) (bValue n) (f n) := by
        refine lt_min ((ENNReal.coe_lt_coe.mpr (((c n).monotone htR).trans_lt hn')).trans hn)
          ((ENNReal.coe_lt_coe.mpr htc).trans_le ?_)
        exact le_iInf fun u => le_iInf fun hu =>
          ENNReal.coe_le_coe.mpr (le_of_not_ge fun h => hnosplit u h hu)
      rw [ite_eq_left hcut, ht, ite_eq_left ENNReal.coe_lt_top]
      exact hpath t htR
    · let s := (watchFreezeTime b g).toNNReal
      have he : (s : ℝ≥0∞) = watchFreezeTime b g := ENNReal.coe_toNNReal hfin
      obtain ⟨u, hu, hs⟩ : ∃ u < s + 1, g u < b := strict_undershoot_after_watchFreezeTime hg hreg.1
        (he ▸ ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right s zero_lt_one))
      have H : ∀ᶠ n in atTop, ∀ t, ¬ WatchRetainedSplit (bDrop n) (bValue n) (f n) t := by
        filter_upwards [hnone (s + 1), ((hp (s + 1)).tendsto_at hu.le).eventually_lt hValue hs]
          with n hn hsmall t h
        rcases le_or_gt t (c n (s + 1)) with ht | ht
        · exact hn t ht h
        · exact hsmall.not_ge (h.2 (c n u) (((c n).monotone hu.le).trans ht.le)).le
      obtain ⟨c', hc', hpaths⟩ := j1Tendsto_erased_at_watchFreezeTime hf hg ⟨c, hc, hp⟩ hreg hstart hValue
      refine ⟨c', hc', fun R => ?_⟩
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [H, Metric.tendstoUniformlyOn_iff.mp (hpaths R) ε hε] with n hn hnear t ht
      rw [watchRetainedStop_eq_of_no_split hn]
      exact hnear t ht

theorem lt_watchRetainedStop_iff {g : ℝ≥0 → ℝ} (hg : IsCadlag g)
    {a b : ℝ} (ha : 0 < a) (t : ℝ≥0) :
    (t : ℝ≥0∞) < watchRetainedStop a b g ↔
      (∀ s ≤ t, b < g s) ∧ ∀ s ≤ t, ¬ WatchRetainedSplit a b g s := by
  constructor
  · intro ht
    refine ⟨fun s hs => lt_of_not_ge fun h => ht.not_ge ?_, fun s hs h => ht.not_ge ?_⟩
    · exact (min_le_left _ _).trans ((watchFreezeTime_le_of_le h).trans (ENNReal.coe_le_coe.mpr hs))
    · exact (min_le_right _ _).trans
        ((iInf_le_of_le s (iInf_le _ h)).trans (ENNReal.coe_le_coe.mpr hs))
  · rintro ⟨hvalue, hnosplit⟩
    have H : (t : ℝ≥0∞) < watchFreezeTime b g := by
      have h := le_watchFreezeTime_of_forall_lt fun s hs => hvalue s hs.le
      exact h.lt_of_ne (fun he => (hvalue t le_rfl).not_ge
        (watchFreezeTime_attained hg.isRightContinuous he.symm))
    by_cases h : ∃ T, WatchRetainedSplit a b g T
    · obtain ⟨T, hT⟩ := h
      obtain ⟨s, hs, hfirst⟩ := exists_first_watchRetainedSplit hg ha hT
      rw [watchRetainedStop_eq_of_first_split hs hfirst]
      exact ENNReal.coe_lt_coe.mpr (lt_of_not_ge fun h => hnosplit s h hs)
    · push Not at h
      rwa [watchRetainedStop_eq_of_no_split h]

/-- Erasing a càdlàg watch at a fixed time yields a càdlàg path. -/
theorem isCadlag_eraseAt {g : ℝ≥0 → ℝ} (hg : IsCadlag g) (s : ℝ≥0∞) :
    IsCadlag (fun t : ℝ≥0 => if (t : ℝ≥0∞) < s then g t else 0) := by
  by_cases hs : s = ⊤
  · simpa only [hs, ENNReal.coe_lt_top, ite_true] using hg
  · let r := s.toNNReal
    have hr : (r : ℝ≥0∞) = s := ENNReal.coe_toNNReal hs
    have he : (fun t : ℝ≥0 => if (t : ℝ≥0∞) < s then g t else 0) =
        fun t => (1 - activationMask r t) * g t := by
      funext t
      by_cases ht : t < r
      · rw [← hr, ite_eq_left (ENNReal.coe_lt_coe.mpr ht), activationMask_apply, ite_eq_left ht,
          sub_zero, one_mul]
      · rw [← hr, ite_eq_right (fun h => ht (ENNReal.coe_lt_coe.mp h)), activationMask_apply,
          ite_eq_right ht, sub_self, zero_mul]
    rw [he]
    exact (IsCadlag.const.sub (isCadlag_activationMask r)).mul hg

end GrowthFragmentationMartingales.T68R
