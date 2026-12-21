/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.InverseSamplingClock
public import PlanarMapsGrowthFragmentations.Paths.RankedJumps
public import PlanarMapsGrowthFragmentations.Proofs.Corollary19Synchronization

public section

open Set Filter PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.K4InverseSampling
open scoped ENNReal NNReal Topology
open PlanarMapsGrowthFragmentations.K11RankedJumps (aligned_drop_dist_le)

namespace GrowthFragmentationMartingales.T68R

theorem leftLim_meshPath {a t : ℝ≥0} (ha : 0 < a) (ht : 0 < t) (u : ℕ → ℝ) :
    Function.leftLim (meshPath a u) t = u (⌈a * t⌉₊ - 1) := by
  let time (s : ℝ≥0) : ℝ := (a : ℝ) * s
  have hc : Continuous time := continuous_const.mul NNReal.continuous_coe
  have htend : Tendsto time (𝓝[<] t) (𝓝[<] time t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.mpr hs) (NNReal.coe_pos.mpr ha)⟩
  let : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  apply leftLim_eq_of_tendsto
  have hl := (tendsto_pure_nhds (fun i : ℤ => u i.toNat) _).comp
    ((tendsto_floor_left_pure_ceil_sub_one (time t)).comp htend)
  have he : (⌈time t⌉ - 1).toNat = ⌈a * t⌉₊ - 1 := by
    have hceil : ⌈time t⌉.toNat = ⌈a * t⌉₊ := Int.ceil_toNat (time t)
    omega
  change Tendsto (fun s => u ⌊time s⌋₊) (𝓝[<] t) _
  simpa only [Function.comp_def, Int.floor_toNat, he] using hl

/-- Under the peeling-path and accumulated-clock hypotheses of `eq:cycleheight`,
the peeling transition aligned with an interior negative jump has convergent
drop size and activation height. The size is read from the two individual peel
states, so no difference of consecutive layer samples is needed. -/
theorem tendsto_peelDrop_and_activationLevel {a c : ℕ → ℝ≥0}
    (ha : Tendsto a atTop atTop) (hc : Tendsto c atTop atTop)
    {h : ℕ → ℕ → ℕ} {u : ℕ → ℕ → ℝ} {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    {align : ℕ → ℝ≥0 ≃o ℝ≥0} (halign : TendstoUniformly (fun n t => align n t) id atTop)
    (hu : ∀ T : ℝ≥0, TendstoUniformlyOn
      (fun n t => meshPath (a n) (u n) (align n t)) x atTop (Iic T))
    {ζ : ℝ≥0∞} {b : ℝ≥0 → ℝ≥0}
    (hb : ∀ T ∈ beforeAbsorption ζ, TendstoUniformlyOn
      (fun n => meshPath (a n) (fun j => (h n j : ℝ≥0) / c n)) b atTop (Iic T))
    (hbc : ContinuousOn b (beforeAbsorption ζ))
    {s : ℝ≥0} (hs : 0 < s) (hζ : s ∈ beforeAbsorption ζ) (hdrop : 0 < drop x s) :
    let i (n : ℕ) := ⌈a n * align n s⌉₊
    Tendsto (fun n => (u n (i n - 1) - u n (i n), activationLevel (c n) (h n) (i n))) atTop
      (𝓝 (drop x s, b s)) := by
  intro i
  have hdrop' : Tendsto (fun n => drop (meshPath (a n) (u n)) (align n s)) atTop (𝓝 (drop x s)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hu s) (ε / 4) (by positivity)] with n hn
    rw [Real.dist_eq]
    exact (aligned_drop_dist_le
      (K4Clocks.isCadlag_natFloorPath (a n : ℝ) (a n).2 (u n)) hx (align n) le_rfl
      (ε := ε / 4) (fun t ht => by rw [dist_comm]; exact (hn t ht).le)).trans_lt (by linarith)
  have hsize : Tendsto (fun n => u n (i n - 1) - u n (i n)) atTop (𝓝 (drop x s)) := by
    apply hdrop'.congr'
    filter_upwards [ha.eventually_gt_atTop 0, hdrop'.eventually_const_lt hdrop] with n han hpos
    have htime : 0 < align n s := zero_le.trans_lt ((align n).strictMono hs)
    have hleft := leftLim_meshPath han htime (u n)
    have hgrid : ⌊a n * align n s⌋₊ = i n := by
      by_contra hne
      have hfloor := Nat.floor_le_ceil (a n * align n s)
      have hf := Nat.lt_floor_add_one (a n * align n s)
      have hle : i n ≤ ⌊a n * align n s⌋₊ + 1 := by
        dsimp only [i]
        exact Nat.ceil_le.mpr (by simpa only [Nat.cast_add, Nat.cast_one] using hf.le)
      have he : i n - 1 = ⌊a n * align n s⌋₊ := by
        change ⌊a n * align n s⌋₊ ≠ i n at hne
        change ⌊a n * align n s⌋₊ ≤ i n at hfloor
        omega
      change 0 < Function.leftLim (meshPath (a n) (u n)) (align n s) -
        u n ⌊a n * align n s⌋₊ at hpos
      rw [hleft, show ⌈a n * align n s⌉₊ = i n from rfl, he, sub_self] at hpos
      exact (lt_irrefl _ hpos)
    simp only [drop, hleft, meshPath, hgrid, i]
  have htime := tendsto_ceil_cut ha (by simpa only [id_eq] using halign.tendsto_at s)
  obtain ⟨T, hsT, hT⟩ := exists_between (show (s : ℝ≥0∞) < ζ from hζ)
  have hTe : T ≠ ⊤ := (hT.trans_le le_top).ne
  let R := T.toNNReal
  have hR : (R : ℝ≥0∞) = T := ENNReal.coe_toNNReal hTe
  have hsR : s < R := by exact ENNReal.coe_lt_coe.mp (hR ▸ hsT)
  have hRζ : (R : ℝ≥0∞) < ζ := hR.symm ▸ hT
  exact hsize.prodMk_nhds (tendsto_activationLevel ha hc hb hs hsR hRζ
    (hbc.mono fun t ht => (ENNReal.coe_le_coe.mpr ht).trans_lt hRζ) htime)

/-- First entrance at a moving level converges to the corresponding
interior time of a strictly increasing limit clock. -/
private theorem tendsto_sampleIndex {a c : ℕ → ℝ≥0}
    (ha : Tendsto a atTop atTop) (hc : ∀ᶠ n in atTop, 0 < c n)
    {h : ℕ → ℕ → ℕ} (hm : ∀ n, Monotone (h n))
    {T s : ℝ≥0} (hs : s < T) {b : ℝ≥0 → ℝ≥0} (hbm : StrictMonoOn b (Iic T))
    (hb : TendstoUniformlyOn (fun n => meshPath (a n) (fun j => (h n j : ℝ≥0) / c n))
      b atTop (Iic T)) {k : ℕ → ℕ}
    (hk : Tendsto (fun n => (k n : ℝ≥0) / c n) atTop (𝓝 (b s))) :
    let j n := firstGE (fun i => (h n i : ℝ≥0)) (k n : ℝ≥0)
    (∀ᶠ n in atTop, ∃ i, (k n : ℝ≥0) ≤ (h n i : ℝ≥0)) ∧
      Tendsto (fun n => (j n : ℝ≥0) / a n) atTop (𝓝 s) := by
  intro j
  have above {v : ℝ≥0} (hv : s < v) (hvT : v ≤ T) :
      ∀ᶠ n in atTop, (k n : ℝ≥0) ≤ (h n ⌊a n * v⌋₊ : ℝ≥0) := by
    have H' := hk.eventually_lt (hb.tendsto_at hvT) (hbm hs.le hvT hv)
    filter_upwards [H', hc] with n hn hcn
    exact ((div_lt_div_iff_of_pos_right hcn).mp hn).le
  have hex : ∀ᶠ n in atTop, ∃ i, (k n : ℝ≥0) ≤ (h n i : ℝ≥0) :=
    (above hs le_rfl).mono fun n hn => ⟨⌊a n * T⌋₊, hn⟩
  refine ⟨hex, ?_⟩
  rw [tendsto_order]
  constructor
  · intro l hl
    obtain ⟨v, hlv, hvs⟩ := exists_between hl
    have H := (hb.tendsto_at (hvs.le.trans hs.le)).eventually_lt hk
      (hbm (hvs.le.trans hs.le) hs.le hvs)
    have hfloor := (tendsto_scaled_floor a ha (zero_le.trans_lt hlv)).eventually_const_lt
      (show (l : ℝ) < v from NNReal.coe_lt_coe.mpr hlv)
    filter_upwards [H, hfloor, hex, hc] with n hn hfn hn' hcn
    have hj : ⌊a n * v⌋₊ < j n := by
      by_contra! hle
      exact (not_lt_of_ge ((firstGE_spec hn').trans (Nat.cast_le.mpr (hm n hle))))
        ((div_lt_div_iff_of_pos_right hcn).mp hn)
    exact (show l < (⌊a n * v⌋₊ : ℝ≥0) / a n from
      NNReal.coe_lt_coe.mp (by exact_mod_cast hfn)).trans_le
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj.le) zero_le)
  · intro r hr
    obtain ⟨v, hsv, hvr⟩ := exists_between (lt_min hs hr)
    have hvr' := hvr.trans_le (min_le_right _ _)
    have hvT := hvr.le.trans (min_le_left _ _)
    filter_upwards [above hsv hvT, hex, ha.eventually_gt_atTop 0] with n hn hn' han
    exact ((div_le_iff₀ han).mpr ((Nat.cast_le.mpr (firstGE_le hn' hn)).trans
      (Nat.floor_le (zero_le : 0 ≤ a n * v)) |>.trans_eq (mul_comm _ _))).trans_lt hvr'

private theorem tendsto_readAtIndex {a : ℕ → ℝ≥0} (ha : Tendsto a atTop atTop)
    {u : ℕ → ℕ → ℝ} {x : ℝ≥0 → ℝ}
    {align : ℕ → ℝ≥0 ≃o ℝ≥0} (halign : TendstoUniformly (fun n t => align n t) id atTop)
    (hu : ∀ T : ℝ≥0, TendstoUniformlyOn
      (fun n t => meshPath (a n) (u n) (align n t)) x atTop (Iic T))
    {j : ℕ → ℕ} {s : ℝ≥0} {z : ℝ} {S : Set ℝ≥0}
    (hj : Tendsto (fun n => (j n : ℝ≥0) / a n) atTop (𝓝 s))
    (hside : ∀ᶠ n in atTop, (align n).symm ((j n : ℝ≥0) / a n) ∈ S)
    (hx : Tendsto x (𝓝[S] s) (𝓝 z)) :
    Tendsto (fun n => u n (j n)) atTop (𝓝 z) := by
  let v n := (align n).symm ((j n : ℝ≥0) / a n)
  have hv : Tendsto v atTop (𝓝 s) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp
      (K4Clocks.tendstoUniformly_orderIso_symm halign) (ε / 2) (half_pos hε),
      Metric.tendsto_nhds.mp hj (ε / 2) (half_pos hε)] with n hn hjn
    have H := hn ((j n : ℝ≥0) / a n)
    rw [id_eq, dist_comm] at H
    exact (dist_triangle (v n) ((j n : ℝ≥0) / a n) s).trans_lt (by linarith)
  have hz := hx.comp (tendsto_nhdsWithin_iff.mpr ⟨hv, hside⟩)
  rw [Metric.tendsto_nhds] at hz ⊢
  intro ε hε
  filter_upwards [hz (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp (hu (s + 1)) (ε / 2) (half_pos hε),
    hv.eventually_lt_const (lt_add_of_pos_right _ zero_lt_one),
    ha.eventually_gt_atTop 0] with n hn ha' hv' hapos
  have happ := ha' (v n) hv'.le
  rw [show align n (v n) = (j n : ℝ≥0) / a n from (align n).apply_symm_apply _,
    meshPath_index hapos] at happ
  rw [dist_comm] at happ
  change dist (x (v n)) z < _ at hn
  exact (dist_triangle _ (x (v n)) _).trans_lt (by linarith)

private theorem drop_sampledPath_at_grid {c : ℝ≥0} (hc : 0 < c)
    (h : ℕ → ℕ) (u : ℕ → ℝ) (k : ℕ)
    (h₀ : ∃ i, (k : ℝ≥0) ≤ (h i : ℝ≥0))
    (h₁ : ∃ i, (k + 1 : ℝ≥0) ≤ (h i : ℝ≥0)) :
    drop (sampledPath c h u) ((k + 1 : ℝ≥0) / c) =
      u (firstGE (fun i => (h i : ℝ≥0)) k) -
        u (firstGE (fun i => (h i : ℝ≥0)) (k + 1)) := by
  classical
  let v (k : ℕ) := if ∃ i, (k : ℝ≥0) ≤ (h i : ℝ≥0)
    then u (firstGE (fun i => (h i : ℝ≥0)) k) else 0
  have ht : 0 < ((k + 1 : ℕ) : ℝ≥0) / c := by positivity
  rw [← Nat.cast_one, ← Nat.cast_add]
  change drop (meshPath c v) (((k + 1 : ℕ) : ℝ≥0) / c) = _
  unfold drop
  rw [leftLim_meshPath hc ht, meshPath_index hc, mul_comm, div_mul_cancel₀ _ hc.ne',
    Nat.ceil_natCast, Nat.add_sub_cancel]
  simp only [v, h₀, Nat.cast_add, Nat.cast_one, h₁, ite_true]

/-- At the exact activation of the matched individual peel, the jump
of the sampled parent converges to the peeling-time jump. This allows
other peels at the same discrete height. -/
theorem tendsto_sampledDrop_at_matched_peel {a c : ℕ → ℝ≥0}
    (ha : Tendsto a atTop atTop) (hc : Tendsto c atTop atTop)
    {h : ℕ → ℕ → ℕ} (hm : ∀ n, Monotone (h n))
    {u : ℕ → ℕ → ℝ} {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    {align : ℕ → ℝ≥0 ≃o ℝ≥0} (halign : TendstoUniformly (fun n t => align n t) id atTop)
    (hu : ∀ T : ℝ≥0, TendstoUniformlyOn
      (fun n t => meshPath (a n) (u n) (align n t)) x atTop (Iic T))
    {b : ℝ≥0 → ℝ≥0} {s T : ℝ≥0} (hs : 0 < s) (hsT : s < T)
    (hb : TendstoUniformlyOn
      (fun n => meshPath (a n) (fun i => (h n i : ℝ≥0) / c n)) b atTop (Iic T))
    (hbc : ContinuousOn b (Iic T)) (hbm : StrictMonoOn b (Iic T)) :
    let i n := ⌈a n * align n s⌉₊
    Tendsto (fun n => drop (sampledPath (c n) (h n) (u n))
      (activationLevel (c n) (h n) (i n))) atTop (𝓝 (drop x s)) := by
  intro i
  let k n := h n (i n - 1)
  have hgrid := tendsto_ceil_cut ha (by simpa only [id_eq] using halign.tendsto_at s)
  have hi : ∀ᶠ n in atTop, 0 < i n := by
    filter_upwards [ha.eventually_gt_atTop 0] with n hn
    have hs' : 0 < align n s := by
      have hh := (align n).strictMono hs
      rw [show align n 0 = 0 from (align n).map_bot] at hh
      exact hh
    exact Nat.ceil_pos.mpr (mul_pos hn hs')
  have hclock (R : ℝ≥0) (hR : (R : ℝ≥0∞) < T) :
      TendstoUniformlyOn (fun n => meshPath (a n) (fun q => (h n q : ℝ≥0) / c n))
        b atTop (Iic R) :=
    hb.mono (Iic_subset_Iic.mpr (ENNReal.coe_lt_coe.mp hR).le)
  obtain ⟨V, hsV, hVT⟩ := exists_between hsT
  have hcpos := hc.eventually_gt_atTop 0
  have hK : Tendsto (fun n => (k n : ℝ≥0) / c n) atTop (𝓝 (b s)) :=
    tendsto_height_at_index ha hclock hsV (ENNReal.coe_lt_coe.mpr hVT)
      (hbc.mono (Iic_subset_Iic.mpr hVT.le)) (tendsto_previous_index ha hgrid)
  have hvan : Tendsto (fun n => (1 : ℝ≥0) / c n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hc
  have hK' : Tendsto (fun n => ((k n + 1 : ℕ) : ℝ≥0) / c n) atTop (𝓝 (b s)) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using hK.add hvan
  obtain ⟨hex₀, hj₀⟩ := tendsto_sampleIndex ha hcpos hm hsT hbm hb hK
  obtain ⟨hex₁, hj₁⟩ := tendsto_sampleIndex ha hcpos hm hsT hbm hb hK'
  let j₀ n := firstGE (fun j => (h n j : ℝ≥0)) (k n)
  let j₁ n := firstGE (fun j => (h n j : ℝ≥0)) ((k n + 1 : ℕ) : ℝ≥0)
  have hbefore : ∀ᶠ n in atTop, (align n).symm ((j₀ n : ℝ≥0) / a n) ∈ Iio s := by
    filter_upwards [hex₀, hi, ha.eventually_gt_atTop 0] with n hn hin han
    have hle : j₀ n ≤ i n - 1 := firstGE_le hn le_rfl
    have hlt : j₀ n < i n := hle.trans_lt (Nat.sub_lt hin zero_lt_one)
    exact (align n).symm_apply_lt.mpr (lt_of_not_ge (fun hge =>
      (not_le_of_gt hlt) ((ceil_cut_le_iff han _ _).mpr hge)))
  have hafter : ∀ᶠ n in atTop, (align n).symm ((j₁ n : ℝ≥0) / a n) ∈ Ici s := by
    filter_upwards [hex₁, hi, ha.eventually_gt_atTop 0] with n hn hin han
    have hle : i n ≤ j₁ n := by
      by_contra! hlt
      have hh := hm n (show j₁ n ≤ i n - 1 by omega)
      have hfirst : k n + 1 ≤ h n (j₁ n) := Nat.cast_le.mp (firstGE_spec hn)
      exact (Nat.not_succ_le_self (k n)) (hfirst.trans hh)
    exact (align n).le_symm_apply.mpr ((ceil_cut_le_iff han _ _).mp hle)
  have pre := tendsto_readAtIndex ha halign hu hj₀ hbefore (hx.tendsto_nhdsLT_leftLim s)
  have post := tendsto_readAtIndex ha halign hu hj₁ hafter (continuousWithinAt_Ioi_iff_Ici.mp (hx.isRightContinuous s)).tendsto
  refine (pre.sub post).congr' ?_
  filter_upwards [hi, hcpos, hex₀, hex₁] with n hn hcn h₀ h₁
  rw [activationLevel, ite_eq_right hn.ne']
  change _ = drop (sampledPath (c n) (h n) (u n)) (((k n + 1 : ℕ) : ℝ≥0) / c n)
  push_cast
  exact (drop_sampledPath_at_grid hcn (h n) (u n) (k n) h₀ (by exact_mod_cast h₁)).symm

/-- The height-time alignment sends the limiting time of a positive
peeling drop to the exact activation of the matching discrete peel. -/
theorem eventually_heightClock_eq_matched_activation {a c : ℕ → ℝ≥0}
    (ha : Tendsto a atTop atTop) (hc : Tendsto c atTop atTop)
    {h : ℕ → ℕ → ℕ} (hm : ∀ n, Monotone (h n))
    {u : ℕ → ℕ → ℝ} {x Z : ℝ≥0 → ℝ} (hx : IsCadlag x) (hZ : IsCadlag Z)
    {align clock : ℕ → ℝ≥0 ≃o ℝ≥0}
    (halign : TendstoUniformly (fun n t => align n t) id atTop)
    (hu : ∀ T : ℝ≥0, TendstoUniformlyOn
      (fun n t => meshPath (a n) (u n) (align n t)) x atTop (Iic T))
    (hclock : TendstoUniformly (fun n t => clock n t) id atTop)
    (hpath : ∀ T : ℝ≥0, TendstoUniformlyOn
      (fun n t => sampledPath (c n) (h n) (u n) (clock n t)) Z atTop (Iic T))
    {b : ℝ≥0 → ℝ≥0} {s T : ℝ≥0} (hs : 0 < s) (hsT : s < T)
    (hb : TendstoUniformlyOn
      (fun n => meshPath (a n) (fun i => (h n i : ℝ≥0) / c n)) b atTop (Iic T))
    (hbc : ContinuousOn b (Iic T)) (hbm : StrictMonoOn b (Iic T)) (hd : 0 < drop x s) :
    ∀ᶠ n in atTop, clock n (b s) = activationLevel (c n) (h n) ⌈a n * align n s⌉₊ := by
  let i n := ⌈a n * align n s⌉₊
  let z n := activationLevel (c n) (h n) (i n)
  have hgrid : Tendsto (fun n => (i n : ℝ≥0) / a n) atTop (𝓝 s) :=
    tendsto_ceil_cut ha (by simpa only [id_eq] using halign.tendsto_at s)
  have h' (R : ℝ≥0) (hR : (R : ℝ≥0∞) < T) :
      TendstoUniformlyOn (fun n => meshPath (a n) (fun q => (h n q : ℝ≥0) / c n))
        b atTop (Iic R) :=
    hb.mono (Iic_subset_Iic.mpr (ENNReal.coe_lt_coe.mp hR).le)
  obtain ⟨V, hsV, hVT⟩ := exists_between hsT
  have hz : Tendsto z atTop (𝓝 (b s)) :=
    tendsto_activationLevel ha hc h' hs hsV (ENNReal.coe_lt_coe.mpr hVT)
      (hbc.mono (Iic_subset_Iic.mpr hVT.le)) hgrid
  have hd' := tendsto_sampledDrop_at_matched_peel ha hc hm hx halign hu hs hsT hb hbc hbm
  have hlarge := hd'.abs.eventually_const_lt (show drop x s / 2 < |drop x s| by
    rw [abs_of_pos hd]
    exact half_lt_self hd)
  exact Corollary19Node.eventually_clock_eq_of_jump
    (fun n => isCadlag_sampledPath (c n) (h n) (u n)) hZ hclock hpath hz (half_pos hd) hlarge

end GrowthFragmentationMartingales.T68R
