/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.RootWeightLimit

/-!
Identify the last peel before a moving cutoff freezes the root. Read both
perimeters at that peel on the same clock, so the surviving side and the
discarded side can be added to the earlier frozen weights.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open K4InverseSampling Corollary19Node
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.T68P

open T68 T68R PlanarMapsGrowthFragmentations.PeelingD2

private theorem meshPath_at_index {a : ℝ≥0} (ha : 0 < a) (u : ℕ → ℝ) (i : ℕ) :
    meshPath a u ((i : ℝ≥0) / a) = u i := by
  rw [meshPath, mul_div_cancel₀ _ ha.ne', Nat.floor_natCast]

/-- At the first frozen mesh index the physical time is the index
divided by the mesh rate. -/
theorem watchFreezeTime_mesh_of_first {a : ℝ≥0} (ha : 0 < a) {u : ℕ → ℝ} {b : ℝ}
    {i : ℕ} (hi : u i ≤ b) (hprev : ∀ j < i, b < u j) :
    watchFreezeTime b (meshPath a u) = (((i : ℝ≥0) / a : ℝ≥0) : ℝ≥0∞) := by
  apply le_antisymm
  · exact watchFreezeTime_le_of_le ((meshPath_at_index ha u i).symm ▸ hi)
  · apply le_watchFreezeTime_of_forall_lt
    intro t ht
    apply hprev
    apply (Nat.floor_lt (zero_le : 0 ≤ a * t)).mpr
    rw [mul_comm]
    exact (lt_div_iff₀ ha).mp ht

private theorem tendsto_eval_at_continuity_of_aligned
    {f : ℕ → Path} {g : Path} {c : ℕ → ℝ≥0 ≃o ℝ≥0}
    (hc : TendstoUniformly (fun n t => c n t) id atTop)
    (hu : ∀ T, TendstoUniformlyOn (fun n t => f n (c n t)) g atTop (Iic T))
    {s : ℝ≥0} (hg : ContinuousAt g s) {d : ℕ → ℝ≥0} (hd : Tendsto d atTop (𝓝 s)) :
    Tendsto (fun n => f n (d n)) atTop (𝓝 (g s)) := by
  let v (n : ℕ) := (c n).symm (d n)
  have hv : Tendsto v atTop (𝓝 s) := by
    rw [Metric.tendsto_nhds] at hd ⊢
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp
      (K4Clocks.tendstoUniformly_orderIso_symm hc) (ε / 2) (half_pos hε),
      hd (ε / 2) (half_pos hε)] with n hn hdn
    exact (dist_triangle (v n) (d n) s).trans_lt (by
      have hh := hn (d n)
      change dist (d n) (v n) < ε / 2 at hh
      rw [dist_comm] at hh
      linarith)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hv.eventually_lt_const (lt_add_of_pos_right s zero_lt_one),
    Metric.tendsto_nhds.mp (hg.tendsto.comp hv) (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp (hu (s + 1)) (ε / 2) (half_pos hε)] with n hV hG hF
  have hh := hF (v n) hV.le
  rw [show c n (v n) = d n from (c n).apply_symm_apply _] at hh
  rw [dist_comm] at hh
  change dist (g (v n)) (g s) < ε / 2 at hG
  exact (dist_triangle _ (g (v n)) _).trans_lt (by linarith)

private theorem eventually_watchFreezeTime_eq_aligned
    {f : ℕ → Path} {g : Path} (hg : IsCadlag g)
    {c : ℕ → ℝ≥0 ≃o ℝ≥0} {s : ℝ≥0} {b : ℝ} (hreg : RegularWatchCutoff b g)
    (hpath : TendstoUniformlyOn (fun n t => f n (c n t)) g atTop (Iic s))
    {bn : ℕ → ℝ} (hbn : Tendsto bn atTop (𝓝 b))
    (hs : watchFreezeTime b g = (s : ℝ≥0∞)) (hj : drop g s ≠ 0) :
    ∀ᶠ n in atTop, watchFreezeTime (bn n) (f n) = (c n s : ℝ≥0∞) := by
  obtain ⟨δ, hδ, hbefore, hcross⟩ := gap_at_jump_watchFreezeTime hg hreg hs hj
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hpath (δ / 3) (by positivity),
    Metric.tendsto_nhds.mp hbn (δ / 3) (by positivity)] with n hn hBn
  rw [Real.dist_eq, abs_lt] at hBn
  refine le_antisymm (watchFreezeTime_le_of_le ?_) (le_watchFreezeTime_of_forall_lt ?_)
  · have hh := hn s le_rfl
    rw [Real.dist_eq, abs_lt] at hh
    linarith
  · intro t ht
    let r := (c n).symm t
    have hr : r < s := (c n).symm_apply_lt.mpr ht
    have hh := hn r hr.le
    rw [(c n).apply_symm_apply t, Real.dist_eq, abs_lt] at hh
    linarith [hbefore r hr]

/-- On a moving lattice cutoff, simultaneous convergence of the two
half-perimeters adjacent to the first freeze. The continuous-freeze
case reads at two neighboring times. The jump-freeze case uses the
exact jump match of the common clock. -/
theorem tendsto_mesh_freeze_endpoints
    {a : ℕ → ℝ≥0} (ha : ∀ n, 0 < a n) (haInf : Tendsto a atTop atTop)
    {u : ℕ → ℕ → ℝ} {g : Path} (hg : IsCadlag g)
    (h : J1Tendsto (fun n => meshPath (a n) (u n)) g)
    {b : ℝ} (hreg : RegularWatchCutoff b g)
    {bn : ℕ → ℝ} (hb : Tendsto bn atTop (𝓝 b))
    {s : ℝ≥0} (hs : watchFreezeTime b g = (s : ℝ≥0∞))
    (N : ℕ → ℕ) (hN : ∀ᶠ n in atTop, u n (N n + 1) ≤ bn n ∧ ∀ j ≤ N n, bn n < u n j) :
    Tendsto (fun n => u n (N n)) atTop (𝓝 (Function.leftLim g s)) ∧
      Tendsto (fun n => u n (N n + 1)) atTop (𝓝 (g s)) := by
  let f (n : ℕ) := meshPath (a n) (u n)
  let t (n : ℕ) := ((N n + 1 : ℕ) : ℝ≥0) / a n
  let t₀ (n : ℕ) := ((N n : ℕ) : ℝ≥0) / a n
  have hτ : ∀ᶠ n in atTop, watchFreezeTime (bn n) (f n) = (t n : ℝ≥0∞) :=
    hN.mono fun n hn => watchFreezeTime_mesh_of_first (ha n) hn.1
      (fun j hj => hn.2 j (Nat.lt_succ_iff.mp hj))
  obtain ⟨c, hc, hfg⟩ := h
  have hfreeze := tendsto_watchFreezeTime hg hc hfg hreg.1 hb
  rw [hs] at hfreeze
  have ht : Tendsto t atTop (𝓝 s) :=
    (ENNReal.tendsto_toNNReal ENNReal.coe_ne_top).comp (hfreeze.congr' hτ)
  have htpos (n : ℕ) : 0 < t n := div_pos (by positivity) (ha n)
  have hvalue (n : ℕ) : f n (t n) = u n (N n + 1) := meshPath_at_index (ha n) (u n) _
  have hzero (n : ℕ) : f n (t₀ n) = u n (N n) := meshPath_at_index (ha n) (u n) _
  by_cases hj : drop g s = 0
  · have he : Function.leftLim g s = g s := sub_eq_zero.mp hj
    have hgood : ContinuousAt g s := by
      have hR := (continuousWithinAt_Ioi_iff_Ici.mp (hg.isRightContinuous s)).tendsto
      have hL : Tendsto g (𝓝[<] s) (𝓝 (g s)) := he ▸ hg.tendsto_nhdsLT_leftLim s
      rw [ContinuousAt, ← nhdsWithin_univ, ← Iio_union_Ici, nhdsWithin_union]
      exact hL.sup hR
    have hsmall : Tendsto (fun n => (1 : ℝ) / (a n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr haInf)
    have ht₀ : Tendsto t₀ atTop (𝓝 s) := by
      apply NNReal.tendsto_coe.mp
      have H := (NNReal.tendsto_coe.mpr ht).sub hsmall
      rw [sub_zero] at H
      refine H.congr fun n => ?_
      simp only [t, t₀, NNReal.coe_div, Nat.cast_add, Nat.cast_one, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
      rw [add_div, add_sub_cancel_right]
    exact ⟨by
      rw [he]
      exact (tendsto_eval_at_continuity_of_aligned hc hfg hgood ht₀).congr hzero,
      (tendsto_eval_at_continuity_of_aligned hc hfg hgood ht).congr hvalue⟩
  · have he := eventually_watchFreezeTime_eq_aligned hg hreg (hfg s) hb hs hj
    have ht' : ∀ᶠ n in atTop, c n s = t n :=
      (he.and hτ).mono fun _ hn => ENNReal.coe_inj.mp (hn.1.symm.trans hn.2)
    have hpost : Tendsto (fun n => f n (t n)) atTop (𝓝 (g s)) :=
      ((hfg s).tendsto_at le_rfl).congr' (ht'.mono fun n hn => congrArg (f n) hn)
    have hcad (n : ℕ) : IsCadlag (f n) :=
      K4Clocks.isCadlag_natFloorPath (a n : ℝ) (a n).2 (u n)
    have hdrop := tendsto_drop_of_clock hcad hg hfg ht'
    have hpre : Tendsto (fun n => Function.leftLim (f n) (t n)) atTop (𝓝 (Function.leftLim g s)) := by
      simpa only [drop, sub_add_cancel] using hdrop.add hpost
    refine ⟨hpre.congr fun n => ?_, hpost.congr hvalue⟩
    rw [show f n = meshPath (a n) (u n) from rfl, leftLim_meshPath (ha n) (htpos n),
      show a n * t n = ((N n + 1 : ℕ) : ℝ≥0) from mul_div_cancel₀ _ (ha n).ne',
      Nat.ceil_natCast, Nat.add_sub_cancel]

/-- Before a freeze with no retained split, the moving cutoff replay
has a single retained cycle up to its terminal own peel. -/
theorem exists_eventually_first_mesh_freeze
    {a : ℕ → ℝ≥0} (ha : ∀ n, 0 < a n) {u : ℕ → ℕ → ℝ} {g : Path}
    (hg : IsCadlag g) (h : J1Tendsto (fun n => meshPath (a n) (u n)) g)
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g) (hstart : b < g 0)
    {bn dn : ℕ → ℝ} (hbn : Tendsto bn atTop (𝓝 b)) (hdn : Tendsto dn atTop (𝓝 b))
    {s : ℝ≥0} (hs : watchFreezeTime b g = (s : ℝ≥0∞))
    (hno : ∀ t, ¬ WatchRetainedSplit b b g t) :
    ∃ N : ℕ → ℕ, (∀ᶠ n in atTop, u n (N n + 1) ≤ bn n ∧
      (∀ j ≤ N n, bn n < u n j) ∧ (∀ j < N n, u n j - u n (j + 1) ≤ dn n)) ∧
      Tendsto (fun n => ((N n + 1 : ℕ) : ℝ≥0) / a n) atTop (𝓝 s) := by
  let f (n : ℕ) := meshPath (a n) (u n)
  have hcad (n : ℕ) : IsCadlag (f n) := K4Clocks.isCadlag_natFloorPath (a n : ℝ) (a n).2 (u n)
  obtain ⟨clock, hc, hfg⟩ := h
  obtain ⟨v, hvs, hv⟩ := strict_undershoot_after_watchFreezeTime hg hreg.1
    (hs.symm ▸ ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right s zero_lt_one))
  have hsmall := ((hfg (s + 1)).tendsto_at hvs.le).eventually_lt hbn hv
  have hlarge : ∀ᶠ n in atTop, bn n < u n 0 := by
    have H := hbn.eventually_lt ((hfg (s + 1)).tendsto_at (show (0 : ℝ≥0) ≤ s + 1 from zero_le)) hstart
    filter_upwards [H] with n hn
    have hclock0 : clock n 0 = 0 := (clock n).map_bot
    simpa only [hclock0, meshPath, mul_zero, Nat.floor_zero] using hn
  let E (n : ℕ) : Prop := ∃ i : ℕ, u n i ≤ bn n
  let N (n : ℕ) := if he : E n then Nat.find he - 1 else 0
  have hN : ∀ᶠ n in atTop, u n (N n + 1) ≤ bn n ∧
      (∀ j ≤ N n, bn n < u n j) ∧ ((N n + 1 : ℕ) : ℝ≥0) / a n ≤ clock n (s + 1) := by
    filter_upwards [hsmall, hlarge] with n hn hln
    have hex : E n := ⟨⌊a n * clock n v⌋₊, hn.le⟩
    have hpos : 0 < Nat.find hex := by
      by_contra! h
      exact hln.not_ge ((Nat.eq_zero_of_le_zero h) ▸ Nat.find_spec hex)
    have hidx : N n + 1 = Nat.find hex := by simp only [N, dite_eq_left hex]; omega
    rw [hidx]
    refine ⟨Nat.find_spec hex, fun j hj => lt_of_not_ge (Nat.find_min hex (by omega)), ?_⟩
    apply (div_le_iff₀ (ha n)).mpr
    rw [mul_comm]
    exact (Nat.cast_le.mpr (Nat.find_min' hex hn.le)).trans
      ((Nat.floor_le zero_le).trans (mul_le_mul_of_nonneg_left ((clock n).monotone hvs.le) zero_le))
  have hno' : ∀ᶠ n in atTop, ∀ t ≤ clock n (s + 1), ¬ WatchRetainedSplit (dn n) (bn n) (f n) t := by
    filter_upwards [eventually_aligned_watchRetainedSplit_iff hcad hg (hfg (s + 1)) hb hreg hdn hbn]
      with n hmatch t ht ht'
    exact hno _ ((hmatch _ ((clock n).symm_apply_le.mpr ht)).mp (by rwa [OrderIso.apply_symm_apply]))
  have hfull : ∀ᶠ n in atTop, u n (N n + 1) ≤ bn n ∧
      (∀ j ≤ N n, bn n < u n j) ∧ (∀ j < N n, u n j - u n (j + 1) ≤ dn n) := by
    filter_upwards [hN, hno', hdn.eventually_const_lt hb] with n hn hn' hd
    refine ⟨hn.1, hn.2.1, fun j hj => le_of_not_gt fun hdrop => ?_⟩
    let T : ℝ≥0 := (N n : ℝ≥0) / a n
    have hT : T ≤ clock n (s + 1) :=
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (N n)) (ha n).le).trans hn.2.2
    have hgrid : ⌊a n * T⌋₊ = N n := by
      rw [show a n * T = (N n : ℝ≥0) from mul_div_cancel₀ _ (ha n).ne', Nat.floor_natCast]
    obtain ⟨t, ht, ht'⟩ := (exists_mesh_jump_iff (ha n) hd (t := T) (u := u n)).mpr
      ⟨j, hgrid.symm ▸ hj, hdrop⟩
    exact hn' t (ht.trans hT) ⟨ht', fun v hv =>
      (mesh_prefix_iff (ha n)).mpr (hgrid.symm ▸ hn.2.1) v (hv.trans ht)⟩
  refine ⟨N, hfull, ?_⟩
  have hτ : ∀ᶠ n in atTop, watchFreezeTime (bn n) (f n) = ((((N n + 1 : ℕ) : ℝ≥0) / a n : ℝ≥0) : ℝ≥0∞) := by
    exact hN.mono fun n hn => watchFreezeTime_mesh_of_first (ha n) hn.1
      (fun j hj => hn.2.1 j (Nat.lt_succ_iff.mp hj))
  have ht := tendsto_watchFreezeTime hg hc hfg hreg.1 hbn
  rw [hs] at ht
  exact (ENNReal.tendsto_toNNReal ENNReal.coe_ne_top).comp (ht.congr' hτ)

/-- The normalized terminal filling has the expected power limit at a
positive limiting mass. -/
theorem tendsto_terminalFillingWeight {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {p k : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    {z : ℝ} (hz : 0 < z) (hk : Tendsto (fun n => (k n : ℝ) / p n) atTop (𝓝 z)) :
    Tendsto (fun n => terminalFillingWeight q γ (p n) (k n)) atTop
      (𝓝 (N20.birthWeight (θ + 1 / 2) z)) := by
  rw [N20.birthWeight, ite_eq_left hz]
  have h := (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_fDown_ratio hq hp hz hk)
  refine h.congr' ?_
  filter_upwards [hk.eventually (Ioi_mem_nhds hz)] with n hn
  have hn' : k n ≠ 0 := by
    intro he
    simp [he] at hn
  exact (ite_eq_right hn').symm

set_option maxHeartbeats 600000 in
/-- The halted map projection at an ordinary root freeze dominates the
complete strict-prefix lower-root jump sum and both terminal-side powers.
All three contributions come from the same halted frontier. -/
theorem jumpPowers_add_terminal_le_liminf_cutoffHaltAreaDensity
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {p : ℕ → ℕ} (hpos : ∀ n, 0 < p n) (hp : Tendsto p atTop atTop)
    (m : ℕ → BMap) [∀ n, Finite (m n).Dart]
    (K : ℕ → ℕ) {g : Path} (hg : IsCadlag g)
    (h : J1Tendsto (fun n => meshPath (Real.toNNReal ((p n : ℝ) ^ θ))
      (fun i => (layerAlgorithm.perimLargest (m n) i : ℝ) / p n)) g)
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g) (hstart : b < g 0)
    (hK : Tendsto (fun n => (K n : ℝ) / p n) atTop (𝓝 b))
    {s : ℝ≥0} (hs : 0 < s) (hfreeze : watchFreezeTime b g = (s : ℝ≥0∞))
    (hno : ∀ t, ¬ WatchRetainedSplit b b g t) :
    (∑' t : {t : ℝ≥0 // t < s ∧ 0 < negJump g t},
        ENNReal.ofReal (negJump g t ^ (θ + 1 / 2))) +
      N20.birthWeight (θ + 1 / 2) (g s) + N20.birthWeight (θ + 1 / 2) (drop g s) ≤
      liminf (fun n => cutoffHaltAreaDensity q γ (p n) (K n) (m n)) atTop := by
  let a (n : ℕ) := Real.toNNReal ((p n : ℝ) ^ θ)
  let P (n i : ℕ) := layerAlgorithm.perimLargest (m n) i
  let u (n i : ℕ) : ℝ := (P n i : ℝ) / p n
  let f (n : ℕ) := meshPath (a n) (u n)
  let bn (n : ℕ) : ℝ := (K n : ℝ) / p n
  let dn (n : ℕ) : ℝ := ((K n : ℝ) + 1) / p n
  have hpR (n : ℕ) : 0 < (p n : ℝ) := Nat.cast_pos.mpr (hpos n)
  have hscale (n : ℕ) := Real.rpow_pos_of_pos (hpR n) θ
  have ha (n : ℕ) : 0 < a n := Real.toNNReal_pos.mpr (hscale n)
  have haR (n : ℕ) : (a n : ℝ) = (p n : ℝ) ^ θ := Real.coe_toNNReal _ (hscale n).le
  have hpInf : Tendsto (fun n => (p n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hp
  have hθ : 0 < θ := (by norm_num : (0 : ℝ) < 1 / 2).trans hq.2.2.2.1
  have haInf : Tendsto a atTop atTop := Real.tendsto_toNNReal_atTop.comp ((tendsto_rpow_atTop hθ).comp hpInf)
  have hsmall : Tendsto (fun n => (1 : ℝ) / p n) atTop (𝓝 0) := hpInf.const_div_atTop 1
  have hd : Tendsto dn atTop (𝓝 b) := by
    simpa only [dn, add_div, add_zero] using hK.add hsmall
  obtain ⟨N, hN, ht⟩ := exists_eventually_first_mesh_freeze ha hg h hb hreg hstart hK hd hfreeze hno
  obtain ⟨hleft, hright⟩ := tendsto_mesh_freeze_endpoints ha haInf hg h hreg hK hfreeze N
    (hN.mono fun _ hn => ⟨hn.1, hn.2.1⟩)
  have hstem : ∀ᶠ n in atTop, P n (N n + 1) ≤ K n ∧
      (∀ j ≤ N n, K n < P n j) ∧ (∀ j < N n, P n j ≤ P n (j + 1) + K n + 1) := by
    filter_upwards [hN] with n hn
    refine ⟨?_, fun j hj => ?_, fun j hj => ?_⟩
    · exact_mod_cast (div_le_div_iff_of_pos_right (hpR n)).mp hn.1
    · exact_mod_cast (div_lt_div_iff_of_pos_right (hpR n)).mp (hn.2.1 j hj)
    · have he := hn.2.2 j hj
      change ((P n j : ℝ) / p n) - (P n (j + 1) : ℝ) / p n ≤ ((K n : ℝ) + 1) / p n at he
      rw [← sub_div, div_le_div_iff_of_pos_right (hpR n), sub_le_iff_le_add] at he
      have hh : (P n j : ℝ) ≤ (P n (j + 1) : ℝ) + K n + 1 := by linarith
      exact_mod_cast hh
  have hlast (T : ℝ≥0) (hT : T < s) :
      ∀ᶠ n in atTop, ⌊(p n : ℝ) ^ θ * (T : ℝ)⌋₊ ≤ N n := by
    filter_upwards [ht.eventually_const_lt hT] with n hn
    have H := (lt_div_iff₀ (ha n)).mp hn
    rw [mul_comm] at H
    have hf := (Nat.floor_lt zero_le).mpr H
    rw [← haR, ← NNReal.coe_mul]
    exact Nat.lt_succ_iff.mp hf
  let k₀ (n : ℕ) := P n (N n + 1)
  let k₁ (n : ℕ) := P n (N n) - P n (N n + 1) - 1
  have hk₀ : Tendsto (fun n => (k₀ n : ℝ) / p n) atTop (𝓝 (g s)) := hright
  have hk₁ : Tendsto (fun n => (k₁ n : ℝ) / p n) atTop (𝓝 (drop g s)) := by
    have H := (hleft.sub hright).sub hsmall
    rw [sub_zero] at H
    refine H.congr' ?_
    filter_upwards [hstem] with n hn
    have hm : P n (N n + 1) < P n (N n) := hn.1.trans_lt (hn.2.1 _ le_rfl)
    change (P n (N n) : ℝ) / p n - (P n (N n + 1) : ℝ) / p n - 1 / (p n : ℝ) =
      (k₁ n : ℝ) / p n
    rw [show (k₁ n : ℝ) = (P n (N n) : ℝ) - P n (N n + 1) - 1 by
      dsimp only [k₁]
      rw [Nat.cast_sub (by omega), Nat.cast_sub hm.le, Nat.cast_one], sub_div, sub_div]
  have hweight (k : ℕ → ℕ) {z : ℝ} (hk : Tendsto (fun n => (k n : ℝ) / p n) atTop (𝓝 z)) :
      ∃ V : ℕ → ℝ≥0∞, Tendsto V atTop (𝓝 (N20.birthWeight (θ + 1 / 2) z)) ∧
        ∀ n, V n ≤ terminalFillingWeight q γ (p n) (k n) := by
    by_cases hz : 0 < z
    · exact ⟨_, tendsto_terminalFillingWeight hq hp hz hk, fun _ => le_rfl⟩
    · exact ⟨fun _ => 0, by simp [N20.birthWeight, hz], fun _ => zero_le⟩
  obtain ⟨V₀, hV₀, hle₀⟩ := hweight k₀ hk₀
  obtain ⟨V₁, hV₁, hle₁⟩ := hweight k₁ hk₁
  rw [ENNReal.tsum_eq_iSup_sum, ENNReal.iSup_add, ENNReal.iSup_add]
  refine iSup_le fun S => ?_
  let t (j : S) : ℝ≥0 := j.val.val
  have hti : Function.Injective t := fun _ _ he => Subtype.ext (Subtype.ext he)
  have hmax : S.sup (fun u => u.val) < s := Finset.sup_lt_iff hs |>.mpr
    (fun j _ => j.property.1)
  obtain ⟨T, hST, hTs⟩ := exists_between hmax
  have hjT (j : S) : t j < T := (Finset.le_sup (f := fun u => u.val) j.property).trans_lt hST
  have hdrop (j : S) : 0 < negJump g (t j) := j.val.property.2
  have hcad (n : ℕ) : IsCadlag (f n) := K4Clocks.isCadlag_natFloorPath (a n : ℝ) (a n).2 (u n)
  have hf (n : ℕ) : f n = fun s : ℝ≥0 =>
      (layerAlgorithm.perimLargest (m n) ⌊(p n : ℝ) ^ θ * (s : ℝ)⌋₊ : ℝ) / p n := by
    funext s
    rw [← haR, ← NNReal.coe_mul]
    rfl
  obtain ⟨d, hds, hidx⟩ := exists_aligned_liveLayerDropSizes hpos hp m f hf hcad hg h hti hjT hdrop
  have hsum : Tendsto (fun n => ∑ j : S, ENNReal.ofReal (fDown q γ (d n j) / fDown q γ (p n)))
      atTop (𝓝 (∑ j : S, ENNReal.ofReal (negJump g (t j) ^ (θ + 1 / 2)))) :=
    tendsto_finsetSum _ fun j _ =>
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_fDown_ratio hq hp (hdrop j) (hds j))
  rw [← Finset.sum_coe_sort S, ← ((hsum.add hV₀).add hV₁).liminf_eq]
  refine liminf_le_liminf ?_ (hu := isCobounded_ge_of_top) (hv := isBounded_ge_of_bot)
  filter_upwards [hidx, hstem, hlast T hTs] with n ⟨i, hi⟩ hn hT
  simp_rw [fun j => (hi j).2.2]
  exact (add_le_add (add_le_add le_rfl (hle₀ n)) (hle₁ n)).trans
    (sum_rootDropWeights_add_terminal_le_cutoffHaltAreaDensity hq (hpos n) hn.2.1 hn.2.2 hn.1
      i (fun j => (hi j).1.trans_le hT) (fun j => (hi j).2.1))

end GrowthFragmentationMartingales.T68P
