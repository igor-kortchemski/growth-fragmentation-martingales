/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.PointedHandoffMatched
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedMeshReadout

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open PlanarMapsGrowthFragmentations.K4InverseSampling
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68W

open T68 T68R P66

/-- A root address carried by the point until its retirement produces no
ordinary same-address handoff certificate anywhere in the exploration. -/
theorem not_pointedRootHandoffStop_of_retired
    {u : PMap} [Finite u.map.Dart] {j N cutoff : ℕ}
    (T : FrontierMark layerAlgorithm u.map (fun b => u.pt ∈ fillingVertices b) N)
    (hj : j ≤ N)
    (hroot : ∀ k ≤ j, retainedRootAtPeel layerAlgorithm u.map cutoff k = some (T.hole k))
    (hretired : retainedRootAtPeel layerAlgorithm u.map cutoff (j+1) = none) :
    ¬ ∃ n k, pointedSlot layerAlgorithm u n k ∧ PointedRootHandoffStop cutoff u n k := by
  rintro ⟨n,k,hp,⟨⟨r,i,hr,hik,hi,b,hb,hheight⟩,_⟩⟩
  let m := u.map
  obtain ⟨hi', hia⟩ := retainedSlotAddress_spec hi
  by_cases hn : n ≤ j
  · let c := (layerAlgorithm.explore m n).holes[k]'hp.1
    have hc : (layerAlgorithm.explore m n).holes[k]? = some c := List.getElem?_eq_getElem hp.1
    have he := T.unique n (hn.trans hj) c (List.mem_of_getElem? hc) (hp.2 c hc).1
    have hret := (mem_retainedAddresses_root_iff layerAlgorithm m cutoff n (T.hole n)).mpr (hroot n hn)
    have hroot' := retainedSlotAddress_of_hole_mem (he ▸ hc) hret
    obtain ⟨hk', hka⟩ := retainedSlotAddress_spec hroot'
    exact hik (congrArg (fun i : Fin (retainedAddresses layerAlgorithm m cutoff n).length => i.val)
      (retainedAddresses_index_unique layerAlgorithm m cutoff n ⟨i,hi'⟩ ⟨k,hk'⟩ [] hia hka))
  · let z := (retainedAddresses layerAlgorithm m cutoff n)[i]'hi'
    have hz : (z.1, some []) ∈ retainedAddresses layerAlgorithm m cutoff n := by
      rw [← show z.2 = some [] from hia]
      exact List.getElem_mem hi'
    have hsome := (mem_retainedAddresses_root_iff layerAlgorithm m cutoff n z.1).mp hz
    exact Option.some_ne_none _ (hsome.symm.trans (retainedRootAtPeel_none_of_le (Nat.lt_of_not_ge hn) hretired))

/-- When a marked root splits into two retained daughters, or both
daughters fall below the cutoff, the actual depth-zero observation
is the stopped tagged mesh. The ordinary handoff code is absent. -/
theorem pointed_inactive_root_of_terminal_peel
    {u : PMap} [Finite u.map.Dart] {j l cutoff : ℕ} (hl : 0 < l)
    (T : FrontierMark layerAlgorithm u.map (fun b => u.pt ∈ fillingVertices b) (j+1))
    {d : u.map.Dart} (hd : d ∈ T.hole j)
    (hnext : layerAlgorithm.next u.map (layerAlgorithm.explore u.map j) = some d)
    (hlive : 0 < layerAlgorithm.perimPointed u (T.peels j + 1 + (T.hole (j+1)).length + 1))
    (hkeep : ∀ i ≤ T.peels j, cutoff < layerAlgorithm.perimPointed u i)
    (hdrop : ∀ i < T.peels j, layerAlgorithm.perimPointed u i ≤
      layerAlgorithm.perimPointed u (i + 1) + cutoff + 1)
    (hcase :
      (cutoff < layerAlgorithm.perimPointed u (T.peels (j+1)) ∧
        layerAlgorithm.perimPointed u (T.peels (j+1)) + cutoff + 1 <
          layerAlgorithm.perimPointed u (T.peels j)) ∨
      (layerAlgorithm.perimPointed u (T.peels (j+1)) ≤ cutoff ∧
        layerAlgorithm.perimPointed u (T.peels j) ≤
          layerAlgorithm.perimPointed u (T.peels (j+1)) + cutoff + 1)) (θ : ℝ) :
    (¬ ∃ n k, pointedSlot layerAlgorithm u n k ∧ PointedRootHandoffStop cutoff u n k) ∧
    (fun t => retainedLabelPathAt θ cutoff l u.map t []) =
      sampledPath ((l : ℝ)^(θ-1)).toNNReal
        (layerWatchHeight u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt))
        (stoppedMeshValues (((cutoff : ℝ)+1)/l) ((cutoff : ℝ)/l)
          (fun i => (layerAlgorithm.perimPointed u i : ℝ)/l)) := by
  let hm := finite_hasFiniteApproximants u.map
  have hroot (k : ℕ) (hk : k ≤ j) :
      retainedRootAtPeel layerAlgorithm u.map cutoff k = some (T.hole k) :=
    retainedRootAtPeel_eq_pointed_of_mesh_prefix hm T (hk.trans (Nat.le_succ j))
      (fun i hi => hkeep i (hi.trans (monotone_nat_of_le_succ (fun i => by
        rw [FrontierMark.peels]; exact Nat.le_add_right ..) hk)))
      (fun i hi => hdrop i (hi.trans_le (monotone_nat_of_le_succ (fun i => by
        rw [FrontierMark.peels]; exact Nat.le_add_right ..) hk)))
  have he := retainedRootAtPeel_none_of_pointed_split_or_double_freeze T hd hnext (hroot j le_rfl) hcase
  obtain ⟨n,V,hjn,hn,hV⟩ := exists_firstSettled_live_pointed_of_positive_future T hd hnext hlive
  have hcount (i : ℕ) (hi : i ≤ j+1) : V.peels i = T.peels i :=
    (tagged_trace_agrees_on_overlap V T (hi.trans hjn) hi).2
  have hnex : T.peels (j+1) = T.peels j+1 := by rw [FrontierMark.peels, ite_eq_left ⟨d,hd,hnext⟩]
  have hstop : layerAlgorithm.perimPointed u (V.peels (j+1)) ≤ cutoff ∨
      V.peels j < V.peels (j+1) ∧ layerAlgorithm.perimPointed u (V.peels (j+1)) + cutoff + 1 <
        layerAlgorithm.perimPointed u (V.peels j) := by
    rw [hcount j (Nat.le_succ _),hcount (j+1) le_rfl]
    exact hcase.elim (fun h => Or.inr ⟨by omega,h.2⟩) (fun h => Or.inl h.1)
  have hrootV (k : ℕ) (hk : k ≤ j) :
      retainedRootAtPeel layerAlgorithm u.map cutoff k = some (V.hole k) :=
    (hV k (hk.trans (Nat.le_succ j))).symm ▸ hroot k hk
  exact ⟨not_pointedRootHandoffStop_of_retired T (Nat.le_succ j) hroot he,
    retainedLabelPathAt_root_eq_sampled_pointed_of_retired hl V hjn hnext hn hrootV
      (fun i hi => hkeep i (hi.trans (hcount j (Nat.le_succ _)).le))
      (fun i hi => hdrop i (hi.trans_le (hcount j (Nat.le_succ _)).le)) hstop he θ⟩

/-- The non-handoff terminal jump is eventually an actual retired root
peel. The actual depth-zero paths then equal the stopped height meshes. -/
theorem eventually_pointed_inactive_root_of_terminal_jump
    {m : ℕ → PMap} [∀ n, Finite (m n).map.Dart] {ℓ cutoff : ℕ → ℕ}
    (hℓ : ∀ n, 0 < ℓ n) (hℓInf : Tendsto ℓ atTop atTop) {θ : ℝ} (hθ : 1 < θ)
    {g : Path} (hg : IsCadlag g) {align : ℕ → ℝ≥0 ≃o ℝ≥0}
    (halign : TendstoUniformly (fun n t => align n t) id atTop)
    {t : ℝ≥0} (ht : 0 < t) (htag : 0 < g t) (hjump : 0 < drop g t)
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g)
    (hcut : Tendsto (fun n => (cutoff n : ℝ) / ℓ n) atTop (𝓝 b))
    (hfirst : ∀ s < t, drop g s ≤ b)
    (hcase : (WatchRetainedSplit b b g t) ∨
      (watchFreezeTime b g = (t : ℝ≥0∞) ∧ drop g t ≤ b)) :
    let a n := ((ℓ n : ℝ)^θ).toNNReal
    let Δ n := ((ℓ n : ℝ)^(θ-1)).toNNReal
    let u n i := (layerAlgorithm.perimPointed (m n) i : ℝ) / ℓ n
    let h n := layerWatchHeight (m n).map (EdgePeelingAlgorithm.pickPointed (m n).map.toRootedMap (m n).pt)
    (∀ T, TendstoUniformlyOn (fun n s => meshPath (a n) (u n) (align n s)) g atTop (Iic T)) →
    ∀ᶠ n in atTop,
      (¬ ∃ j k, pointedSlot layerAlgorithm (m n) j k ∧ PointedRootHandoffStop (cutoff n) (m n) j k) ∧
      (fun t => retainedLabelPathAt θ (cutoff n) (ℓ n) (m n).map t []) =
        sampledPath (Δ n) (h n) (stoppedMeshValues (((cutoff n : ℝ)+1)/ℓ n) ((cutoff n : ℝ)/ℓ n) (u n)) := by
  intro a Δ u h hu
  have ha (n : ℕ) : 0 < a n := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hℓ n)) _)
  have hj : g t ≠ Function.leftLim g t := fun he => hjump.ne' (sub_eq_zero.mpr he.symm)
  obtain ⟨δ,hδ,hpre⟩ : ∃ δ > 0, ∀ s < t, b + δ ≤ g s := by
    rcases hcase with hs | ⟨hs,_⟩
    · obtain ⟨δ,hδ,hpre⟩ := (prefix_gap_of_not_mem_rationalPrefixInfima hg hreg.1
          (hreg.2.2 t hj).1.symm).resolve_right (fun ⟨s,hst,hsb⟩ => hsb.not_ge (hs.2 s hst).le)
      exact ⟨δ,hδ,fun s hs => hpre s hs.le⟩
    · obtain ⟨δ,hδ,hpre,_⟩ := gap_at_jump_watchFreezeTime hg hreg hs hjump.ne'
      exact ⟨δ,hδ,hpre⟩
  have hd : Tendsto (fun n => ((cutoff n : ℝ)+1)/ℓ n) atTop (𝓝 b) := by
    simpa only [add_div, add_zero, Function.comp_def] using
      hcut.add (tendsto_one_div_atTop_nhds_zero_nat.comp hℓInf)
  have hprefix := eventually_first_mesh_terminal_jump_prefix (Eventually.of_forall ha) hg ht (hu t)
    hb hreg hd hcut hδ hpre htag ((hreg.2.2 t hj).1).symm hjump hfirst
  have hfuture := eventually_pointed_handoff_positive_future hℓ hℓInf hθ hg halign ht htag hjump hu
  filter_upwards [hprefix,hfuture] with n hn hf
  let k := ⌈a n * align n t⌉₊ - 1
  have hk : k+1 = ⌈a n * align n t⌉₊ :=
    Nat.sub_add_cancel (Nat.ceil_pos.mpr (mul_pos (ha n) (zero_le.trans_lt ((align n).strictMono ht))))
  have hl : 0 < (ℓ n : ℝ) := Nat.cast_pos.mpr (hℓ n)
  have hz : 0 < layerAlgorithm.perimPointed (m n) (k+1) := by
    exact_mod_cast ((div_pos_iff_of_pos_right hl).mp hn.2.2.1)
  obtain ⟨j,T,d,hpre,hpost,hmem,hnext⟩ :=
    exists_pointed_tagged_trace_at_peel layerAlgorithm_exhaustive (m n) hz
  have hcase' : (cutoff n < layerAlgorithm.perimPointed (m n) (T.peels (j+1)) ∧
      layerAlgorithm.perimPointed (m n) (T.peels (j+1)) + cutoff n + 1 <
        layerAlgorithm.perimPointed (m n) (T.peels j)) ∨
      (layerAlgorithm.perimPointed (m n) (T.peels (j+1)) ≤ cutoff n ∧
        layerAlgorithm.perimPointed (m n) (T.peels j) ≤
          layerAlgorithm.perimPointed (m n) (T.peels (j+1)) + cutoff n + 1) := by
    rw [hpre,hpost]
    rcases hcase with H | ⟨H,hdrop⟩
    · refine Or.inl ⟨?_,?_⟩
      · exact_mod_cast ((div_lt_div_iff_of_pos_right hl).mp (hn.2.2.2.1.mpr (H.2 t le_rfl)))
      · have hh := hn.2.2.2.2.2.mpr H.1
        change ((cutoff n : ℝ)+1)/ℓ n < (layerAlgorithm.perimPointed (m n) k : ℝ)/ℓ n -
          (layerAlgorithm.perimPointed (m n) (k+1) : ℝ)/ℓ n at hh
        rw [← sub_div,div_lt_div_iff_of_pos_right hl] at hh
        exact_mod_cast (show (layerAlgorithm.perimPointed (m n) (k+1) : ℝ)+cutoff n+1 <
          layerAlgorithm.perimPointed (m n) k by linarith)
    · refine Or.inr ⟨?_,?_⟩
      · have hsmall := watchFreezeTime_attained hg.isRightContinuous H
        exact_mod_cast ((div_le_div_iff_of_pos_right hl).mp
          (le_of_not_gt (hn.2.2.2.1.not.mpr hsmall.not_gt)))
      · have hh := le_of_not_gt (hn.2.2.2.2.2.not.mpr hdrop.not_gt)
        change (layerAlgorithm.perimPointed (m n) k : ℝ)/ℓ n -
          (layerAlgorithm.perimPointed (m n) (k+1) : ℝ)/ℓ n ≤ ((cutoff n : ℝ)+1)/ℓ n at hh
        rw [← sub_div,div_le_div_iff_of_pos_right hl] at hh
        exact_mod_cast (show (layerAlgorithm.perimPointed (m n) k : ℝ) ≤
          (layerAlgorithm.perimPointed (m n) (k+1) : ℝ)+cutoff n+1 by linarith)
  refine pointed_inactive_root_of_terminal_peel (hℓ n) T hmem hnext
    (hf j T (hpre ▸ hk) (by rw [hpost,hpre])) ?_ ?_ hcase' θ
  · intro i hi
    rw [hpre] at hi
    exact_mod_cast ((div_lt_div_iff_of_pos_right hl).mp (hn.1 i hi))
  · intro i hi
    rw [hpre] at hi
    have hh := hn.2.1 i hi
    change (layerAlgorithm.perimPointed (m n) i : ℝ)/ℓ n -
      (layerAlgorithm.perimPointed (m n) (i+1) : ℝ)/ℓ n ≤ ((cutoff n : ℝ)+1)/ℓ n at hh
    rw [← sub_div,div_le_div_iff_of_pos_right hl] at hh
    exact_mod_cast (show (layerAlgorithm.perimPointed (m n) i : ℝ) ≤
      (layerAlgorithm.perimPointed (m n) (i+1) : ℝ)+cutoff n+1 by linarith)

/-- A continuous cutoff crossing takes place in a positive mass
interval. The first mesh crossing retires the actual root while the
mark remains visible through the next settled layer. -/
theorem eventually_pointed_inactive_root_of_continuous_freeze
    {m : ℕ → PMap} [∀ n, Finite (m n).map.Dart] {ℓ cutoff : ℕ → ℕ}
    (hℓ : ∀ n, 0 < ℓ n) (hℓInf : Tendsto ℓ atTop atTop) {θ : ℝ} (hθ : 1 < θ)
    {g : Path} (hg : IsCadlag g) {align : ℕ → ℝ≥0 ≃o ℝ≥0}
    (halign : TendstoUniformly (fun n t => align n t) id atTop)
    {t : ℝ≥0} (ht : 0 < t) (hzero : drop g t = 0)
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g)
    (hcut : Tendsto (fun n => (cutoff n : ℝ) / ℓ n) atTop (𝓝 b))
    (hfirst : ∀ s < t, drop g s ≤ b) (hfreeze : watchFreezeTime b g = (t : ℝ≥0∞)) :
    let a n := ((ℓ n : ℝ)^θ).toNNReal
    let Δ n := ((ℓ n : ℝ)^(θ-1)).toNNReal
    let u n i := (layerAlgorithm.perimPointed (m n) i : ℝ) / ℓ n
    let h n := layerWatchHeight (m n).map (EdgePeelingAlgorithm.pickPointed (m n).map.toRootedMap (m n).pt)
    (∀ T, TendstoUniformlyOn (fun n s => meshPath (a n) (u n) (align n s)) g atTop (Iic T)) →
    ∀ᶠ n in atTop,
      (¬ ∃ j k, pointedSlot layerAlgorithm (m n) j k ∧ PointedRootHandoffStop (cutoff n) (m n) j k) ∧
      (fun t => retainedLabelPathAt θ (cutoff n) (ℓ n) (m n).map t []) =
        sampledPath (Δ n) (h n) (stoppedMeshValues (((cutoff n : ℝ)+1)/ℓ n) ((cutoff n : ℝ)/ℓ n) (u n)) := by
  intro a Δ u h hu
  let : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hleft := sub_eq_zero.mp hzero
  have htleft : Tendsto g (𝓝[<] t) (𝓝 (g t)) := hleft ▸ hg.tendsto_nhdsLT_leftLim t
  have hpref : ∀ᶠ r in 𝓝[<] t, b ≤ g r := by
    filter_upwards [self_mem_nhdsWithin (s := Iio t)] with r hr
    have hh := ((ENNReal.coe_lt_coe.mpr (show r < t from hr)).trans_eq hfreeze.symm)
    exact le_of_not_gt fun h => hh.not_ge (watchFreezeTime_le_of_le h.le)
  have hgt : g t = b := le_antisymm (watchFreezeTime_attained hg.isRightContinuous hfreeze)
    (ge_of_tendsto htleft hpref)
  have hcont : ContinuousAt g t := by
    have H := (show ContinuousWithinAt g (Iio t) t from htleft).union (hg.isRightContinuous t)
    have hset : Iio t ∪ Ioi t = {t}ᶜ := by
      ext s
      simp only [mem_union,mem_Iio,mem_Ioi,mem_compl_iff,mem_singleton_iff]
      exact ne_iff_lt_or_gt.symm
    rw [hset,continuousWithinAt_compl_self] at H
    exact H
  let η := b / 8
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨L,T₀,⟨hLt,htT₀⟩,hnear⟩ := (mem_nhds_iff_exists_Ioo_subset'
    (show ∃ L, L < t from ⟨0,ht⟩) (exists_gt t)).mp
      (hcont.tendsto (Metric.ball_mem_nhds (g t) hη))
  obtain ⟨r,htr,hrT₀⟩ := exists_between htT₀
  have hpos (s : ℝ≥0) (hs : L < s) (hr' : s ≤ r) : b - η < g s := by
    have H : g s ∈ Metric.ball (g t) η := hnear ⟨hs,hr'.trans_lt hrT₀⟩
    rw [Metric.mem_ball, Real.dist_eq, hgt, abs_lt] at H
    linarith
  have hnos (s : ℝ≥0) (hs : s ≤ r) : drop g s ≤ b := by
    rcases lt_trichotomy s t with h | rfl | h
    · exact hfirst s h
    · rw [hzero]; exact hb.le
    · let : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨t,h⟩
      have hl : Function.leftLim g s ≤ b + η := by
        apply le_of_tendsto (hg.tendsto_nhdsLT_leftLim s)
        filter_upwards [self_mem_nhdsWithin (s := Iio s),
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with z hz hz'
        have hzR : z < r := (show z < s from hz).trans_le hs
        have H : g z ∈ Metric.ball (g t) η := hnear ⟨hLt.trans hz',hzR.trans hrT₀⟩
        rw [Metric.mem_ball,Real.dist_eq,hgt,abs_lt] at H
        linarith
      have H := hpos s (hLt.trans h) hs
      unfold drop
      dsimp [η] at H hl
      linarith
  obtain ⟨s,hsr,hsg⟩ := strict_undershoot_after_watchFreezeTime hg hreg.1
    (by rw [hfreeze,ENNReal.coe_lt_coe]; exact htr)
  have ha (n : ℕ) : 0 < a n := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hℓ n)) _)
  let c (n : ℕ) := (cutoff n : ℝ) / ℓ n
  let d (n : ℕ) := ((cutoff n : ℝ)+1) / ℓ n
  have hd : Tendsto d atTop (𝓝 b) := by
    simpa only [d,add_div,add_zero,Function.comp_def] using
      hcut.add (tendsto_one_div_atTop_nhds_zero_nat.comp hℓInf)
  have hneq (z : ℝ≥0) (_hz : z ≤ r) : drop g z ≠ b := by
    intro he
    have hz : g z ≠ Function.leftLim g z := fun hh =>
      hb.ne' (he.symm.trans (sub_eq_zero.mpr hh.symm : drop g z = 0))
    exact (hreg.2.2 z hz).2.2 he.symm
  have hdrop := eventually_aligned_drop_above_iff
    (fun n => K4Clocks.isCadlag_natFloorPath (a n : ℝ) (a n).2 (u n)) hg (hu r) hb hneq hd
  obtain ⟨ε,hε,hmargin⟩ := prefix_gap_before_watchFreezeTime hg hreg.1
    (show (L : ℝ≥0∞) < watchFreezeTime b g from hfreeze.symm ▸ ENNReal.coe_lt_coe.mpr hLt)
  let M (n : ℕ) := ⌈(2 * (b + 1)) * ℓ n⌉₊ + 2
  have hM : Tendsto (fun n => ((M n : ℝ≥0) + 1) / a n) atTop (𝓝 0) := by
    apply tendsto_tagged_partial_budget hθ hℓ hℓInf (C := 2 * (b + 1) + 3)
    apply Eventually.of_forall
    intro n
    have H := Nat.ceil_lt_add_one
      (show 0 ≤ (2 * (b + 1)) * (ℓ n : ℝ) from by positivity)
    have hn' : 1 ≤ (ℓ n : ℝ) := by exact_mod_cast hℓ n
    dsimp only [M]
    push_cast
    nlinarith
  have hgap : ∀ᶠ n in atTop, align n s + ((M n : ℝ≥0)+1)/a n < align n r := by
    have hsa := halign.tendsto_at s
    have hra := halign.tendsto_at r
    exact (hsa.add hM).eventually_lt hra (by simpa only [id_eq,add_zero] using hsr)
  have hcutlow : ∀ᶠ n in atTop, u n ⌊a n * align n s⌋₊ < c n :=
    ((hu r).tendsto_at hsr.le).eventually_lt hcut hsg
  filter_upwards [hgap,hcutlow,hdrop,hcut.eventually_lt_const (lt_add_one b),
    Metric.tendstoUniformlyOn_iff.mp (hu r) (min (ε/3) η) (lt_min (by positivity) hη),
    Metric.tendsto_nhds.mp hcut (ε/3) (by positivity)] with n hn hcross hdn hcmax hu' hcnear
  have hl : 0 < (ℓ n : ℝ) := Nat.cast_pos.mpr (hℓ n)
  have hbad : ∃ k, u n k ≤ c n := ⟨_,hcross.le⟩
  let k := Nat.find hbad
  have hk : u n k ≤ c n := Nat.find_spec hbad
  have hks : k ≤ ⌊a n * align n s⌋₊ := Nat.find_min' hbad hcross.le
  let time (i : ℕ) := (align n).symm ((i : ℝ≥0) / a n)
  have htime (i : ℕ) : meshPath (a n) (u n) (align n (time i)) = u n i := by
    rw [show align n (time i) = (i : ℝ≥0) / a n from (align n).apply_symm_apply _,
      meshPath,mul_div_cancel₀ _ (ha n).ne',Nat.floor_natCast]
  have htimeR (i : ℕ) (hi : i ≤ k + M n + 1) : time i ≤ r := by
    apply (align n).le_iff_le.mp
    rw [show align n (time i) = (i : ℝ≥0) / a n from (align n).apply_symm_apply _]
    have hki : (k : ℝ≥0) / a n ≤ align n s := by
      rw [div_le_iff₀ (ha n),mul_comm]
      exact (Nat.cast_le.mpr hks).trans (Nat.floor_le zero_le)
    calc
      (i : ℝ≥0) / a n ≤ (k : ℝ≥0)/a n + ((M n : ℝ≥0)+1)/a n := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hi) (ha n).le
      _ ≤ align n s + ((M n : ℝ≥0)+1)/a n := add_le_add_left hki _
      _ ≤ align n r := hn.le
  have hL : L < time k := by
    by_contra! h
    have H := hu' (time k) (h.trans hLt.le |>.trans htr.le)
    rw [htime,Real.dist_eq,abs_lt] at H
    rw [Real.dist_eq,abs_lt] at hcnear
    have H' := hmargin (time k) h
    linarith [H.2.trans_le (min_le_left (ε/3) η), neg_le_neg (min_le_left (ε/3) η)]
  have hk₀ : 0 < k := by
    by_contra! h
    have he : k = 0 := by omega
    have h0 : time k = 0 := by
      rw [he]; simp only [time,Nat.cast_zero,zero_div]; exact (align n).symm.map_bot
    rw [h0] at hL
    exact (not_lt_of_ge zero_le) hL
  have hwindow (i : ℕ) (hi : k ≤ i) (hi' : i ≤ k + M n + 1) : 0 < u n i := by
    have hh := htimeR i hi'
    have hLt' := hL.trans_le ((align n).symm.monotone
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) (ha n).le))
    have hg' := hpos (time i) hLt' hh
    have H := hu' (time i) hh
    rw [htime,Real.dist_eq,abs_lt] at H
    dsimp [η] at hg'
    have hmin := min_le_right (ε/3) η
    dsimp [η] at hmin
    linarith [H.1]
  let k₀ := k-1
  have hek : k₀+1 = k := Nat.sub_add_cancel hk₀
  have hpost_pos : 0 < layerAlgorithm.perimPointed (m n) (k₀+1) := by
    have H := hwindow k le_rfl (by omega)
    rw [hek]
    exact_mod_cast ((div_pos_iff_of_pos_right hl).mp H)
  obtain ⟨j,T,e,hpre,hpost,hmem,hnext⟩ :=
    exists_pointed_tagged_trace_at_peel layerAlgorithm_exhaustive (m n) hpost_pos
  have hk' : ∀ i ≤ k₀, c n < u n i := fun i hi =>
    lt_of_not_ge (Nat.find_min hbad (hi.trans_lt (by omega)))
  have hd' (i : ℕ) (hi : i < k) : u n i - u n (i+1) ≤ d n := by
    have hh := (hdn (time (i+1)) (htimeR _ (by omega))).not.mpr (hnos _ (htimeR _ (by omega))).not_gt
    change ¬ d n < drop (meshPath (a n) (u n)) (align n (time (i+1))) at hh
    have he : 0 < ((i+1 : ℕ) : ℝ≥0) / a n := div_pos (by positivity) (ha n)
    have hm : a n * (((i+1 : ℕ) : ℝ≥0) / a n) = ((i+1 : ℕ) : ℝ≥0) := mul_div_cancel₀ _ (ha n).ne'
    rw [show align n (time (i+1)) = (((i+1 : ℕ) : ℝ≥0) / a n) from (align n).apply_symm_apply _,
      drop,leftLim_meshPath (ha n) he,meshPath,hm,Nat.ceil_natCast,Nat.floor_natCast,Nat.add_sub_cancel] at hh
    exact le_of_not_gt hh
  have hdrop' (i : ℕ) (hi : i < k) : layerAlgorithm.perimPointed (m n) i ≤
      layerAlgorithm.perimPointed (m n) (i+1) + cutoff n + 1 := by
    have H := hd' i hi
    change (layerAlgorithm.perimPointed (m n) i : ℝ)/ℓ n -
      (layerAlgorithm.perimPointed (m n) (i+1) : ℝ)/ℓ n ≤ ((cutoff n : ℝ)+1)/ℓ n at H
    rw [← sub_div,div_le_div_iff_of_pos_right hl] at H
    exact_mod_cast (show (layerAlgorithm.perimPointed (m n) i : ℝ) ≤
      (layerAlgorithm.perimPointed (m n) (i+1) : ℝ)+cutoff n+1 by linarith)
  have hlen : (T.hole (j+1)).length = 2 * layerAlgorithm.perimPointed (m n) k := by
    have H := perimPointed_eq_of_tagged_trace (finite_hasFiniteApproximants (m n).map) T le_rfl
    rw [hpost,hek] at H
    exact_mod_cast (show ((T.hole (j+1)).length : ℝ) =
      2 * layerAlgorithm.perimPointed (m n) k by linarith)
  have hbound : (T.hole (j+1)).length ≤ M n := by
    rw [hlen]
    have H := (div_lt_iff₀ hl).mp (hk.trans_lt hcmax)
    have hb' : (2 * layerAlgorithm.perimPointed (m n) k : ℝ) ≤ (2 * (b+1)) * ℓ n := by linarith
    have hh : (2 * layerAlgorithm.perimPointed (m n) k : ℕ) ≤
        ⌈(2 * (b+1)) * ℓ n⌉₊ := by exact_mod_cast hb'.trans (Nat.le_ceil _)
    exact hh.trans (Nat.le_add_right ..)
  have hfuture : 0 < layerAlgorithm.perimPointed (m n)
      (T.peels j + 1 + (T.hole (j+1)).length + 1) := by
    rw [hpre,hek]
    exact_mod_cast ((div_pos_iff_of_pos_right hl).mp (hwindow _ (by omega) (by omega)))
  refine pointed_inactive_root_of_terminal_peel (hℓ n) T hmem hnext hfuture ?_ ?_ (.inr ⟨?_,?_⟩) θ
  · intro i hi
    rw [hpre] at hi
    exact_mod_cast ((div_lt_div_iff_of_pos_right hl).mp (hk' i hi))
  · intro i hi
    rw [hpre] at hi
    exact hdrop' i (by omega)
  · rw [hpost,hek]
    exact_mod_cast ((div_le_div_iff_of_pos_right hl).mp hk)
  · rw [hpre,hpost]
    exact hdrop' k₀ (by omega)

/-- A peel of a hole already below the cutoff preserves every
retained entry. In particular, absorbing the point in such a hole
cannot create a retained child or change a retained address. -/
theorem mem_retainedAddresses_some_succ_iff_of_small_peel
    {A : EdgePeelingAlgorithm} {m : BMap} [Finite m.Dart] {n K : ℕ} {d : m.Dart} {c : List m.Dart}
    (hc : c ∈ (A.explore m n).holes) (hdc : d ∈ c)
    (hd : A.next m (A.explore m n) = some d) (hsmall : c.length / 2 ≤ K)
    {z : List m.Dart} {a : List Bool} :
    (z, some a) ∈ retainedAddresses A m K (n+1) ↔
      (z, some a) ∈ retainedAddresses A m K n := by
  have hno {u : List m.Dart} {tag : Option (List Bool)}
      (hu : (u,tag) ∈ retainedAddresses A m K n) (hdu : d ∈ u) : tag = none := by
    have hu' : u ∈ (A.explore m n).holes := by
      rw [← retainedAddresses_map_fst A m K n]
      exact List.mem_map.mpr ⟨_,hu,rfl⟩
    have huc := P66.frontier_hole_eq_of_common_dart
      (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)) hu' hc hdu hdc
    subst u
    cases tag with
    | none => rfl
    | some b => exact (hsmall.not_gt (cutoff_lt_of_mem_retainedAddresses A m K n hu)).elim
  have hnil (cs : List (List m.Dart)) :
      (z, some a) ∉ labelCutoffDaughters K none cs := by
    rcases cs with _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> simp [labelCutoffDaughters]
  rw [retainedAddresses,hd,List.mem_flatMap]
  constructor
  · rintro ⟨⟨u,tag⟩,hu,h⟩
    change (z,some a) ∈ (if d ∈ u then labelCutoffDaughters K tag
      (peelHole (A.explore m n).faces d (after d u)) else [(u,tag)]) at h
    by_cases hdu : d ∈ u
    · have he := hno hu hdu
      rw [ite_eq_left hdu,he] at h
      exact (hnil _ h).elim
    · rw [ite_eq_right hdu,List.mem_singleton] at h
      exact h.symm ▸ hu
  · intro h
    have hn : d ∉ z := fun hd => Option.some_ne_none a (hno h hd)
    refine ⟨(z,some a),h,?_⟩
    change (z,some a) ∈ (if d ∈ z then labelCutoffDaughters K (some a)
      (peelHole (A.explore m n).faces d (after d z)) else [(z,some a)])
    rw [ite_eq_right hn]
    exact List.mem_singleton_self _

/-- On the pointed coupling, the absorption peel eventually leaves the
retained entries unchanged, at every address and with one common event. -/
theorem eventually_pointed_absorption_preserves_retained_addresses
    (A : EdgePeelingAlgorithm) (m : ℕ → PMap) [∀ i, Finite (m i).map.Dart]
    (l n cutoff : ℕ → ℕ) (hl : ∀ i, 0 < l i)
    (a : ℕ → ℝ≥0) (X : Path) (τ : ℝ≥0∞)
    (hJ : J1Tendsto (fun i => meshPath (a i) (fun j => (A.perimPointed (m i) j : ℝ) / l i)) X)
    (hsmall : SmallBeforeAbsorption τ X) (hpos : ∀ t ∈ beforeAbsorption τ, 0 < X t)
    (hstay : SmallAfterEntrance (fun i j => (A.perimPointed (m i) j : ℝ) / l i))
    {d : ∀ i, (m i).map.Dart} {c : ∀ i, List (m i).map.Dart}
    (hc : ∀ i, c i ∈ (A.explore (m i).map (n i)).holes)
    (hpoint : ∀ i, (m i).pt ∈ fillingVertices (c i))
    (hd : ∀ i, A.next (m i).map (A.explore (m i).map (n i)) = some (d i))
    (habs : ∀ i, EdgePeelingAlgorithm.pickPointed (m i).map.toRootedMap (m i).pt
      (A.explore (m i).map (n i + 1)).holes = none)
    {b : ℝ} (hb : 0 < b) (hcut : Tendsto (fun i => (cutoff i : ℝ) / l i) atTop (𝓝 b)) :
    ∀ᶠ i in atTop, ∀ (z : List (m i).map.Dart) (s : List Bool),
      (z, some s) ∈ retainedAddresses A (m i).map (cutoff i) (n i + 1) ↔
        (z, some s) ∈ retainedAddresses A (m i).map (cutoff i) (n i) := by
  let T (i : ℕ) := P66.pointedFrontierMark A (m i) (hc i) (hpoint i)
  let k (i : ℕ) := (T i).peels (n i)
  have he (i : ℕ) := pointed_distSeq_at_frontier_absorption A (hc i) (hpoint i) (hd i) (habs i)
  have hdeath (i : ℕ) : (A.distSeq (m i).map
      (EdgePeelingAlgorithm.pickPointed (m i).map.toRootedMap (m i).pt) (k i + 1)).2 = none :=
    congrArg Prod.snd (he i).2
  have hlast (i : ℕ) : A.perimPointed (m i) (k i) = (c i).length / 2 := by
    obtain ⟨s, _, hseq, _⟩ := (T i).distSeq_at (s := n i) le_rfl
    have H := (T i).unique _ le_rfl _ (hc i) (hpoint i)
    rw [← H] at hseq
    change ((A.distSeq (m i).map
      (EdgePeelingAlgorithm.pickPointed (m i).map.toRootedMap (m i).pt) (k i)).2.map
      List.length).getD 0 / 2 = _
    rw [show A.distSeq (m i).map
      (EdgePeelingAlgorithm.pickPointed (m i).map.toRootedMap (m i).pt) (k i) = (s, some (c i)) from hseq]
    rfl
  have ht := tendsto_pointed_perimeter_before_absorption A m l k a X τ hJ hsmall hpos hstay hdeath
  filter_upwards [ht.eventually_lt hcut hb] with i hi z s
  have hmass := (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr (hl i) : (0 : ℝ) < l i)).mp hi
  rw [hlast] at hmass
  have hsmall' : (c i).length / 2 < cutoff i := by exact_mod_cast hmass
  exact mem_retainedAddresses_some_succ_iff_of_small_peel (hc i) (he i).1 (hd i) hsmall'.le

end GrowthFragmentationMartingales.T68W
