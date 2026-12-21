/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.PointedHandoffWindow
public import GrowthFragmentationMartingales.Proofs.T68W.PointedHandoffJoin
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedPostSplitWindow

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open PlanarMapsGrowthFragmentations.K4InverseSampling
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68W

open T68 T68R P66

/-- After a matched jump to a positive tagged daughter, the own-clock
coupling keeps the point live through the partial layer and one more peel. -/
theorem eventually_pointed_handoff_positive_future
    {m : ℕ → PMap} [∀ n, Finite (m n).map.Dart] {ℓ : ℕ → ℕ}
    (hℓ : ∀ n, 0 < ℓ n) (hℓInf : Tendsto ℓ atTop atTop) {θ : ℝ} (hθ : 1 < θ)
    {g : Path} (hg : IsCadlag g) {align : ℕ → ℝ≥0 ≃o ℝ≥0}
    (halign : TendstoUniformly (fun n t => align n t) id atTop)
    {t : ℝ≥0} (ht : 0 < t) (htag : 0 < g t) (hdrop : 0 < drop g t) :
    let a n := ((ℓ n : ℝ)^θ).toNNReal
    let u n i := (layerAlgorithm.perimPointed (m n) i : ℝ) / ℓ n
    (∀ T, TendstoUniformlyOn (fun n s => meshPath (a n) (u n) (align n s)) g atTop (Iic T)) →
    ∀ᶠ n in atTop, ∀ (j : ℕ)
      (T : FrontierMark layerAlgorithm (m n).map (fun d => (m n).pt ∈ fillingVertices d) (j+1)),
      T.peels j + 1 = ⌈a n * align n t⌉₊ →
      T.peels (j+1) = T.peels j + 1 →
      0 < layerAlgorithm.perimPointed (m n) (T.peels j+1+(T.hole (j+1)).length+1) := by
  intro a u hu
  let k n := ⌈a n * align n t⌉₊
  let C := (2 : ℝ) * (g t + 1)
  let M n := ⌈C * ℓ n⌉₊ + 1
  have ha (n : ℕ) : 0 < a n := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hℓ n)) _)
  have hC : 0 < C := mul_pos (by norm_num) (by linarith)
  have hM : Tendsto (fun n => ((M n : ℝ≥0)+1) / a n) atTop (𝓝 0) := by
    apply tendsto_tagged_partial_budget hθ hℓ hℓInf (C := C+2)
    apply Eventually.of_forall
    intro n
    have H := Nat.ceil_lt_add_one (mul_nonneg hC.le (Nat.cast_nonneg (ℓ n)))
    have hn' : 1 ≤ (ℓ n : ℝ) := by exact_mod_cast hℓ n
    dsimp only [M]
    push_cast
    nlinarith
  obtain ⟨_,hpair⟩ := tendsto_tagged_mesh_jump_pair (Eventually.of_forall ha) hg ht hdrop (hu t)
  have hpost : Tendsto (fun n => u n (k n)) atTop (𝓝 (g t)) :=
    (continuous_fst.tendsto (g t,drop g t)).comp hpair
  have he := eventually_tagged_mesh_postSplit_window (t := t) ha hg halign hu M hM (half_pos htag)
  filter_upwards [hpost.eventually_lt_const (lt_add_one (g t)),he] with n hpost ⟨hnear,_⟩ j T hi hj
  have H := perimPointed_eq_of_tagged_trace (finite_hasFiniteApproximants (m n).map) T le_rfl
  rw [hj,hi] at H
  have hmass : u n (k n) = ((T.hole (j+1)).length : ℝ) / 2 / ℓ n := congrArg (fun x : ℝ => x / ℓ n) H
  have hl : 0 < (ℓ n : ℝ) := Nat.cast_pos.mpr (hℓ n)
  have hlen : (T.hole (j+1)).length ≤ ⌈C * ℓ n⌉₊ := by
    have H' := (div_lt_iff₀ hl).mp (hmass ▸ hpost)
    have H'' : ((T.hole (j+1)).length : ℝ) ≤ C * ℓ n := by
      dsimp only [C]
      nlinarith
    exact_mod_cast (H''.trans (Nat.le_ceil (C * ℓ n)))
  have h := hnear ((T.hole (j+1)).length+1) (Nat.add_le_add_right hlen 1)
  have hpos : 0 < u n (k n + ((T.hole (j+1)).length+1)) := by
    have H' := (abs_lt.mp h).1
    linarith
  rw [hi, Nat.add_assoc]
  exact_mod_cast ((div_pos_iff_of_pos_right hl).mp hpos)

/-- The good ordinary window and the positive marked horizon give the
actual first settled handoff and its continuation mass. -/
theorem exists_pointed_settled_handoff_of_good_window
    {u : PMap} [Finite u.map.Dart] {j cutoff slot l : ℕ}
    (T : FrontierMark layerAlgorithm u.map (fun b => u.pt ∈ fillingVertices b) (j+1))
    {d : u.map.Dart} (hd : d ∈ T.hole j)
    (hnext : layerAlgorithm.next u.map (layerAlgorithm.explore u.map j) = some d)
    (hlive : 0 < layerAlgorithm.perimPointed u (T.peels j + 1 + (T.hole (j+1)).length + 1))
    (hroot : ∀ k ≤ j, retainedRootAtPeel layerAlgorithm u.map cutoff k = some (T.hole k))
    {B : List u.map.Dart} (hslot : (layerAlgorithm.explore u.map (j+1)).holes[slot]? = some B)
    (hB : (B, some []) ∈ retainedAddresses layerAlgorithm u.map cutoff (j+1))
    (hfrozen : (T.hole (j+1), none) ∈ retainedAddresses layerAlgorithm u.map cutoff (j+1))
    {δ ε x : ℝ} (hl : 0 < l) (hδε : δ < ε)
    (hmass : |(daughterHalfPerim u.map (j+1) slot 0 : ℝ) / l - x| < ε)
    (hbudget : δ * l ≤ (cutoff : ℝ)+1)
    (hmargin : (cutoff : ℝ) + δ * l ≤ daughterHalfPerim u.map (j+1) slot 0)
    (hwin : ¬ DaughterWindowBad u.map (j+1) slot (δ * l)) :
    ∃ (n z : ℕ) (i : Fin (layerAlgorithm.explore u.map n).holes.length)
      (V : FrontierMark layerAlgorithm u.map (fun b => u.pt ∈ fillingVertices b) n),
      j+1 ≤ n ∧ FirstSettled u.map (boundarySideHeight u.map d + 1) n ∧
        pointedSlot layerAlgorithm u n z ∧ PointedRootHandoffStop cutoff u n z ∧
        retainedSlotAddress layerAlgorithm u.map cutoff n i.val = some [] ∧
        (∀ e ∈ (layerAlgorithm.explore u.map n).holes[i.val],
          exploredHeight (layerAlgorithm.explore u.map n) (u.map.edge e) =
            ((boundarySideHeight u.map d + 1 : ℕ) : WithTop ℕ)) ∧
        |(slotHalfPerim layerAlgorithm u.map n i.val : ℝ) / l - x| < ε + ε := by
  obtain ⟨n,V,hjn,hn,hV⟩ := exists_firstSettled_live_pointed_of_positive_future T hd hnext hlive
  obtain ⟨z,i,hz,hstop,haddr,hlevel,herror⟩ := exists_pointedRootHandoffStop_of_live_window V hnext hn
    (fun s hs => (hV s (hs.trans (Nat.le_succ j))).symm ▸ hroot s hs)
    ((hV (j+1) le_rfl).symm ▸ hfrozen) (retainedSlotAddress_of_hole_mem hslot hB) hbudget hmargin hwin
  refine ⟨n,z,i,V,hjn,hn,hz.2,hstop,haddr,hlevel,?_⟩
  have he : |(slotHalfPerim layerAlgorithm u.map n i.val : ℝ) / l -
      (daughterHalfPerim u.map (j+1) slot 0 : ℝ) / l| < δ := by
    rw [← sub_div, abs_div, show |(l : ℝ)| = (l : ℝ) from abs_of_nonneg (Nat.cast_nonneg l), div_lt_iff₀ (Nat.cast_pos.mpr hl)]
    simpa only [slotHalfPerim, List.getElem?_eq_getElem i.isLt, Option.map_some, Option.getD_some] using herror
  have H := abs_sub_le
    ((slotHalfPerim layerAlgorithm u.map n i.val : ℝ) / l)
    ((daughterHalfPerim u.map (j+1) slot 0 : ℝ) / l) x
  exact H.trans_lt (add_lt_add (he.trans hδε) hmass)

set_option maxHeartbeats 550000 in
/-- The selected handoff codes match the activation date, the ordinary
continuation perimeter, and the sampled stopped prefix on the live
handoff branch of the pointed coupling. -/
theorem tendsto_pointed_handoff_parent_of_matched_mesh
    {m : ℕ → PMap} [∀ n, Finite (m n).map.Dart] {cutoff fine ℓ : ℕ → ℕ}
    (hℓ : ∀ n, 0 < ℓ n) (hℓInf : Tendsto ℓ atTop atTop) {θ : ℝ} (hθ : 1 < θ)
    {g : Path} (hg : IsCadlag g) {align : ℕ → ℝ≥0 ≃o ℝ≥0}
    (halign : TendstoUniformly (fun n t => align n t) id atTop)
    {t : ℝ≥0} (ht : 0 < t) {ζ : ℝ≥0∞} (htlive : t ∈ beforeAbsorption ζ)
    {clock : ℝ≥0 → ℝ≥0} (hcc : ContinuousOn clock (beforeAbsorption ζ))
    {b c : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g)
    (hcut : Tendsto (fun n => (cutoff n : ℝ) / ℓ n) atTop (𝓝 b))
    (hfreeze : watchFreezeTime b g = (t : ℝ≥0∞))
    (htag : 0 < g t) (hside : b < drop g t) (hfirst : ∀ s < t, drop g s ≤ b)
    (hc : 0 < c) (hctag : c < g t) (hcb : c < b)
    (hFine : Tendsto (fun n => (fine n : ℝ) / ℓ n) atTop (𝓝 c))
    (hwin : ∀ (k : ℕ) (v : List Bool) (bit : Bool), ∀ᶠ n in atTop, ∀ j slot,
      RetainedSplitSlot layerAlgorithm (fine n) v bit (m n).map (j+1) slot →
      ((k : ℝ)+1)⁻¹ * ℓ n ≤ daughterHalfPerim (m n).map (j+1) slot 0 →
      (daughterHalfPerim (m n).map (j+1) slot 0 : ℝ) ≤ ((k : ℝ)+1) * ℓ n →
      ¬ DaughterWindowBad (m n).map (j+1) slot (((k : ℝ)+1)⁻¹ * ℓ n))
    {C : ℕ → Prop} {r N p i : ℕ → ℕ} {V : ℕ → ℕ → List Bool → ℝ}
    (hcert : ∀ n, (∃ j z, pointedSlot layerAlgorithm (m n) j z ∧
        PointedRootHandoffStop (cutoff n) (m n) j z) → C n)
    (hdata : ∀ n, C n → FirstSettled (m n).map (r n) (N n) ∧
      slotHalfPerim layerAlgorithm (m n).map (N n) (i n) = p n ∧
      retainedSlotAddress layerAlgorithm (m n).map (cutoff n) (N n) (i n) = some [] ∧
      (∃ z, pointedSlot layerAlgorithm (m n) (N n) z ∧ PointedRootHandoffStop (cutoff n) (m n) (N n) z) ∧
      (∀ c, (layerAlgorithm.explore (m n).map (N n)).holes[i n]? = some c → ∀ e ∈ c,
        exploredHeight (layerAlgorithm.explore (m n).map (N n)) ((m n).map.edge e) = (r n : WithTop ℕ)) ∧
      ∀ h < r n, ∀ a, retainedLabelAt (ℓ n) (cutoff n) h (m n).map a = V n h a) :
    let a n := ((ℓ n : ℝ)^θ).toNNReal
    let Δ n := ((ℓ n : ℝ)^(θ-1)).toNNReal
    let u n k := (layerAlgorithm.perimPointed (m n) k : ℝ) / ℓ n
    let h n := layerWatchHeight (m n).map (EdgePeelingAlgorithm.pickPointed (m n).map.toRootedMap (m n).pt)
    let X n := sampledPath (Δ n) (h n) (stoppedMeshValues (((cutoff n : ℝ)+1)/ℓ n) ((cutoff n : ℝ)/ℓ n) (u n))
    let P n := heightHandoffParent θ (ℓ n) (r n) (p n) (V n)
    (∀ T, TendstoUniformlyOn (fun n s => meshPath (a n) (u n) (align n s)) g atTop (Iic T)) →
    (∀ T ∈ beforeAbsorption ζ, TendstoUniformlyOn
      (fun n => meshPath (a n) (fun j => (h n j : ℝ≥0) / Δ n)) clock atTop (Iic T)) →
    (∀ᶠ n in atTop, C n) ∧ Tendsto (fun n => (P n).1) atTop (𝓝 (clock t)) ∧
      Tendsto (fun n => (p n : ℝ) / ℓ n) atTop (𝓝 (drop g t)) ∧
      ∀ᶠ n in atTop, ((P n).2.2 : Path) = X n ∧
        (∀ s < (P n).1, b/2 ≤ (P n).2.2 s) ∧ (P n).2.2 (P n).1 = 0 := by
  intro a Δ u h X P hu hclock
  have ha (n : ℕ) : 0 < a n := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hℓ n)) _)
  have hΔ (n : ℕ) : 0 < Δ n := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hℓ n)) _)
  have haInf : Tendsto a atTop atTop := Real.tendsto_toNNReal_atTop.comp
    ((tendsto_rpow_atTop (zero_lt_one.trans hθ)).comp (tendsto_natCast_atTop_atTop.comp hℓInf))
  have hΔInf : Tendsto Δ atTop atTop := Real.tendsto_toNNReal_atTop.comp
    ((tendsto_rpow_atTop (sub_pos.mpr hθ)).comp (tendsto_natCast_atTop_atTop.comp hℓInf))
  have hdrop := hb.trans hside
  have hact := (continuous_snd.tendsto (drop g t,clock t)).comp
    (tendsto_peelDrop_and_activationLevel haInf hΔInf hg halign hu hclock hcc ht htlive hdrop)
  have posFuture := eventually_pointed_handoff_positive_future hℓ hℓInf hθ hg halign ht htag hdrop hu
  have hd : Tendsto (fun n => ((cutoff n : ℝ)+1)/ℓ n) atTop (𝓝 b) := by
    simpa only [add_div, add_zero, Function.comp_def] using
      hcut.add (tendsto_one_div_atTop_nhds_zero_nat.comp hℓInf)
  have hprefix := eventually_first_mesh_handoff_prefix (Eventually.of_forall ha) hg ht (hu t)
    hb hreg hd hcut hfreeze htag hside hfirst
  have H (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, C n ∧
      (P n).1 = activationLevel (Δ n) (h n) ⌈a n * align n t⌉₊ ∧
      |(p n : ℝ) / ℓ n - drop g t| < ε ∧ ((P n).2.2 : Path) = X n ∧
      (∀ s < (P n).1, b/2 ≤ (P n).2.2 s) ∧ (P n).2.2 (P n).1 = 0 := by
    obtain ⟨δ,hδ,hw⟩ := eventually_pointed_handoff_birth_has_good_window (Eventually.of_forall ha)
      hℓ hℓInf hg ht (hu t) hb hreg hcut hfreeze htag hside hfirst hc hctag hcb hFine hwin
      (ε/2) (half_pos hε)
    filter_upwards [hw, posFuture, hprefix, hcut.eventually_const_lt (half_lt_self hb)] with k hk hpos hpre hkb
    obtain ⟨j,T,d,slot,B,hnext,hdmem,hidx,hroot,hslot,hB,hfrozen,hmass,hbudget,hmargin,hgood⟩ := hk
    have hstep : T.peels (j+1) = T.peels j + 1 := by rw [FrontierMark.peels, ite_eq_left ⟨d,hdmem,hnext⟩]
    have hidx' : T.peels j + 1 = ⌈a k * align k t⌉₊ := by
      rw [hidx]
      exact Nat.sub_add_cancel (Nat.ceil_pos.mpr (mul_pos (ha k) (zero_le.trans_lt ((align k).strictMono ht))))
    obtain ⟨n,z,I,W,hjn,hn,hmark,hstop,haddr,hlevel,herr⟩ :=
      exists_pointed_settled_handoff_of_good_window T hdmem hnext (hpos j T hidx' hstep)
        hroot hslot hB hfrozen (hℓ k) hδ.2 hmass hbudget hmargin hgood
    have hC := hcert k ⟨n,z,hmark,hstop⟩
    obtain ⟨hN,hp,hi,⟨z',hz',hstop'⟩,hlevel',hV⟩ := hdata k hC
    have hN' : N k = n := ((isMarkedHistoryStop_pointedRootHandoff (cutoff k)).unique
      ⟨inferInstance,hz'⟩ hstop' ⟨inferInstance,hmark⟩ hstop).1
    rw [hN'] at hN hp hi
    let R := boundarySideHeight (m k).map d + 1
    have hi' : i k = I.val := by
      obtain ⟨hi₀,h₀⟩ := retainedSlotAddress_spec hi
      obtain ⟨hi₁,h₁⟩ := retainedSlotAddress_spec haddr
      exact congrArg Fin.val (retainedAddresses_index_unique layerAlgorithm (m k).map (cutoff k) n
        ⟨i k,hi₀⟩ ⟨I.val,hi₁⟩ [] h₀ h₁)
    rw [hi'] at hp
    have hr : r k = R := by
      rw [hN',hi'] at hlevel'
      have hpos := hole_halfPerimeter_pos
        (frontier_of_reachable (perimeter_pos (m k).map) (explore_reachable layerAlgorithm (m k).map n))
        (List.getElem_mem I.isLt)
      have hnil : (layerAlgorithm.explore (m k).map n).holes[I.val] ≠ [] := by
        intro he
        simp only [he, List.length_nil, Nat.zero_div, lt_irrefl] at hpos
      obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ hnil
      exact WithTop.coe_injective ((hlevel' _ (List.getElem?_eq_getElem I.isLt) _ he).symm.trans (hlevel e he))
    have hdate : (P k).1 = (R : ℝ≥0) / Δ k := by
      change ((r k : ℝ) / (ℓ k : ℝ) ^ (θ-1)).toNNReal = _
      rw [hr]
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_div, NNReal.coe_natCast]
      rw [show (Δ k : ℝ) = (ℓ k : ℝ) ^ (θ-1) from Real.coe_toNNReal _ (by positivity)]
    have hA := activationLevel_pointed_eq_of_trace (finite_hasFiniteApproximants (m k).map) T hnext hdmem (Δ k)
    rw [hidx'] at hA
    have hl : 0 < (ℓ k : ℝ) := Nat.cast_pos.mpr (hℓ k)
    have hstepW : W.peels (j+1) = T.peels (j+1) := (tagged_trace_agrees_on_overlap W T hjn le_rfl).2
    have hW (s : ℕ) (hs : s ≤ j+1) := tagged_trace_agrees_on_overlap W T (hs.trans hjn) hs
    have hsmall : layerAlgorithm.perimPointed (m k) (W.peels (j+1)) ≤ cutoff k := by
      rw [hstepW, hstep, hidx]
      exact (Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hl).mp hpre.2.2.2.1)).le
    have hkeep (s : ℕ) (hs : s ≤ W.peels j) : cutoff k < layerAlgorithm.perimPointed (m k) s := by
      rw [(hW j (Nat.le_succ j)).2,hidx] at hs
      exact Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hl).mp (hpre.1 s hs))
    have hdrop' (s : ℕ) (hs : s < W.peels j) :
        layerAlgorithm.perimPointed (m k) s ≤ layerAlgorithm.perimPointed (m k) (s+1) + cutoff k + 1 := by
      rw [(hW j (Nat.le_succ j)).2,hidx] at hs
      have hh := hpre.2.1 s hs
      change (layerAlgorithm.perimPointed (m k) s : ℝ) / ℓ k -
        (layerAlgorithm.perimPointed (m k) (s+1) : ℝ) / ℓ k ≤ ((cutoff k : ℝ)+1) / ℓ k at hh
      rw [← sub_div, div_le_div_iff_of_pos_right hl, sub_le_iff_le_add] at hh
      exact_mod_cast (show (layerAlgorithm.perimPointed (m k) s : ℝ) ≤
        layerAlgorithm.perimPointed (m k) (s+1) + cutoff k + 1 by linarith)
    have hroot' (s : ℕ) (hs : s ≤ j) :
        retainedRootAtPeel layerAlgorithm (m k).map (cutoff k) s = some (W.hole s) :=
      (hW s (hs.trans (Nat.le_succ j))).1.symm ▸ hroot s hs
    have hprefix' := erased_retainedLabelPathAt_root_eq_sampled_pointed_handoff (hℓ k) W hjn
      hnext hn hroot' hkeep hdrop' (Or.inl hsmall) θ
    have hdate_iff (s : ℝ≥0) : s < (P k).1 ↔ ⌊(ℓ k : ℝ)^(θ-1) * (s : ℝ)⌋₊ < r k := by
      rw [hdate, hr, Nat.floor_lt (by positivity)]
      change _ ↔ (ℓ k : ℝ)^(θ-1) * (s : ℝ) < (R : ℝ)
      rw [← NNReal.coe_lt_coe, NNReal.coe_div, NNReal.coe_natCast,
        show (Δ k : ℝ) = (ℓ k : ℝ) ^ (θ-1) from Real.coe_toNNReal _ (by positivity),
        lt_div_iff₀ (Real.rpow_pos_of_pos hl _), mul_comm]
    have hP (s : ℝ≥0) : (P k).2.2 s =
        if s < (P k).1 then retainedLabelPathAt θ (cutoff k) (ℓ k) (m k).map s [] else 0 := by
      let g := ⌊(ℓ k : ℝ)^(θ-1) * (s : ℝ)⌋₊
      change (if g < r k then V k g [] else 0) = _
      by_cases hs : s < (P k).1
      · rw [ite_eq_left hs, ite_eq_left ((hdate_iff s).mp hs)]
        exact (hV g ((hdate_iff s).mp hs) []).symm
      · rw [ite_eq_right hs, ite_eq_right ((hdate_iff s).not.mp hs)]
    refine ⟨hC,hdate.trans hA.symm, ?_, ?_, ?_, ?_⟩
    · rwa [hp, add_halves] at herr
    · funext s
      rw [hP,hdate]
      exact congrFun hprefix' s
    · intro s hs
      rw [hP, ite_eq_left hs]
      let G := ⌊(ℓ k : ℝ)^(θ-1) * (s : ℝ)⌋₊
      obtain ⟨v,hv⟩ := exists_firstSettled (m k).map (finite_hasFiniteApproximants (m k).map) G
      have hG : G < boundarySideHeight (m k).map d + 1 := by
        have hG' := (hdate_iff s).mp hs
        rw [hr] at hG'
        exact hG'
      have hvj : v ≤ j := le_of_not_gt (fun hlt =>
        (not_lt_of_ge (Nat.le_of_lt_succ hG))
          ((peel_before_firstSettled_iff (finite_hasFiniteApproximants (m k).map) hv hnext).mp hlt))
      have H := (mem_retainedAddresses_root_iff layerAlgorithm (m k).map (cutoff k) v _).mpr (hroot' v hvj)
      let W' : FrontierMark layerAlgorithm (m k).map (fun d => (m k).pt ∈ fillingVertices d) v :=
        ⟨W.hole, fun i hi => W.frontier i (hi.trans (hvj.trans (Nat.le_of_succ_le hjn))),
          fun i hi => W.mem i (hi.trans (hvj.trans (Nat.le_of_succ_le hjn))),
          fun i hi => W.marked i (hi.trans (hvj.trans (Nat.le_of_succ_le hjn))),
          fun i hi => W.unique i (hi.trans (hvj.trans (Nat.le_of_succ_le hjn)))⟩
      change b/2 ≤ retainedLabelAt (ℓ k) (cutoff k) G (m k).map []
      rw [retainedLabelAt_eq_tagged_perimeter W' hv H,
        ← perimPointed_eq_of_tagged_trace (finite_hasFiniteApproximants (m k).map) W
          (hvj.trans (Nat.le_of_succ_le hjn))]
      have hmono : Monotone W.peels := monotone_nat_of_le_succ (fun i => by
        rw [FrontierMark.peels]
        exact Nat.le_add_right ..)
      exact hkb.le.trans ((div_le_div_iff_of_pos_right hl).mpr
        (by exact_mod_cast (hkeep (W.peels v) (hmono hvj)).le))
    · rw [hP, ite_eq_right (lt_irrefl _)]
  refine ⟨(H 1 zero_lt_one).mono fun _ h => h.1, hact.congr' ((H 1 zero_lt_one).mono fun _ h => h.2.1.symm),
    ?_, (H 1 zero_lt_one).mono fun _ h => h.2.2.2⟩
  rw [Metric.tendsto_nhds]
  exact fun ε hε => (H ε hε).mono fun _ h => Real.dist_eq .. ▸ h.2.2.1

private theorem pointed_trace_length_eq_two_perim {u : PMap} [Finite u.map.Dart] {j N : ℕ}
    (T : FrontierMark layerAlgorithm u.map (fun b => u.pt ∈ fillingVertices b) N) (hj : j ≤ N) :
    (T.hole j).length = 2 * layerAlgorithm.perimPointed u (T.peels j) := by
  have H := perimPointed_eq_of_tagged_trace (finite_hasFiniteApproximants u.map) T hj
  exact_mod_cast (show ((T.hole j).length : ℝ) = 2 * layerAlgorithm.perimPointed u (T.peels j) by linarith)

/-- A split with two retained daughters and a freeze with two discarded
daughters both retire the empty address at the actual pointed peel. -/
theorem retainedRootAtPeel_none_of_pointed_split_or_double_freeze
    {u : PMap} [Finite u.map.Dart] {j cutoff : ℕ}
    (T : FrontierMark layerAlgorithm u.map (fun b => u.pt ∈ fillingVertices b) (j+1))
    {d : u.map.Dart} (hd : d ∈ T.hole j)
    (hnext : layerAlgorithm.next u.map (layerAlgorithm.explore u.map j) = some d)
    (hroot : retainedRootAtPeel layerAlgorithm u.map cutoff j = some (T.hole j))
    (hcase :
      (cutoff < layerAlgorithm.perimPointed u (T.peels (j+1)) ∧
        layerAlgorithm.perimPointed u (T.peels (j+1)) + cutoff + 1 <
          layerAlgorithm.perimPointed u (T.peels j)) ∨
      (layerAlgorithm.perimPointed u (T.peels (j+1)) ≤ cutoff ∧
        layerAlgorithm.perimPointed u (T.peels j) ≤
          layerAlgorithm.perimPointed u (T.peels (j+1)) + cutoff + 1)) :
    retainedRootAtPeel layerAlgorithm u.map cutoff (j+1) = none := by
  let C := peelHole (layerAlgorithm.explore u.map j).faces d (after d (T.hole j))
  have hl₀ := pointed_trace_length_eq_two_perim T (Nat.le_succ j)
  have hl₁ := pointed_trace_length_eq_two_perim T le_rfl
  rw [retainedRootAtPeel, hroot]
  simp only [Option.bind]
  rw [hnext]
  simp only [ite_eq_left hd]
  rw [← show C = peelHole (layerAlgorithm.explore u.map j).faces d (after d (T.hole j)) from rfl]
  rcases hcase with ⟨hlive,hlarge⟩ | ⟨hsmall,hnotlarge⟩
  · have hb : cutoff < (T.hole (j+1)).length / 2 := by omega
    obtain ⟨b,c,hC,hb,hc⟩ := tagged_peel_retained_split_of_drop
      (finite_hasFiniteApproximants u.map) T hnext hd hb (by omega)
    simp [C,hC,hb,hc]
  · have hCt : T.hole (j+1) ∈ C := T.child_after_hit le_rfl hd hnext
    have hlen : C.length ≤ 2 := peelHole_length_le_two _ _ _
    have hb : ¬ cutoff < (T.hole (j+1)).length / 2 := by omega
    cases hC : C with
    | nil => simp
    | cons b L =>
      cases L with
      | nil =>
        have he := List.mem_singleton.mp (hC ▸ hCt)
        rw [he] at hb
        simp [hb]
      | cons c L =>
        have hnil : L = [] := by
          rw [hC, List.length_cons,List.length_cons] at hlen
          exact List.length_eq_zero_iff.mp (by omega)
        subst L
        have hsz := tagged_split_side_length T hnext hd hC
        have he : T.hole (j+1) = b ∨ T.hole (j+1) = c := by simpa [hC] using hCt
        by_cases ht : T.hole (j+1) = b
        · rw [ite_eq_left ht] at hsz
          rw [ht] at hb
          have hc : ¬ cutoff < c.length / 2 := by omega
          simp [hb,hc]
        · rw [ite_eq_right ht] at hsz
          rw [he.resolve_left ht] at hb
          have hB : ¬ cutoff < b.length / 2 := by omega
          simp [hb,hB]

/-- If the root retires while the mark is still live at its activation
layer, the actual depth-zero path is the stopped pointed mesh. -/
theorem retainedLabelPathAt_root_eq_sampled_pointed_of_retired
    {u : PMap} [Finite u.map.Dart] {j n l cutoff : ℕ} (hl : 0 < l)
    (T : FrontierMark layerAlgorithm u.map (fun b => u.pt ∈ fillingVertices b) n) (hjn : j+1 ≤ n)
    {d : u.map.Dart} (hd : layerAlgorithm.next u.map (layerAlgorithm.explore u.map j) = some d)
    (hn : FirstSettled u.map (boundarySideHeight u.map d + 1) n)
    (hroot : ∀ k ≤ j, retainedRootAtPeel layerAlgorithm u.map cutoff k = some (T.hole k))
    (hkeep : ∀ i ≤ T.peels j, cutoff < layerAlgorithm.perimPointed u i)
    (hdrop : ∀ i < T.peels j, layerAlgorithm.perimPointed u i ≤
      layerAlgorithm.perimPointed u (i + 1) + cutoff + 1)
    (hstop : layerAlgorithm.perimPointed u (T.peels (j+1)) ≤ cutoff ∨
      T.peels j < T.peels (j+1) ∧ layerAlgorithm.perimPointed u (T.peels (j+1)) + cutoff + 1 <
        layerAlgorithm.perimPointed u (T.peels j))
    (hretired : retainedRootAtPeel layerAlgorithm u.map cutoff (j+1) = none) (θ : ℝ) :
    (fun t => retainedLabelPathAt θ cutoff l u.map t []) =
      sampledPath ((l : ℝ)^(θ-1)).toNNReal
        (layerWatchHeight u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt))
        (stoppedMeshValues (((cutoff : ℝ)+1)/l) ((cutoff : ℝ)/l)
          (fun i => (layerAlgorithm.perimPointed u i : ℝ)/l)) := by
  rw [← erased_retainedLabelPathAt_root_eq_sampled_pointed_handoff hl T hjn hd hn hroot
    hkeep hdrop hstop θ]
  let r := boundarySideHeight u.map d + 1
  let rate := ((l : ℝ)^(θ-1)).toNNReal
  let date := (r : ℝ≥0)/rate
  funext t
  change retainedLabelPathAt θ cutoff l u.map t [] =
    if t < date then retainedLabelPathAt θ cutoff l u.map t [] else 0
  by_cases ht : t < date
  · rw [ite_eq_left ht]
  · rw [ite_eq_right ht]
    let h := ⌊(l : ℝ)^(θ-1) * (t : ℝ)⌋₊
    have hpow : 0 < (l : ℝ)^(θ-1) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hl) _
    have ht' : (r : ℝ) ≤ (l : ℝ)^(θ-1) * (t : ℝ) := by
      have hh := NNReal.coe_le_coe.mpr (le_of_not_gt ht)
      change (((r : ℝ≥0)/rate : ℝ≥0) : ℝ) ≤ t at hh
      rw [NNReal.coe_div,NNReal.coe_natCast,show (rate : ℝ) = (l : ℝ)^(θ-1) from
        Real.coe_toNNReal _ hpow.le,div_le_iff₀ hpow,mul_comm (t : ℝ)] at hh
      exact hh
    have hle : r ≤ h := (Nat.le_floor_iff (by positivity)).mpr ht'
    let hm := finite_hasFiniteApproximants u.map
    obtain ⟨k,hk⟩ := exists_firstSettled u.map hm h
    have hjk : j+1 ≤ k := Nat.succ_le_of_lt ((peel_before_firstSettled_iff hm hk hd).mpr
      ((Nat.lt_succ_self _).trans_le hle))
    change retainedLabelAt l cutoff h u.map [] = 0
    rw [retainedLabelAt_root_of_firstSettled hk,retainedRootAtPeel_none_of_le hjk hretired]
    rfl

end GrowthFragmentationMartingales.T68W
