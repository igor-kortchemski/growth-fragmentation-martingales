/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.PointedDepthZeroRows
public import GrowthFragmentationMartingales.Proofs.T68W.PointedHandoffLimits

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open PlanarMapsGrowthFragmentations.K4InverseSampling
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68W

open T68 T68R N5 N6 N21 GrowthFragmentationMartingales.P63 WithHoles

private theorem tendsto_child_perimeter_of_positive_fraction
    {p ℓ : ℕ → ℕ} (hℓ : ∀ n, 0 < ℓ n) (hℓInf : Tendsto ℓ atTop atTop)
    {r : ℝ} (hr : 0 < r) (hp : Tendsto (fun n => (p n : ℝ) / ℓ n) atTop (𝓝 r)) :
    Tendsto p atTop atTop := by
  apply tendsto_atTop.2
  intro k
  have hlInf : Tendsto (fun n => (ℓ n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hℓInf
  filter_upwards [hp.eventually (Ioi_mem_nhds (half_lt_self hr)),
    hlInf.eventually_ge_atTop ((k : ℝ) / (r/2))]
    with n hn hℓn
  change r / 2 < (p n : ℝ)/ℓ n at hn
  have ha := (lt_div_iff₀ (Nat.cast_pos.mpr (hℓ n))).1 hn
  have hb := (div_le_iff₀ (half_pos hr)).1 hℓn
  exact_mod_cast (show (k : ℝ) ≤ p n by nlinarith)

set_option maxHeartbeats 1000000 in
/-- On a coupled pointed mesh, the selected depth-zero observations
either match a single ordinary continuation or eventually use the
erased tagged height path as their fallback. -/
theorem pointed_depthZero_cases_of_calibrated_mesh
    {m : ℕ → PMap} [∀ n, Finite (m n).map.Dart] {ℓ cutoff : ℕ → ℕ}
    (hℓ : ∀ n, 0 < ℓ n) (hℓInf : Tendsto ℓ atTop atTop) {θ : ℝ} (hθ : 1 < θ)
    {v : ℝ≥0} (hv : 0 < v) {ζ : ℝ≥0∞}
    {C : ℝ≥0 → ℝ≥0} (hm : StrictMonoOn C (beforeAbsorption ζ))
    (hc : ContinuousOn C (beforeAbsorption ζ)) (hC₀ : C 0 = 0)
    {g : Path} (hg : IsCadlag g) (htail : SmallBeforeAbsorption ζ g)
    (hpos : ∀ s ∈ beforeAbsorption ζ, 0 < g s)
    {align : ℕ → ℝ≥0 ≃o ℝ≥0} (halign : TendstoUniformly (fun n t => align n t) id atTop)
    {b : ℝ} (hb : 0 < b) (hstart : b < g 0) (hreg : RegularWatchCutoff b g)
    (hcut : Tendsto (fun n => (cutoff n : ℝ) / ℓ n) atTop (𝓝 b))
    (hwin : ∀ (f k : ℕ) (u : List Bool) (bit : Bool), ∀ᶠ n in atTop, ∀ j slot,
      RetainedSplitSlot layerAlgorithm (perimeterCutoff (((f : ℝ)+1)⁻¹) (ℓ n)) u bit (m n).map (j+1) slot →
      ((k : ℝ)+1)⁻¹ * ℓ n ≤ daughterHalfPerim (m n).map (j+1) slot 0 →
      (daughterHalfPerim (m n).map (j+1) slot 0 : ℝ) ≤ ((k : ℝ)+1) * ℓ n →
      ¬ DaughterWindowBad (m n).map (j+1) slot (((k : ℝ)+1)⁻¹ * ℓ n))
    {cert : ℕ → Prop} {r N p i : ℕ → ℕ} {V : ℕ → ℕ → List Bool → ℝ}
    (hcert : ∀ n, cert n ↔ ∃ j k, pointedSlot layerAlgorithm (m n) j k ∧
        PointedRootHandoffStop (cutoff n) (m n) j k)
    (hdata : ∀ n, cert n → FirstSettled (m n).map (r n) (N n) ∧
      slotHalfPerim layerAlgorithm (m n).map (N n) (i n) = p n ∧
      retainedSlotAddress layerAlgorithm (m n).map (cutoff n) (N n) (i n) = some [] ∧
      (∃ z, pointedSlot layerAlgorithm (m n) (N n) z ∧ PointedRootHandoffStop (cutoff n) (m n) (N n) z) ∧
      (∀ c, (layerAlgorithm.explore (m n).map (N n)).holes[i n]? = some c → ∀ e ∈ c,
        exploredHeight (layerAlgorithm.explore (m n).map (N n)) ((m n).map.edge e) = (r n : WithTop ℕ)) ∧
      ∀ h < r n, ∀ a, retainedLabelAt (ℓ n) (cutoff n) h (m n).map a = V n h a)
    (A : DrivingArray) (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    {x : ℝ} (hx : 0 < x) (leaf : ℕ → ℕ) :
    let a n := ((ℓ n : ℝ)^θ).toNNReal
    let Δ n := ((ℓ n : ℝ)^(θ-1)).toNNReal
    let u n k := (layerAlgorithm.perimPointed (m n) k : ℝ) / ℓ n
    let h n := layerWatchHeight (m n).map (EdgePeelingAlgorithm.pickPointed (m n).map.toRootedMap (m n).pt)
    let X n := sampledPath (Δ n) (h n) (stoppedMeshValues (((cutoff n : ℝ)+1)/ℓ n) ((cutoff n : ℝ)/ℓ n) (u n))
    let P n := heightHandoffParent θ (ℓ n) (r n) (p n) (V n)
    let Z := inverseClockPath ζ C g
    let α := 1 - θ
    let y (u : Ulam) := (A u).1.1
    let l (u : Ulam) := (A u).2
    let f := cell α x y l []
    let G (s : ℝ≥0) := (taggedPath α x y l leaf s).1
    let H n := jumpCutHistory (e n) (A []).1
    let raw n := firstLiveJump e n (A []) ∧
      negJumpTime f (leaf 0) = (switchAge α x (H n) : ℝ≥0∞) ∧
      FirstRawTagHandoff x b (H n).1 (H n).2.1
    (∀ T, TendstoUniformlyOn (fun n s => meshPath (a n) (u n) (align n s)) g atTop (Iic T)) →
    (∀ T ∈ beforeAbsorption ζ, TendstoUniformlyOn
      (fun n => meshPath (a n) (fun j => (h n j : ℝ≥0) / Δ n)) C atTop (Iic T)) →
    J1Tendsto X (fun s => if (s : ℝ≥0∞) < watchRetainedStop b b Z then Z s else 0) →
    (∀ u, y u 0 = 0) → (∀ j : ℕ, 0 < l [j]) →
    (∀ k, birthTime α x y l (leafAncestor leaf k) ≠ ⊤) →
    IsCadlag f → IsCadlag G →
    (∀ s, 0 < negJump f s → negJump f s < f s) →
    b ∉ rationalPrefixInfima f →
    ∀ q ≥ 0, jumpPowerSum f q ⊤ ≠ ⊤ →
    (∀ s, (retainedBirths α x b y l s).Finite) →
    Z = (fun s => G (v*s)) →
    (∃ n, raw n ∧
      let Q := rawHandoffParent θ v hx (H n)
      (∀ᶠ n in atTop, cert n) ∧ Tendsto P atTop (𝓝 Q) ∧ Tendsto p atTop atTop ∧
      Tendsto (fun n => (cutoff n : ℝ) / p n) atTop (𝓝 (b / Q.2.1)) ∧ 0 < Q.1 ∧ 0 < Q.2.1 ∧
      (∀ s < Q.1, b/2 ≤ Q.2.2 s) ∧ (∀ s ≥ Q.1, Q.2.2 s = 0) ∧
      (∀ᶠ n in atTop, ∀ s < (P n).1, b/2 ≤ (P n).2.2 s) ∧
      (∀ᶠ n in atTop, (P n).2.2 (P n).1 = 0)) ∨
    ((∀ n, ¬ raw n) ∧ (∀ᶠ n in atTop, ¬ cert n) ∧
      J1Tendsto (fun n s => retainedLabelPathAt θ (cutoff n) (ℓ n) (m n).map s [])
        (fun s => cellBinaryReadout α x b y l (v*s) [])) := by
  intro a Δ u h X P Z α y l f G H raw hu hclock hX hzero hlife hfin hroot hG hstrict hregf q hq hpow hbirth hZ
  obtain ⟨t,ht,ht₀,hgt,hstop,hprev,hcase⟩ :=
    exists_first_live_tagged_cutoff_event hg htail hpos hb hstart
  have hfirst (s : ℝ≥0) (hs : s < t) : drop g s ≤ b := (hprev s hs).2
  have hinactive (hc' : WatchRetainedSplit b b g t ∨ (g t ≤ b ∧ drop g t ≤ b))
      (hmap : ∀ᶠ n in atTop,
        (¬ ∃ j k, pointedSlot layerAlgorithm (m n) j k ∧ PointedRootHandoffStop (cutoff n) (m n) j k) ∧
        (fun s => retainedLabelPathAt θ (cutoff n) (ℓ n) (m n).map s []) = X n) :
      (∀ n, ¬ raw n) ∧ (∀ᶠ n in atTop, ¬ cert n) ∧
        J1Tendsto (fun n s => retainedLabelPathAt θ (cutoff n) (ℓ n) (m n).map s [])
          (fun s => cellBinaryReadout α x b y l (v*s) []) := by
    obtain ⟨hraw,hread⟩ := pointed_depthZero_cell_fallback_at_live_clock A hx hb leaf hv hm hc hC₀ hg
      ht hgt hstop hc' hzero hlife hfin hroot hG hstrict q hq hpow hbirth hZ
    refine ⟨fun n hn => hraw (e n) hn.1.2 hn.2.1 hn.2.2,
      hmap.mono fun n hn => hn.1 ∘ (hcert n).mp, ?_⟩
    rw [funext hread]
    obtain ⟨Λ,hΛ,h⟩ := hX
    exact ⟨Λ,hΛ,fun T => (h T).congr (hmap.mono fun n hn s _ => (congrFun hn.2 (Λ n s)).symm)⟩
  rcases hcase with hs | ⟨hfreeze,hsmall⟩
  · exact Or.inr (hinactive (.inl hs)
      (eventually_pointed_inactive_root_of_terminal_jump (m := m) hℓ hℓInf hθ hg halign ht₀ hgt (hb.trans hs.1)
        hb hreg hcut hfirst (.inl hs) hu))
  by_cases hside : b < drop g t
  · obtain ⟨j,hj,hraw,hneg,hdate,hmass,hpre,hpos',hzero'⟩ :=
      exists_rawHandoffParent_of_live_clock A e he hx hb leaf hv hm hc hC₀ hg ht₀ ht hstop hgt hsmall hside
        hzero hlife hfin hroot hG hstrict hregf hZ
    let Q := rawHandoffParent θ v hx (H j)
    obtain ⟨s,hs⟩ := exists_nat_one_div_lt (lt_min hgt hb)
    let c := ((s : ℝ)+1)⁻¹
    have hc' : 0 < c := by dsimp [c]; positivity
    have hcb : c < min (g t) b := by simpa only [one_div,Nat.cast_succ] using hs
    obtain ⟨hFine,_⟩ := tendsto_normalized_cutoff_thresholds hℓ hℓInf hc'
    obtain ⟨hact,hret,hmass',hpaths⟩ := tendsto_pointed_handoff_parent_of_matched_mesh (m := m)
      hℓ hℓInf hθ hg halign ht₀ ht hc hb hreg hcut hfreeze hgt hside hfirst hc'
      (hcb.trans_le (min_le_left ..)) (hcb.trans_le (min_le_right ..)) hFine (hwin s)
      (fun n => (hcert n).mpr) hdata hu hclock
    have hmass₀ : 0 < drop g t := hb.trans hside
    have hdate' : 0 < C t := by
      rw [← hC₀]
      exact hm ((ENNReal.coe_le_coe.mpr (zero_le : 0 ≤ t)).trans_lt ht) ht ht₀
    have htend : Tendsto P atTop (𝓝 Q) := tendsto_handoffParent_of_stopped_path
      (hdate.symm ▸ hret) (hmass.symm ▸ hmass') (hpaths.mono fun _ hn => hn.1) (by rwa [funext hpre])
    have hratio := hcut.div hmass' hmass₀.ne'
    have hratio' : Tendsto (fun n => (cutoff n : ℝ) / p n) atTop (𝓝 (b / Q.2.1)) := by
      rw [hmass]
      exact hratio.congr fun n => div_div_div_cancel_right₀ (Nat.cast_pos.mpr (hℓ n)).ne' _ _
    have ha' : switchAge α x (H j) = v * C t := by
      have hh : switchAge α x (H j) / v = C t := hdate
      rw [mul_comm]
      exact (div_eq_iff hv.ne').mp hh
    have hneg' : negJumpTime f (leaf 0) = (switchAge α x (H j) : ℝ≥0∞) := by
      rw [ha']
      exact hneg
    exact Or.inl ⟨j,⟨hj,hneg',hraw⟩,hact,htend,tendsto_child_perimeter_of_positive_fraction hℓ hℓInf hmass₀ hmass',
      hratio',hdate.symm ▸ hdate',hmass.symm ▸ hmass₀,(fun s hs => (half_le_self hb.le).trans (hpos' s hs)),hzero',
      hpaths.mono (fun _ hn => hn.2.1),hpaths.mono (fun _ hn => hn.2.2)⟩
  · have hdrop := le_of_not_gt hside
    refine Or.inr (hinactive (.inr ⟨hsmall,hdrop⟩) ?_)
    have hnonneg : 0 ≤ drop g t := by
      have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht₀⟩
      have hleft : b ≤ Function.leftLim g t := ge_of_tendsto (hg.tendsto_nhdsLT_leftLim t) (by
        filter_upwards [self_mem_nhdsWithin (s := Iio t)] with s hs
        exact (hprev s hs).1.le)
      exact sub_nonneg.mpr (hsmall.trans hleft)
    rcases hnonneg.eq_or_lt with h | h
    · exact eventually_pointed_inactive_root_of_continuous_freeze (m := m) hℓ hℓInf hθ hg halign ht₀ h.symm
        hb hreg hcut hfirst hfreeze hu
    · exact eventually_pointed_inactive_root_of_terminal_jump (m := m) hℓ hℓInf hθ hg halign ht₀ hgt h
        hb hreg hcut hfirst (.inr ⟨hfreeze,hdrop⟩) hu

end GrowthFragmentationMartingales.T68W
