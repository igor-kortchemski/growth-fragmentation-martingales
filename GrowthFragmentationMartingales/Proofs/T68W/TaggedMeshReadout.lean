/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedSplitMatching
public import GrowthFragmentationMartingales.Proofs.T68R.SampledStop
public import GrowthFragmentationMartingales.Proofs.T68R.RetainedSplitStop
public import GrowthFragmentationMartingales.Proofs.T68R.GlobalBirth

public section

open Filter Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open PlanarMapsGrowthFragmentations.K4InverseSampling
open GrowthFragmentationMartingales.P63 WithHoles
open scoped NNReal Topology Classical

namespace GrowthFragmentationMartingales.T68W

open T68 T68R P66

/-- A retained tagged split at an own-peel index, including its address
extension for each possible parent address. -/
@[expose] def TaggedSplitReadoutAt (A : EdgePeelingAlgorithm) {m : BMap}
    (mark : List m.Dart → Prop) (i cutoff : ℕ) (bit : Bool) : Prop :=
  ∃ (j : ℕ) (T : FrontierMark A m mark (j+1)) (d : m.Dart) (b c : List m.Dart),
    T.peels j = i ∧ d ∈ T.hole j ∧ A.next m (A.explore m j) = some d ∧
    peelHole (A.explore m j).faces d (after d (T.hole j)) = [b,c] ∧
    cutoff < b.length / 2 ∧ cutoff < c.length / 2 ∧
    ∀ u, (T.hole j,some u) ∈ retainedAddresses A m cutoff j →
      (T.hole (j+1),some (u ++ [bit])) ∈ retainedAddresses A m cutoff (j+1)

private theorem eventually_taggedSplitReadoutAt_of_aligned_mesh {A : EdgePeelingAlgorithm}
    {m : ℕ → BMap} {mark : ∀ i, List (m i).Dart → Prop} (hm : ∀ i, HasFiniteApproximants (m i))
    {a : ℕ → ℝ≥0} (ha : ∀ᶠ i in atTop, 0 < a i) {cutoff ℓ : ℕ → ℕ} (hℓ : ∀ i, 0 < ℓ i)
    (hℓInf : Tendsto ℓ atTop atTop)
    {u : ℕ → ℕ → ℝ}
    (hread : ∀ i k, 0 < u i (k+1) →
      ∃ (j : ℕ) (T : FrontierMark A (m i) (mark i) (j+1)) (d : (m i).Dart),
        T.peels j = k ∧ d ∈ T.hole j ∧ A.next (m i) (A.explore (m i) j) = some d ∧
        ((T.hole j).length : ℝ) / 2 / ℓ i = u i k ∧
        ((T.hole (j+1)).length : ℝ) / 2 / ℓ i = u i (k+1))
    {g : Path} (hg : IsCadlag g) {align : ℕ → ℝ≥0 ≃o ℝ≥0} {t : ℝ≥0} (ht : 0 < t)
    (hu : TendstoUniformlyOn (fun i s => meshPath (a i) (u i) (align i s)) g atTop (Iic t))
    {threshold : ℝ} (hb : 0 ≤ threshold)
    (hcut : Tendsto (fun i => (cutoff i : ℝ) / ℓ i) atTop (𝓝 threshold))
    (hvalue : threshold < g t) (hdrop : threshold < drop g t) (hgap : g t ≠ drop g t) :
    ∀ᶠ i in atTop, TaggedSplitReadoutAt A (mark i) (⌈a i * align i t⌉₊ - 1) (cutoff i)
      (decide (g t < drop g t)) := by
  let k i := ⌈a i * align i t⌉₊
  obtain ⟨_,hpair⟩ := tendsto_tagged_mesh_jump_pair ha hg ht (hb.trans_lt hdrop) hu
  have hv : Tendsto (fun i => u i (k i)) atTop (𝓝 (g t)) :=
    (continuous_fst.tendsto (g t,drop g t)).comp hpair
  have hd' : Tendsto (fun i => u i (k i-1) - u i (k i)) atTop (𝓝 (drop g t)) :=
    (continuous_snd.tendsto (g t,drop g t)).comp hpair
  have H : ∀ᶠ i in atTop, 0 < k i ∧ 0 < u i (k i) := by
    filter_upwards [ha,hv.eventually_const_lt (hb.trans_lt hvalue)] with i hi hp
    have htime : 0 < align i t := zero_le.trans_lt ((align i).strictMono ht)
    exact ⟨Nat.ceil_pos.mpr (mul_pos hi htime),hp⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  let p (i : ℕ) := i + N
  have hpi : Tendsto p atTop atTop := tendsto_add_atTop_nat N
  have hn (i : ℕ) : k (p i) - 1 + 1 = k (p i) :=
    Nat.sub_add_cancel (hN (p i) (Nat.le_add_left _ _)).1
  choose j T d hi hd hnext hpre hpost using fun i =>
    hread (p i) (k (p i) - 1) (by rw [hn i]; exact (hN (p i) (Nat.le_add_left _ _)).2)
  have he (i : ℕ) : ((T i).hole (j i+1)).length / (2 : ℝ) / ℓ (p i) = u (p i) (k (p i)) := by
    simpa only [hn i] using hpost i
  have hmass : Tendsto (fun i => (((T i).hole (j i+1)).length : ℝ) / 2 / ℓ (p i))
      atTop (𝓝 (g t)) := by
    simpa only [he,Function.comp_def] using hv.comp hpi
  have hdrops : Tendsto (fun i => (((T i).hole (j i)).length : ℝ) / 2 / ℓ (p i) -
      (((T i).hole (j i+1)).length : ℝ) / 2 / ℓ (p i)) atTop (𝓝 (drop g t)) := by
    simpa only [he,hpre,Function.comp_def] using hd'.comp hpi
  have h := eventually_tagged_retained_split_address_of_mass_limits (fun i => hm (p i)) T
    (fun i => hℓ (p i)) (hℓInf.comp hpi) hnext hd hgap rfl (hcut.comp hpi)
    hvalue hdrop hmass hdrops
  have h' : ∀ᶠ i in atTop, TaggedSplitReadoutAt A (mark (p i)) (k (p i) - 1)
      (cutoff (p i)) (decide (g t < drop g t)) := by
    filter_upwards [h] with i ⟨⟨b,c,hbc,hb',hc'⟩,haddr⟩
    exact ⟨j i,T i,d i,b,c,hi i,hd i,hnext i,hbc,hb',hc',haddr⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp h'
  refine eventually_atTop.mpr ⟨M+N,fun i hmi => ?_⟩
  have hh := hM (i-N) (by omega)
  let Q i := TaggedSplitReadoutAt A (mark i) (k i - 1) (cutoff i) (decide (g t < drop g t))
  change Q (p (i-N)) at hh
  exact (show p (i-N) = i from Nat.sub_add_cancel (by omega)) ▸ hh

/-- For infinite maps a matched retained jump of the own-peel watch
has the associated binary readout in the actual marked history. -/
theorem eventually_infinite_taggedSplitReadoutAt_of_aligned_mesh {A : EdgePeelingAlgorithm}
    (hA : A.IsExhaustive) {m : ℕ → BMap} {cutoff ℓ : ℕ → ℕ}
    (hm : ∀ i, InfiniteWatchGood A (ℓ i) (m i))
    {a : ℕ → ℝ≥0} (ha : ∀ᶠ i in atTop, 0 < a i) (hℓ : ∀ i, 0 < ℓ i)
    (hℓInf : Tendsto ℓ atTop atTop) {g : Path} (hg : IsCadlag g)
    {align : ℕ → ℝ≥0 ≃o ℝ≥0} {t : ℝ≥0} (ht : 0 < t)
    (hu : TendstoUniformlyOn
      (fun i s => meshPath (a i) (fun k => (A.perimInf (m i) k : ℝ) / ℓ i) (align i s))
      g atTop (Iic t))
    {threshold : ℝ} (hb : 0 ≤ threshold)
    (hcut : Tendsto (fun i => (cutoff i : ℝ) / ℓ i) atTop (𝓝 threshold))
    (hvalue : threshold < g t) (hdrop : threshold < drop g t) (hgap : g t ≠ drop g t) :
    ∀ᶠ i in atTop, TaggedSplitReadoutAt A (fun b => ((m i).inside b).Infinite)
      (⌈a i * align i t⌉₊ - 1) (cutoff i) (decide (g t < drop g t)) := by
  refine eventually_taggedSplitReadoutAt_of_aligned_mesh (fun i => (hm i).approx) ha hℓ hℓInf
    ?_ hg ht hu hb hcut hvalue hdrop hgap
  intro i k _
  obtain ⟨j,T,d,hpre,hpost,hd,hnext⟩ := exists_infinite_tagged_trace_at_peel hA (hm i) k
  refine ⟨j,T,d,hpre,hd,hnext,?_,?_⟩
  · rw [← perimInf_eq_of_tagged_trace (hm i).approx T (Nat.le_succ j),hpre]
  · rw [← perimInf_eq_of_tagged_trace (hm i).approx T le_rfl,hpost]

/-- For pointed maps a matched retained jump of the own-peel watch
has the associated binary readout in the actual marked history. -/
theorem eventually_pointed_taggedSplitReadoutAt_of_aligned_mesh {A : EdgePeelingAlgorithm}
    (hA : A.IsExhaustive) {m : ℕ → PMap} [∀ i, Finite (m i).map.Dart] {cutoff ℓ : ℕ → ℕ}
    {a : ℕ → ℝ≥0} (ha : ∀ᶠ i in atTop, 0 < a i) (hℓ : ∀ i, 0 < ℓ i)
    (hℓInf : Tendsto ℓ atTop atTop) {g : Path} (hg : IsCadlag g)
    {align : ℕ → ℝ≥0 ≃o ℝ≥0} {t : ℝ≥0} (ht : 0 < t)
    (hu : TendstoUniformlyOn
      (fun i s => meshPath (a i) (fun k => (A.perimPointed (m i) k : ℝ) / ℓ i) (align i s))
      g atTop (Iic t))
    {threshold : ℝ} (hb : 0 ≤ threshold)
    (hcut : Tendsto (fun i => (cutoff i : ℝ) / ℓ i) atTop (𝓝 threshold))
    (hvalue : threshold < g t) (hdrop : threshold < drop g t) (hgap : g t ≠ drop g t) :
    ∀ᶠ i in atTop, TaggedSplitReadoutAt A (fun b => (m i).pt ∈ fillingVertices b)
      (⌈a i * align i t⌉₊ - 1) (cutoff i) (decide (g t < drop g t)) := by
  let F (i : ℕ) := finite_hasFiniteApproximants (m i).map
  refine eventually_taggedSplitReadoutAt_of_aligned_mesh F ha hℓ hℓInf
    ?_ hg ht hu hb hcut hvalue hdrop hgap
  intro i k hp
  have hpos : 0 < A.perimPointed (m i) (k+1) := by
    have hh := (div_pos_iff.mp hp).resolve_right (fun h => (Nat.cast_nonneg (ℓ i) : (0 : ℝ) ≤ ℓ i).not_gt h.2)
    exact_mod_cast hh.1
  obtain ⟨j,T,d,hpre,hpost,hd,hnext⟩ := exists_pointed_tagged_trace_at_peel hA (m i) hpos
  refine ⟨j,T,d,hpre,hd,hnext,?_,?_⟩
  · rw [← perimPointed_eq_of_tagged_trace (F i) T (Nat.le_succ j),hpre]
  · rw [← perimPointed_eq_of_tagged_trace (F i) T le_rfl,hpost]

/-- A live pointed hit uses the same activation height on the
watch clock and the ambient layer clock. -/
theorem activationLevel_pointed_eq_of_trace {u : PMap} (hu : HasFiniteApproximants u.map)
    {j : ℕ} (T : FrontierMark layerAlgorithm u.map (fun b => u.pt ∈ fillingVertices b) (j + 1))
    {d : u.map.Dart} (hd : layerAlgorithm.next u.map (layerAlgorithm.explore u.map j) = some d)
    (hmem : d ∈ T.hole j) (rate : ℝ≥0) :
    activationLevel rate
      (layerWatchHeight u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt)) (T.peels j + 1) =
      ((boundarySideHeight u.map d + 1 : ℕ) : ℝ≥0) / rate := by
  let pick := EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt
  obtain ⟨r, hr, hseq, hfirst⟩ := T.distSeq_at (Nat.le_succ j)
  obtain ⟨s, _, hpost, _⟩ := T.distSeq_at (le_rfl : j + 1 ≤ j + 1)
  have he : T.peels (j + 1) = T.peels j + 1 := by rw [FrontierMark.peels, ite_eq_left ⟨d, hmem, hd⟩]
  change layerAlgorithm.distSeq u.map pick (T.peels j) = (r, some (T.hole j)) at hseq
  change layerAlgorithm.distSeq u.map pick (T.peels (j + 1)) = (s, some (T.hole (j + 1))) at hpost
  have hstep := distSeq_succ_of_first layerAlgorithm u.map pick hseq hr hd hmem hfirst
  rw [he, hstep] at hpost
  let W : WatchedPeel layerAlgorithm u.map pick (T.peels j) :=
    ⟨r, j, T.hole j, d, T.hole (j + 1), hseq, hr, hd, hmem, hfirst, (Prod.mk.inj hpost).2⟩
  have hheight : boundarySideHeight u.map d = layerWatchHeight u.map pick (T.peels j) :=
    watchedPeel_height_eq hu (fun _ _ h => List.mem_of_find?_eq_some h) W
  have hpos : T.peels j + 1 ≠ 0 := Nat.succ_ne_zero _
  simp only [activationLevel, hpos, ite_false, Nat.add_sub_cancel, ← hheight, pick]

/-- The first qualifying split of the coupled pointed mesh is an
actual split of the root address. Its tagged child uses the bit
selected from the two limiting masses. -/
theorem eventually_pointed_retainedRoot_split_at_first_mesh
    {m : ℕ → PMap} [∀ n, Finite (m n).map.Dart] {cutoff ℓ : ℕ → ℕ}
    {a : ℕ → ℝ≥0} (ha : ∀ᶠ n in atTop, 0 < a n) (hℓ : ∀ n, 0 < ℓ n)
    (hℓInf : Tendsto ℓ atTop atTop) {g : Path} (hg : IsCadlag g)
    {align : ℕ → ℝ≥0 ≃o ℝ≥0} {t : ℝ≥0} (ht : 0 < t)
    (hu : TendstoUniformlyOn
      (fun n s => meshPath (a n) (fun k => (layerAlgorithm.perimPointed (m n) k : ℝ) / ℓ n) (align n s))
      g atTop (Iic t))
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g)
    (hcut : Tendsto (fun n => (cutoff n : ℝ) / ℓ n) atTop (𝓝 b))
    (hs : WatchRetainedSplit b b g t) (hfirst : ∀ s < t, ¬ WatchRetainedSplit b b g s)
    (hgap : g t ≠ drop g t) :
    ∀ᶠ n in atTop, ∃ (j : ℕ)
      (T : FrontierMark layerAlgorithm (m n).map (fun c => (m n).pt ∈ fillingVertices c) (j + 1))
      (d : (m n).map.Dart) (s₀ s₁ : ℕ),
      layerAlgorithm.next (m n).map (layerAlgorithm.explore (m n).map j) = some d ∧
      (∀ rate, activationLevel rate (layerWatchHeight (m n).map
        (EdgePeelingAlgorithm.pickPointed (m n).map.toRootedMap (m n).pt)) (T.peels j + 1) =
        ((boundarySideHeight (m n).map d + 1 : ℕ) : ℝ≥0) / rate) ∧
      T.peels j = ⌈a n * align n t⌉₊ - 1 ∧
      retainedRootAtPeel layerAlgorithm (m n).map (cutoff n) j = some (T.hole j) ∧
      RetainedSplitSlot layerAlgorithm (cutoff n) [] false (m n).map (j + 1) s₀ ∧
      RetainedSplitSlot layerAlgorithm (cutoff n) [] true (m n).map (j + 1) s₁ ∧
      s₀ ≠ s₁ ∧
      (T.hole (j + 1), some [decide (g t < drop g t)]) ∈
        retainedAddresses layerAlgorithm (m n).map (cutoff n) (j + 1) := by
  let v (n : ℕ) (i : ℕ) := (layerAlgorithm.perimPointed (m n) i : ℝ) / ℓ n
  let d (n : ℕ) := ((cutoff n : ℝ) + 1) / ℓ n
  have hd : Tendsto d atTop (𝓝 b) := by
    have H := hcut.add (tendsto_one_div_atTop_nhds_zero_nat.comp hℓInf)
    simpa only [d, add_div, add_zero, Function.comp_def] using H
  have hmatch := eventually_aligned_first_watchRetainedSplit
    (f := fun n => meshPath (a n) (v n))
    (fun n => K4Clocks.isCadlag_natFloorPath (a n : ℝ) (a n).2 (v n))
    hg hu hb hreg hs hfirst hd hcut
  have htag := eventually_pointed_taggedSplitReadoutAt_of_aligned_mesh layerAlgorithm_exhaustive
    ha hℓ hℓInf hg ht hu hb.le hcut (hs.2 t le_rfl) hs.1 hgap
  filter_upwards [ha, hmatch, htag, hd.eventually (Ioi_mem_nhds hb)] with n han hmatch htag hdn
  obtain ⟨j, T, e, c₀, c₁, hi, he, hnext, hc, h₀, h₁, hbit⟩ := htag
  obtain ⟨hkeep, hdrop, _⟩ := first_mesh_retainedSplit_prefix han hdn hmatch.1 hmatch.2
  have hℓR : 0 < (ℓ n : ℝ) := Nat.cast_pos.mpr (hℓ n)
  have hroot := retainedRootAtPeel_eq_pointed_of_mesh_prefix
    (finite_hasFiniteApproximants (m n).map) T (Nat.le_succ j) (cutoff := cutoff n)
  have hkeep' (i : ℕ) (hi' : i ≤ T.peels j) : cutoff n < layerAlgorithm.perimPointed (m n) i := by
    rw [hi] at hi'
    have h := hkeep i (hi'.trans (Nat.le_succ _))
    exact_mod_cast ((div_lt_div_iff_of_pos_right hℓR).mp h)
  have hdrop' (i : ℕ) (hi' : i < T.peels j) :
      layerAlgorithm.perimPointed (m n) i ≤ layerAlgorithm.perimPointed (m n) (i + 1) + cutoff n + 1 := by
    rw [hi] at hi'
    have h := hdrop i hi'
    change (layerAlgorithm.perimPointed (m n) i : ℝ) / ℓ n -
      (layerAlgorithm.perimPointed (m n) (i + 1) : ℝ) / ℓ n ≤ ((cutoff n : ℝ) + 1) / ℓ n at h
    rw [← sub_div, div_le_div_iff_of_pos_right hℓR, sub_le_iff_le_add] at h
    exact_mod_cast (show (layerAlgorithm.perimPointed (m n) i : ℝ) ≤
      (layerAlgorithm.perimPointed (m n) (i + 1) : ℝ) + cutoff n + 1 by linarith)
  have hr := hroot hkeep' hdrop'
  have haddr := (mem_retainedAddresses_root_iff layerAlgorithm (m n).map (cutoff n) j _).mpr hr
  obtain ⟨s₀, s₁, hs₀, hs₁, hne⟩ := exists_retainedSplitSlot_of_two_daughters hnext he haddr hc h₀ h₁
  exact ⟨j, T, e, s₀, s₁, hnext,
    activationLevel_pointed_eq_of_trace (finite_hasFiniteApproximants (m n).map) T hnext he,
    hi, hr, hs₀, hs₁, hne, hbit [] haddr⟩

end GrowthFragmentationMartingales.T68W
