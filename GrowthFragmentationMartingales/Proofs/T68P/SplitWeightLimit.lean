/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.RootWeightLimit
public import GrowthFragmentationMartingales.Proofs.T68P.CutoffSibling

/-!
Bound the pre-split map volume by its persistent discarded holes. The two retained slots carry the volume coefficients of the independent fillings.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68P

open T68 T68R C67 K4InverseSampling P63 Corollary19Node

@[expose] noncomputable def splitOrdinaryWeight {q : ℕ → NNReal} {γ : ℝ} (p : ℕ)
    {m : BMap} (e : WithHoles m.toRootedMap) (i j : Fin e.holes.length) : ℝ≥0∞ :=
  let D := ENNReal.ofReal (fDown q γ p)
  (internalVertices e : ℝ≥0∞) / D +
    ∑ k ∈ (Finset.univ.erase i).erase j, ENNReal.ofReal (fDown q γ (e.holes[k].length / 2)) / D

theorem sum_rootDropWeights_le_splitOrdinaryWeight {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {p : ℕ} (hp : 0 < p) {m : BMap} [Finite m.Dart]
    {K N M : ℕ}
    (hlarge : ∀ i ≤ N, K < layerAlgorithm.perimLargest m i)
    (hstep : ∀ i < N, layerAlgorithm.perimLargest m i ≤
      layerAlgorithm.perimLargest m (i + 1) + K + 1)
    {I : Type*} [Fintype I] (i : I ↪ ℕ) (hi : ∀ a, i a < N) (hM : ∀ a, i a + 1 ≤ M)
    (hdrop : ∀ a, layerAlgorithm.perimLargest m (i a + 1) + 1 < layerAlgorithm.perimLargest m (i a)) :
    let e := (cutoffLayerAlgorithm K).explore m M
    ∀ (i₀ i₁ : Fin e.holes.length),
    K < e.holes[i₀.val].length / 2 → K < e.holes[i₁.val].length / 2 →
    (∑ a, ENNReal.ofReal (fDown q γ (layerAlgorithm.perimLargest m (i a) -
        layerAlgorithm.perimLargest m (i a + 1) - 1) / fDown q γ p)) ≤
      splitOrdinaryWeight (q := q) (γ := γ) p e i₀ i₁ := by
  intro e i₀ i₁ h₀ h₁
  have hK : K < m.boundary.length / 2 := by
    simpa [EdgePeelingAlgorithm.perimLargest, EdgePeelingAlgorithm.distHalfPerim,
      EdgePeelingAlgorithm.distSeq] using hlarge 0 (Nat.zero_le _)
  have hwatch (j : ℕ) (hj : j < N) :=
    exists_watchedPeel_of_retained_perimeter_step (hlarge j hj.le) (hlarge (j + 1) hj) (hstep j hj)
  choose W hW hu using fun a => hwatch (i a) (hi a)
  choose b hb hne using fun a => exists_root_sibling_of_live_drop (W a) (hdrop a)
  have hs (a : I) : (b a).length / 2 ≤ K := le_of_not_gt (fun h => hne a (hu a _ (hb a) h))
  obtain ⟨hinj, hmem⟩ := cutoff_root_discards_injective hK hwatch i hi hM W b hb hs hne
  refine (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)).trans
    (sum_holeWeights_le_twoFillingOutsideWeight hq hp e i₀ i₁ ⟨b, hinj⟩ (fun a =>
      ⟨hmem a, fun he => ((show b a = _ from he) ▸ hs a).not_gt h₀,
        fun he => ((show b a = _ from he) ▸ hs a).not_gt h₁⟩))
  have he := root_sibling_halfPerimeter_eq_drop (W a) (hb a) (hne a)
  have he' : layerAlgorithm.perimLargest m (i a) - layerAlgorithm.perimLargest m (i a + 1) - 1 =
      (b a).length / 2 := by omega
  exact congrArg (fun n => ENNReal.ofReal (fDown q γ n / fDown q γ p)) he'

set_option maxHeartbeats 600000 in
theorem jumpPowers_le_liminf_splitOrdinaryWeight
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {p : ℕ → ℕ} (hpos : ∀ n, 0 < p n) (hp : Tendsto p atTop atTop)
    (m : ℕ → BMap) [∀ n, Finite (m n).Dart]
    (K M : ℕ → ℕ) {g : Path} (hg : IsCadlag g)
    (h : J1Tendsto (fun n => meshPath (Real.toNNReal ((p n : ℝ) ^ θ))
      (fun i => (layerAlgorithm.perimLargest (m n) i : ℝ) / p n)) g)
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g)
    (hK : Tendsto (fun n => (K n : ℝ) / p n) atTop (𝓝 b))
    {s : ℝ≥0} (hs : 0 < s) (hstop : (s : ℝ≥0∞) ≤ watchRetainedStop b b g)
    (hafter : ∀ T < s, ∀ᶠ n in atTop, ⌊(p n : ℝ) ^ θ * (T : ℝ)⌋₊ ≤ M n) :
    let e := fun n => (cutoffLayerAlgorithm (K n)).explore (m n) (M n)
    ∀ (i₀ i₁ : ∀ n, Fin (e n).holes.length),
    (∀ᶠ n in atTop, K n < (e n).holes[(i₀ n).val].length / 2 ∧
        K n < (e n).holes[(i₁ n).val].length / 2) →
    (∑' t : {t : ℝ≥0 // t < s ∧ 0 < negJump g t},
        ENNReal.ofReal (negJump g t ^ (θ + 1 / 2))) ≤
      liminf (fun n => splitOrdinaryWeight (q := q) (γ := γ) (p n) (e n) (i₀ n) (i₁ n)) atTop := by
  intro e i₀ i₁ hsel
  let a (n : ℕ) := Real.toNNReal ((p n : ℝ) ^ θ)
  let P (n i : ℕ) := layerAlgorithm.perimLargest (m n) i
  let u (n i : ℕ) : ℝ := (P n i : ℝ) / p n
  let f (n : ℕ) := meshPath (a n) (u n)
  have hscale (n : ℕ) : 0 < (p n : ℝ) ^ θ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hpos n)) _
  have ha (n : ℕ) : 0 < a n := Real.toNNReal_pos.mpr (hscale n)
  have haR (n : ℕ) : (a n : ℝ) = (p n : ℝ) ^ θ := Real.coe_toNNReal _ (hscale n).le
  have hcad (n : ℕ) : IsCadlag (f n) := K4Clocks.isCadlag_natFloorPath (a n : ℝ) (a n).2 (u n)
  have hf (n : ℕ) : f n = fun s : ℝ≥0 =>
      (layerAlgorithm.perimLargest (m n) ⌊(p n : ℝ) ^ θ * (s : ℝ)⌋₊ : ℝ) / p n := by
    funext s
    rw [← haR, ← NNReal.coe_mul]
    rfl
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let t (j : S) : ℝ≥0 := j.val.val
  have hti : Function.Injective t := fun _ _ he => Subtype.ext (Subtype.ext he)
  have hmax : S.sup (fun u => u.val) < s := Finset.sup_lt_iff hs |>.mpr
    (fun j _ => j.property.1)
  obtain ⟨T, hST, hTs⟩ := exists_between hmax
  obtain ⟨T', hTT', hT's⟩ := exists_between hTs
  have hjT (j : S) : t j < T := (Finset.le_sup (f := fun u => u.val) j.property).trans_lt hST
  have hdrop (j : S) : 0 < negJump g (t j) := j.val.property.2
  obtain ⟨d, hds, hidx⟩ := exists_aligned_liveLayerDropSizes hpos hp m f hf hcad hg h hti hjT hdrop
  have hstem := eventually_single_retained_mesh_prefix hpos hp ha hg h hb hreg hK hTT'
    ((ENNReal.coe_lt_coe.mpr hT's).trans_le hstop)
  have hsum : Tendsto (fun n => ∑ j : S, ENNReal.ofReal (fDown q γ (d n j) / fDown q γ (p n)))
      atTop (𝓝 (∑ j : S, ENNReal.ofReal (negJump g (t j) ^ (θ + 1 / 2)))) :=
    tendsto_finsetSum _ fun j _ =>
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_fDown_ratio hq hp (hdrop j) (hds j))
  rw [← Finset.sum_coe_sort S, ← hsum.liminf_eq]
  refine liminf_le_liminf ?_ (hu := isCobounded_ge_of_top) (hv := isBounded_ge_of_bot)
  filter_upwards [hidx, hstem, hafter T hTs, hsel] with n ⟨i, hi⟩ hstemn hT hseln
  have he : ⌊a n * T⌋₊ = ⌊(p n : ℝ) ^ θ * (T : ℝ)⌋₊ := by
    rw [← haR, ← NNReal.coe_mul]
    rfl
  rw [he] at hstemn
  simp_rw [fun j => (hi j).2.2]
  exact sum_rootDropWeights_le_splitOrdinaryWeight hq (hpos n) hstemn.1 hstemn.2 i
    (fun j => (hi j).1) (fun j => (Nat.succ_le_of_lt (hi j).1).trans hT)
    (fun j => (hi j).2.1) (i₀ n) (i₁ n) hseln.1 hseln.2

/-- Each own peel in a single-retained prefix is counted by the cutoff replay.
A coded sibling frontier is after this entire prefix. -/
theorem singleRetained_prefix_le_cutoffSiblingStop
    {m : BMap} [Finite m.Dart] {K N M j : ℕ}
    (hlarge : ∀ i ≤ N, K < layerAlgorithm.perimLargest m i)
    (hstep : ∀ i < N, layerAlgorithm.perimLargest m i ≤
      layerAlgorithm.perimLargest m (i + 1) + K + 1)
    (hC : CutoffSiblingStop K [] m M j) : N ≤ M := by
  let G := layerAlgorithm
  let C := cutoffLayerAlgorithm K
  let S := G.distSeq m EdgePeelingAlgorithm.pickLargest
  have hroot (i : ℕ) (hi : i ≤ N) :
      retainedRootAtPeel G m K (S i).1 = (S i).2 := by
    have H := retainedRootAtPeel_at_largest_index G layerAlgorithm_exhaustive K i (m := m)
    have hgood : (∀ j ≤ i, K < G.perimLargest m j) ∧
        ∀ j < i, (G.perimLargest m j : ℝ) - G.perimLargest m (j + 1) ≤ K + 1 := by
      refine ⟨fun j hj => hlarge j (hj.trans hi), fun j hj => ?_⟩
      have hh : (G.perimLargest m j : ℝ) ≤
          (G.perimLargest m (j + 1) : ℝ) + K + 1 := by exact_mod_cast hstep j (hj.trans_le hi)
      linarith
    exact H.trans (ite_eq_left hgood)
  have hc : ∀ i ≤ N, i ≤ cutoffReplayTime m K (S i).1 := by
    intro i hi
    induction i with
    | zero => exact Nat.zero_le _
    | succ i IH =>
      obtain ⟨W, _, _⟩ := exists_watchedPeel_of_retained_perimeter_step
        (hlarge i (Nat.le_of_succ_le hi)) (hlarge (i + 1) hi) (hstep i (Nat.lt_of_succ_le hi))
      have hw : S i = (W.start, some W.cycle) := W.start_eq
      have hr := hroot i (Nat.le_of_succ_le hi)
      rw [hw] at hr
      have hrw := retainedRootAtPeel_eq_of_no_own_peels W.start_le hr W.first
      have H := (mem_retainedAddresses_root_iff G m K W.time W.cycle).mpr hrw
      have hactive : ∃ z ∈ activeLabels G m K W.time, W.dart ∈ z.1 :=
        ⟨(W.cycle, some []), List.mem_filter.mpr ⟨H, rfl⟩, W.dart_mem⟩
      have he := (cutoff_next_at_replay W.next_eq hactive).2
      have hS : S (i + 1) = (W.time + 1, some W.daughter) := W.succ_eq
      have hI := IH (Nat.le_of_succ_le hi)
      rw [hw] at hI
      rw [hS, he]
      exact Nat.succ_le_succ (hI.trans (monotone_cutoffReplayTime m K W.start_le))
  have hr := hroot N le_rfl
  have hsome : ∃ cy, (S N).2 = some cy := by
    apply Option.ne_none_iff_exists'.mp
    intro hn
    have H := hlarge N le_rfl
    change K < (((S N).2.map List.length).getD 0) / 2 at H
    simp [hn] at H
  obtain ⟨cy, hcy⟩ := hsome
  rw [hcy] at hr
  have hcRoot := (mem_retainedAddresses_cutoffReplayTime_iff K (S N).1).mpr
    ((mem_retainedAddresses_root_iff G m K (S N).1 cy).mpr hr)
  obtain ⟨_, _, H, _⟩ := exists_fullSplit_of_cutoffSibling hC
  obtain ⟨i, hi, _⟩ := H false
  have hM : cutoffReplayTime m K (S N).1 < M := by
    by_contra! hle
    exact (not_mem_retainedAddress_after_extension C m K hle List.nil_prefix
      (by simp : ([] : List Bool) ≠ [] ++ [false]) hi cy) hcRoot
  exact (hc N le_rfl).trans hM.le

set_option maxHeartbeats 600000 in
theorem jumpPowers_le_liminf_codedSplitOrdinaryWeight
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {p : ℕ → ℕ} (hpos : ∀ n, 0 < p n) (hp : Tendsto p atTop atTop)
    (m : ℕ → BMap) [∀ n, Finite (m n).Dart]
    (K M : ℕ → ℕ) {g : Path} (hg : IsCadlag g)
    (h : J1Tendsto (fun n => meshPath (Real.toNNReal ((p n : ℝ) ^ θ))
      (fun i => (layerAlgorithm.perimLargest (m n) i : ℝ) / p n)) g)
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g)
    (hK : Tendsto (fun n => (K n : ℝ) / p n) atTop (𝓝 b))
    {s : ℝ≥0} (hs : 0 < s) (hstop : (s : ℝ≥0∞) ≤ watchRetainedStop b b g)
    (heightWeight : ℕ → ℝ≥0∞)
    (hsel : ∀ᶠ n in atTop,
      let e := (cutoffLayerAlgorithm (K n)).explore (m n) (M n)
      ∃ (j : ℕ) (i₀ i₁ : Fin e.holes.length), CutoffSiblingStop (K n) [] (m n) (M n) j ∧
        K n < e.holes[i₀.val].length / 2 ∧ K n < e.holes[i₁.val].length / 2 ∧
        splitOrdinaryWeight (q := q) (γ := γ) (p n) e i₀ i₁ ≤ heightWeight n) :
    (∑' t : {t : ℝ≥0 // t < s ∧ 0 < negJump g t},
        ENNReal.ofReal (negJump g t ^ (θ + 1 / 2))) ≤ liminf heightWeight atTop := by
  let a (n : ℕ) := Real.toNNReal ((p n : ℝ) ^ θ)
  let P (n i : ℕ) := layerAlgorithm.perimLargest (m n) i
  let u (n i : ℕ) : ℝ := (P n i : ℝ) / p n
  let f (n : ℕ) := meshPath (a n) (u n)
  have hscale (n : ℕ) : 0 < (p n : ℝ) ^ θ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hpos n)) _
  have ha (n : ℕ) : 0 < a n := Real.toNNReal_pos.mpr (hscale n)
  have haR (n : ℕ) : (a n : ℝ) = (p n : ℝ) ^ θ := Real.coe_toNNReal _ (hscale n).le
  have hcad (n : ℕ) : IsCadlag (f n) := K4Clocks.isCadlag_natFloorPath (a n : ℝ) (a n).2 (u n)
  have hf (n : ℕ) : f n = fun s : ℝ≥0 =>
      (layerAlgorithm.perimLargest (m n) ⌊(p n : ℝ) ^ θ * (s : ℝ)⌋₊ : ℝ) / p n := by
    funext s
    rw [← haR, ← NNReal.coe_mul]
    rfl
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let t (j : S) : ℝ≥0 := j.val.val
  have hti : Function.Injective t := fun _ _ he => Subtype.ext (Subtype.ext he)
  have hmax : S.sup (fun u => u.val) < s := Finset.sup_lt_iff hs |>.mpr
    (fun j _ => j.property.1)
  obtain ⟨T, hST, hTs⟩ := exists_between hmax
  obtain ⟨T', hTT', hT's⟩ := exists_between hTs
  have hjT (j : S) : t j < T := (Finset.le_sup (f := fun u => u.val) j.property).trans_lt hST
  have hdrop (j : S) : 0 < negJump g (t j) := j.val.property.2
  obtain ⟨d, hds, hidx⟩ := exists_aligned_liveLayerDropSizes hpos hp m f hf hcad hg h hti hjT hdrop
  have hstem := eventually_single_retained_mesh_prefix hpos hp ha hg h hb hreg hK hTT'
    ((ENNReal.coe_lt_coe.mpr hT's).trans_le hstop)
  have hsum : Tendsto (fun n => ∑ j : S, ENNReal.ofReal (fDown q γ (d n j) / fDown q γ (p n)))
      atTop (𝓝 (∑ j : S, ENNReal.ofReal (negJump g (t j) ^ (θ + 1 / 2)))) :=
    tendsto_finsetSum _ fun j _ =>
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_fDown_ratio hq hp (hdrop j) (hds j))
  rw [← Finset.sum_coe_sort S, ← hsum.liminf_eq]
  refine liminf_le_liminf ?_ (hu := isCobounded_ge_of_top) (hv := isBounded_ge_of_bot)
  filter_upwards [hidx, hstem, hsel] with n ⟨i, hi⟩ hstemn ⟨j, i₀, i₁, hs, h₀, h₁, hweight⟩
  have he : ⌊a n * T⌋₊ = ⌊(p n : ℝ) ^ θ * (T : ℝ)⌋₊ := by
    rw [← haR, ← NNReal.coe_mul]
    rfl
  rw [he] at hstemn
  have hT := singleRetained_prefix_le_cutoffSiblingStop hstemn.1 hstemn.2 hs
  simp_rw [fun j => (hi j).2.2]
  exact (sum_rootDropWeights_le_splitOrdinaryWeight hq (hpos n) hstemn.1 hstemn.2 i
    (fun j => (hi j).1) (fun j => (Nat.succ_le_of_lt (hi j).1).trans hT)
    (fun j => (hi j).2.1) i₀ i₁ h₀ h₁).trans hweight


/-- The selected filling coefficient in the pointed cylinder law has the
lower-root power limit at any positive continuation mass. -/
theorem tendsto_selectedFillingWeight
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {p k : ℕ → ℕ} (hpos : ∀ n, 0 < p n) (hp : Tendsto p atTop atTop)
    {x : ℝ} (hx : 0 < x) (hk : Tendsto (fun n => (k n : ℝ) / p n) atTop (𝓝 x)) :
    Tendsto (fun n => ENNReal.ofReal (fDown q γ (k n)) / ENNReal.ofReal (fDown q γ (p n)))
      atTop (𝓝 (N20.birthWeight (θ + 1 / 2) x)) := by
  rw [N20.birthWeight, ite_eq_left hx]
  have h := (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_fDown_ratio hq hp hx hk)
  exact h.congr fun n => ENNReal.ofReal_div_of_pos (fDown_pos hq (hpos n))

/-- The lower limits on the three active coefficients also bound their
sum, which is the density of the stopped-parent observation. -/
theorem add_three_le_liminf_of_component_le
    {a b c : ℕ → ℝ≥0∞} {A B C : ℝ≥0∞}
    (hA : A ≤ liminf a atTop) (hB : B ≤ liminf b atTop)
    (hC : C ≤ liminf c atTop) :
    A + B + C ≤ liminf (fun n => a n + b n + c n) atTop := by
  have hadd (u v : ℕ → ℝ≥0∞) :
      liminf u atTop + liminf v atTop ≤ liminf (fun n => u n + v n) atTop := by
    simp only [liminf_eq_iSup_iInf_of_nat]
    rw [ENNReal.iSup_add_iSup_of_monotone
      (fun a b hab => iInf_le_iInf_of_subset fun _ hk => hab.trans hk)
      (fun a b hab => iInf_le_iInf_of_subset fun _ hk => hab.trans hk)]
    exact iSup_mono fun j => le_iInf₂ fun n hn =>
      add_le_add (iInf₂_le n hn) (iInf₂_le n hn)
  exact ((add_le_add (add_le_add hA hB) hC).trans
    (add_le_add (hadd a b) le_rfl)).trans (hadd _ c)

/-- The nonselected coefficient depends only on the stopped cutoff
history and its two designated indices. -/
theorem splitOrdinaryWeight_eq_of_historyIso
    {q : ℕ → NNReal} {γ : ℝ} (p : ℕ)
    {m u : BMap} {e : WithHoles m.toRootedMap} {e' : WithHoles u.toRootedMap}
    {f : m.Dart → u.Dart} (hf : IsIso f e e') (he : Valid e)
    (i j : Fin e.holes.length) (i' j' : Fin e'.holes.length)
    (hi : i'.val = i.val) (hj : j'.val = j.val) :
    splitOrdinaryWeight (q := q) (γ := γ) p e i j =
      splitOrdinaryWeight (q := q) (γ := γ) p e' i' j' := by
  have hlen : e.holes.length = e'.holes.length := by rw [hf.holes, List.length_map]
  let g := finCongr hlen
  have hg (k : Fin e.holes.length) : (g k).val = k.val := rfl
  have Gi : g i = i' := Fin.ext ((hg i).trans hi.symm)
  have Gj : g j = j' := Fin.ext ((hg j).trans hj.symm)
  have hhole (k : Fin e.holes.length) : e'.holes[(g k).val].length = e.holes[k.val].length := by
    have H := congrArg List.length (List.getElem_of_eq hf.holes (g k).isLt)
    simpa only [List.getElem_map, List.length_map, hg] using H
  unfold splitOrdinaryWeight
  dsimp only
  rw [P64.internalVertices_eq_of_isIso hf he]
  congr 1
  apply Finset.sum_bij (fun k _ => g k)
  · intro k hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
    exact ⟨fun h => hk.1 (g.injective (h.trans Gj.symm)),
      fun h => hk.2 (g.injective (h.trans Gi.symm))⟩
  · intro k _ l _ h
    exact g.injective h
  · intro y hy
    refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy ⊢
    exact ⟨fun h => hy.1 (((g.apply_symm_apply y).symm.trans (congrArg g h)).trans Gj),
      fun h => hy.2 (((g.apply_symm_apply y).symm.trans (congrArg g h)).trans Gi)⟩
  · intro k _
    simp only [Fin.getElem_fin, hhole]

end GrowthFragmentationMartingales.T68P
