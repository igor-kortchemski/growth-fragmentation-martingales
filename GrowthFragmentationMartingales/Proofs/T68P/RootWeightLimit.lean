/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.HaltedProjection
public import GrowthFragmentationMartingales.Proofs.C67.FiniteHorizon
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryStopCases

/-!
Use jump alignment on the ordinary layer watch to select finitely
many lattice drops before the first retained split. Their frozen
siblings are simultaneously present on the cutoff frontier.
Regular variation converts their predicted volumes to lower-root
jump powers on the ordinary coupling.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68P

open T68 T68R C67 K4InverseSampling

/-- On a compact interval strictly before the first retained split
or cutoff hit, the ordinary moving-cutoff coupling eventually has
one retained branch throughout the corresponding peeling mesh. -/
theorem eventually_single_retained_mesh_prefix
    {u : ℕ → ℕ → ℕ} {p K : ℕ → ℕ} (hpos : ∀ n, 0 < p n) (hp : Tendsto p atTop atTop)
    {a : ℕ → ℝ≥0} (ha : ∀ n, 0 < a n) {g : Path} (hg : IsCadlag g)
    (h : J1Tendsto (fun n => meshPath (a n) (fun i => (u n i : ℝ) / p n)) g)
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g)
    (hK : Tendsto (fun n => (K n : ℝ) / p n) atTop (𝓝 b))
    {T T' : ℝ≥0} (hTT : T < T') (hT : (T' : ℝ≥0∞) < watchRetainedStop b b g) :
    ∀ᶠ n in atTop,
      (∀ i ≤ ⌊a n * T⌋₊, K n < u n i) ∧
      (∀ i < ⌊a n * T⌋₊, u n i ≤ u n (i + 1) + K n + 1) := by
  let F (n : ℕ) := meshPath (a n) (fun i => (u n i : ℝ) / p n)
  let d (n : ℕ) := ((K n : ℝ) + 1) / p n
  let v (n : ℕ) := (K n : ℝ) / p n
  have hd : Tendsto d atTop (𝓝 b) := by
    have hsmall : Tendsto (fun n => (1 : ℝ) / p n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hp)
    simpa only [d, add_div, add_zero] using hK.add hsmall
  have hcad (n : ℕ) : IsCadlag (F n) :=
    K4Clocks.isCadlag_natFloorPath (a n : ℝ) (a n).2 (fun i => (u n i : ℝ) / p n)
  obtain ⟨clock, hc, hlim⟩ := h
  have hno := (lt_watchRetainedStop_iff hg hb T').mp hT
  obtain ⟨η, hη, hgap⟩ := prefix_gap_before_watchFreezeTime hg hreg.1
    (hT.trans_le (min_le_left _ _))
  have hnear := Metric.tendstoUniformlyOn_iff.mp (hlim T') (η / 2) (half_pos hη)
  have hcl := (hc.tendsto_at T').eventually_const_lt hTT
  filter_upwards [hnear, hcl, hK.eventually_lt_const (lt_add_of_pos_right _ (half_pos hη)),
    eventually_aligned_no_retainedSplit_on_compact hcad hg (hlim T') hb hreg hd hK hno.2]
    with n hn hcT hKn hsplit
  have hval (s : ℝ≥0) (hs : s ≤ T) : v n < F n s := by
    have hpre : (clock n).symm s ≤ T' := (clock n).symm_apply_le.mpr (hs.trans hcT.le)
    have he := hn ((clock n).symm s) hpre
    have hg' := hgap _ hpre
    rw [OrderIso.apply_symm_apply, Real.dist_eq, abs_lt] at he
    change (K n : ℝ) / p n < F n s
    linarith
  have hp' : (0 : ℝ) < p n := Nat.cast_pos.mpr (hpos n)
  refine ⟨fun i hi => ?_, fun i hi => le_of_not_gt fun hbig => ?_⟩
  · exact_mod_cast (div_lt_div_iff_of_pos_right hp').mp ((mesh_prefix_iff (ha n)).mp hval i hi)
  · let r : ℝ≥0 := (i + 1 : ℕ) / a n
    have hr : r ≤ T :=
      (div_le_iff₀ (ha n)).mpr (by rw [mul_comm]; exact (Nat.le_floor_iff zero_le).mp hi)
    have hrpos : 0 < r := div_pos (by positivity) (ha n)
    have hgrid : a n * r = (i + 1 : ℕ) := mul_div_cancel₀ _ (ha n).ne'
    apply hsplit r (hr.trans hcT.le)
    refine ⟨?_, fun s hs => hval s (hs.trans hr)⟩
    change d n < drop (meshPath (a n) (fun i => (u n i : ℝ) / p n)) r
    rw [drop, leftLim_meshPath (ha n) hrpos, meshPath, hgrid, Nat.ceil_natCast,
      Nat.floor_natCast, Nat.add_sub_cancel, ← sub_div]
    apply (div_lt_div_iff_of_pos_right hp').mpr
    have H : (u n (i + 1) : ℝ) + K n + 1 < u n i := by exact_mod_cast hbig
    linarith

/-- Finite families of macroscopic live jumps identify distinct own
peel indices on the ordinary mesh. Their discarded half-perimeters
converge in the parent mass units. -/
theorem exists_aligned_liveLayerDropSizes
    {θ : ℝ} {p : ℕ → ℕ} (hpos : ∀ n, 0 < p n) (hp : Tendsto p atTop atTop)
    (m : ℕ → BMap) {T : ℝ≥0}
    (f : ℕ → Path) (hf : ∀ n, f n = fun s : ℝ≥0 =>
      (layerAlgorithm.perimLargest (m n) ⌊(p n : ℝ) ^ θ * (s : ℝ)⌋₊ : ℝ) / p n)
    (hcad : ∀ n, IsCadlag (f n)) {g : Path} (hg : IsCadlag g)
    (h : J1Tendsto f g)
    {I : Type*} [Fintype I] {t : I → ℝ≥0} (hti : Function.Injective t)
    (ht : ∀ j, t j < T) (hdrop : ∀ j, 0 < negJump g (t j)) :
    ∃ d : ℕ → I → ℕ,
      (∀ j, Tendsto (fun n => (d n j : ℝ) / p n) atTop (𝓝 (negJump g (t j)))) ∧
      ∀ᶠ n in atTop, ∃ i : I ↪ ℕ, ∀ j,
        i j < ⌊(p n : ℝ) ^ θ * (T : ℝ)⌋₊ ∧
        layerAlgorithm.perimLargest (m n) (i j + 1) + 1 < layerAlgorithm.perimLargest (m n) (i j) ∧
        d n j = layerAlgorithm.perimLargest (m n) (i j) -
          layerAlgorithm.perimLargest (m n) (i j + 1) - 1 := by
  classical
  obtain ⟨clock, hc⟩ := exists_align_live_drops hcad hg h
  let J (n : ℕ) (j : I) := negJump (f n) (clock n (t j))
  let N (n : ℕ) := ⌊(p n : ℝ) ^ θ * (T : ℝ)⌋₊
  let P (n i : ℕ) := layerAlgorithm.perimLargest (m n) i
  have hpR : Tendsto (fun n => (p n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hp
  have hsmall : Tendsto (fun n => (1 : ℝ) / p n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hpR
  have hgap (j : I) : Tendsto (fun n => J n j - 1 / (p n : ℝ)) atTop
      (𝓝 (negJump g (t j))) := by
    simpa only [sub_zero] using (hc (t j) (hdrop j)).2.sub hsmall
  let E (n : ℕ) : Prop := ∃ i : I ↪ ℕ, ∀ j,
    i j < N n ∧ P n (i j + 1) + 1 < P n (i j) ∧
    J n j - 1 / (p n : ℝ) = ((P n (i j) - P n (i j + 1) - 1 : ℕ) : ℝ) / p n
  have he : ∀ᶠ n in atTop, E n := by
    have hh : ∀ᶠ n in atTop, ∀ j : I, 0 < J n j - 1 / (p n : ℝ) ∧ clock n (t j) < T :=
      eventually_all.mpr fun j =>
        ((hgap j).eventually (Ioi_mem_nhds (hdrop j))).and
          ((hc (t j) (hdrop j)).1.eventually (Iio_mem_nhds (ht j)))
    filter_upwards [hh] with n hn
    have hp' : (0 : ℝ) < p n := Nat.cast_pos.mpr (hpos n)
    have hv : 0 < (p n : ℝ) ^ θ := Real.rpow_pos_of_pos hp' _
    have hex (j : I) : ∃ i : ℕ, (p n : ℝ) ^ θ * (clock n (t j) : ℝ) = (i : ℝ) + 1 ∧
        J n j = (P n i : ℝ) / p n - (P n (i + 1) : ℝ) / p n := by
      have hJ : 0 < J n j := (one_div_pos.mpr hp').trans (sub_pos.mp (hn j).1)
      change 0 < negJump (f n) (clock n (t j)) at hJ
      rw [hf n] at hJ
      obtain ⟨i, hi, _, hd⟩ := live_drop_on_grid (fun i => (P n i : ℝ) / p n) hv hJ
      exact ⟨i, hi, by simpa only [J, hf n, P] using hd⟩
    choose i hi hJ using hex
    have hinj : Function.Injective i := by
      intro a b hab
      apply hti
      apply (clock n).injective
      apply NNReal.coe_injective
      apply mul_left_cancel₀ hv.ne'
      rw [hi a, hi b, hab]
    have hbig (j : I) : P n (i j + 1) + 1 < P n (i j) := by
      have hlt : 1 / (p n : ℝ) < ((P n (i j) : ℝ) - P n (i j + 1)) / p n := by
        rw [sub_div, ← hJ j]
        exact sub_pos.mp (hn j).1
      have hdiff := (div_lt_div_iff_of_pos_right hp').mp hlt
      have hs : (P n (i j + 1) : ℝ) + 1 < P n (i j) := by linarith
      exact_mod_cast hs
    refine ⟨⟨i, hinj⟩, fun j => ⟨?_, hbig j, ?_⟩⟩
    · have hgrid : ⌊(p n : ℝ) ^ θ * (clock n (t j) : ℝ)⌋₊ = i j + 1 := by
        rw [hi, ← Nat.cast_one, ← Nat.cast_add, Nat.floor_natCast]
      change i j + 1 ≤ N n
      rw [← hgrid]
      exact Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hn j).2.le) hv.le)
    · have hs' := hbig j
      change J n j - 1 / (p n : ℝ) = ((P n (i j) - P n (i j + 1) - 1 : ℕ) : ℝ) / p n
      rw [hJ, Nat.cast_sub (by omega : 1 ≤ P n (i j) - P n (i j + 1)),
        Nat.cast_sub (by omega : P n (i j + 1) ≤ P n (i j)), Nat.cast_one, sub_div, sub_div]
  let d (n : ℕ) (j : I) :=
    if hn : E n then P n (Classical.choose hn j) - P n (Classical.choose hn j + 1) - 1 else 0
  have hd (j : I) : Tendsto (fun n => (d n j : ℝ) / p n) atTop (𝓝 (negJump g (t j))) := by
    refine (hgap j).congr' ?_
    filter_upwards [he] with n hn
    dsimp only [d]
    rw [dite_eq_left hn]
    exact (Classical.choose_spec hn j).2.2
  refine ⟨d, hd, he.mono fun n hn => ⟨Classical.choose hn, fun j => ?_⟩⟩
  have H := Classical.choose_spec hn j
  exact ⟨H.1, H.2.1, by simp only [d, dite_eq_left hn, P]⟩

/-- On any diverging sequence of perimeters, the outside volume
coefficient of a cutoff restart history
dominates the sum of any finite collection of live jumps strictly
inside the interval in which the root is the sole retained branch. -/
theorem sum_liveLayerJumpPowers_le_liminf_cutoff_outsideFillingDensity
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {p : ℕ → ℕ} (hpos : ∀ n, 0 < p n) (hp : Tendsto p atTop atTop)
    (m : ℕ → BMap) [∀ n, Finite (m n).Dart]
    (K M : ℕ → ℕ) {T : ℝ≥0}
    (f : ℕ → Path) (hf : ∀ n, f n = fun s : ℝ≥0 =>
      (layerAlgorithm.perimLargest (m n) ⌊(p n : ℝ) ^ θ * (s : ℝ)⌋₊ : ℝ) / p n)
    (hcad : ∀ n, IsCadlag (f n)) {g : Path} (hg : IsCadlag g)
    (h : J1Tendsto f g)
    (hM : ∀ᶠ n in atTop, ⌊(p n : ℝ) ^ θ * (T : ℝ)⌋₊ ≤ M n)
    (hstem : ∀ᶠ n in atTop,
      (∀ i ≤ ⌊(p n : ℝ) ^ θ * (T : ℝ)⌋₊, K n < layerAlgorithm.perimLargest (m n) i) ∧
      (∀ i < ⌊(p n : ℝ) ^ θ * (T : ℝ)⌋₊, layerAlgorithm.perimLargest (m n) i ≤
        layerAlgorithm.perimLargest (m n) (i + 1) + K n + 1))
    (S : ∀ n, Set (List (m n).Dart)) (hS : ∀ n c, c ∈ S n → K n < c.length / 2)
    {I : Type*} [Fintype I] {t : I → ℝ≥0} (hti : Function.Injective t)
    (ht : ∀ j, t j < T) (hdrop : ∀ j, 0 < negJump g (t j)) :
    (∑ j, ENNReal.ofReal (negJump g (t j) ^ (θ + 1 / 2))) ≤
      liminf (fun n => outsideFillingDensity q γ (p n)
        ((cutoffLayerAlgorithm (K n)).explore (m n) (M n)) (S n)) atTop := by
  obtain ⟨d, hd, he⟩ := exists_aligned_liveLayerDropSizes hpos hp m f hf hcad hg h hti ht hdrop
  have hsum : Tendsto (fun n => ∑ j, ENNReal.ofReal (fDown q γ (d n j) / fDown q γ (p n)))
      atTop (𝓝 (∑ j, ENNReal.ofReal (negJump g (t j) ^ (θ + 1 / 2)))) :=
    tendsto_finsetSum _ fun j _ =>
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_fDown_ratio hq hp (hdrop j) (hd j))
  rw [← hsum.liminf_eq]
  refine liminf_le_liminf ?_ (hu := isCobounded_ge_of_top) (hv := isBounded_ge_of_bot)
  filter_upwards [he, hM, hstem] with n ⟨i, hi⟩ hMn hs
  simp_rw [fun j => (hi j).2.2]
  exact sum_rootDropWeights_le_cutoff_outsideFillingDensity hq (hpos n)
    hs.1 hs.2 i (fun j => (hi j).1)
    (fun j => (hi j).1.trans_le hMn) (fun j => (hi j).2.1) (S n) (hS n)

/-- The volume projection carrying the entire binary readout still
dominates all finite collections of the initial small discarded
siblings on the ordinary raw-watch coupling. -/
theorem sum_liveLayerJumpPowers_le_liminf_cutoffHaltAreaDensity
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {p : ℕ → ℕ} (hpos : ∀ n, 0 < p n) (hp : Tendsto p atTop atTop)
    (m : ℕ → BMap) [∀ n, Finite (m n).Dart]
    (K : ℕ → ℕ) {T : ℝ≥0}
    (f : ℕ → Path) (hf : ∀ n, f n = fun s : ℝ≥0 =>
      (layerAlgorithm.perimLargest (m n) ⌊(p n : ℝ) ^ θ * (s : ℝ)⌋₊ : ℝ) / p n)
    (hcad : ∀ n, IsCadlag (f n)) {g : Path} (hg : IsCadlag g)
    (h : J1Tendsto f g)
    (hstem : ∀ᶠ n in atTop,
      (∀ i ≤ ⌊(p n : ℝ) ^ θ * (T : ℝ)⌋₊, K n < layerAlgorithm.perimLargest (m n) i) ∧
      (∀ i < ⌊(p n : ℝ) ^ θ * (T : ℝ)⌋₊, layerAlgorithm.perimLargest (m n) i ≤
        layerAlgorithm.perimLargest (m n) (i + 1) + K n + 1))
    {I : Type*} [Fintype I] {t : I → ℝ≥0} (hti : Function.Injective t)
    (ht : ∀ j, t j < T) (hdrop : ∀ j, 0 < negJump g (t j)) :
    (∑ j, ENNReal.ofReal (negJump g (t j) ^ (θ + 1 / 2))) ≤
      liminf (fun n => cutoffHaltAreaDensity q γ (p n) (K n) (m n)) atTop := by
  have hh (n : ℕ) : ∃ j, FirstHalt (cutoffLayerAlgorithm (K n)) (m n) j := by
    obtain ⟨i, hi, _⟩ := cutoffLayerAlgorithm_stops (m n) (K n)
    have hex : ∃ j, (cutoffLayerAlgorithm (K n)).next (m n)
        ((cutoffLayerAlgorithm (K n)).explore (m n) j) = none := ⟨i, hi⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  choose j hj using hh
  let M (n : ℕ) := max (j n) ⌊(p n : ℝ) ^ θ * (T : ℝ)⌋₊
  have he : (fun n => cutoffHaltAreaDensity q γ (p n) (K n) (m n)) =
      fun n => areaDensity q γ (p n) (cutoffLayerAlgorithm (K n)) (M n) (m n) :=
    funext fun n => cutoffHaltAreaDensity_eq_areaDensity_of_ge (hj n) (le_max_left _ _)
  rw [he]
  have H := sum_liveLayerJumpPowers_le_liminf_cutoff_outsideFillingDensity hq hpos hp m K M f hf hcad hg h
    (Eventually.of_forall fun _ => le_max_right _ _) hstem (fun _ => ∅)
    (fun _ _ h => (Set.notMem_empty _ h).elim) hti ht hdrop
  have he' : (fun n => outsideFillingDensity q γ (p n)
      ((cutoffLayerAlgorithm (K n)).explore (m n) (M n)) ∅) =
        fun n => areaDensity q γ (p n) (cutoffLayerAlgorithm (K n)) (M n) (m n) :=
    funext fun n => outsideFillingDensity_empty_eq_areaDensity hq (hpos n) _ _
  exact he' ▸ H

/-- Every jump strictly before the first retained split or freeze
contributes its lower-root power to the outside coefficient of
any later cutoff history with active restart slots. -/
theorem jumpPowerSum_le_liminf_cutoff_outsideFillingDensity_before_stop
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {p : ℕ → ℕ} (hpos : ∀ n, 0 < p n) (hp : Tendsto p atTop atTop)
    (m : ℕ → BMap) [∀ n, Finite (m n).Dart]
    (K M : ℕ → ℕ) {g : Path} (hg : IsCadlag g)
    (h : J1Tendsto (fun n => meshPath (Real.toNNReal ((p n : ℝ) ^ θ))
      (fun i => (layerAlgorithm.perimLargest (m n) i : ℝ) / p n)) g)
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g)
    (hK : Tendsto (fun n => (K n : ℝ) / p n) atTop (𝓝 b))
    {R T T' : ℝ≥0} (hRT : R < T) (hTT : T < T')
    (hT : (T' : ℝ≥0∞) < watchRetainedStop b b g)
    (hM : ∀ᶠ n in atTop, ⌊(p n : ℝ) ^ θ * (T : ℝ)⌋₊ ≤ M n)
    (S : ∀ n, Set (List (m n).Dart)) (hS : ∀ n c, c ∈ S n → K n < c.length / 2) :
    jumpPowerSum g (θ + 1 / 2) R ≤
      liminf (fun n => outsideFillingDensity q γ (p n)
        ((cutoffLayerAlgorithm (K n)).explore (m n) (M n)) (S n)) atTop := by
  classical
  let a (n : ℕ) := Real.toNNReal ((p n : ℝ) ^ θ)
  let f (n : ℕ) := meshPath (a n) (fun i => (layerAlgorithm.perimLargest (m n) i : ℝ) / p n)
  have hnonneg (n : ℕ) : 0 ≤ (p n : ℝ) ^ θ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hval (n : ℕ) : (a n : ℝ) = (p n : ℝ) ^ θ := Real.coe_toNNReal _ (hnonneg n)
  have hposA (n : ℕ) : 0 < a n :=
    Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hpos n)) _)
  have hcad (n : ℕ) : IsCadlag (f n) := by
    dsimp only [f]
    rw [meshPath_eq_natFloorPath]
    exact K4Clocks.isCadlag_natFloorPath (a n : ℝ) (a n).2 _
  have hmesh (n : ℕ) (s : ℝ≥0) : ⌊a n * s⌋₊ = ⌊(p n : ℝ) ^ θ * (s : ℝ)⌋₊ := by
    change ⌊((a n * s : ℝ≥0) : ℝ)⌋₊ = _
    rw [NNReal.coe_mul, hval]
  have hf (n : ℕ) : f n = fun s : ℝ≥0 =>
      (layerAlgorithm.perimLargest (m n) ⌊(p n : ℝ) ^ θ * (s : ℝ)⌋₊ : ℝ) / p n := by
    funext s
    change (layerAlgorithm.perimLargest (m n) ⌊a n * s⌋₊ : ℝ) / p n = _
    rw [hmesh]
  have hs := eventually_single_retained_mesh_prefix hpos hp hposA hg h hb hreg hK hTT hT
  have hs' : ∀ᶠ n in atTop,
      (∀ i ≤ ⌊(p n : ℝ) ^ θ * (T : ℝ)⌋₊, K n < layerAlgorithm.perimLargest (m n) i) ∧
      (∀ i < ⌊(p n : ℝ) ^ θ * (T : ℝ)⌋₊, layerAlgorithm.perimLargest (m n) i ≤
        layerAlgorithm.perimLargest (m n) (i + 1) + K n + 1) := by
    simpa only [hmesh] using hs
  unfold jumpPowerSum
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let v := s.filter (fun t : ℝ≥0 => 0 < t ∧ (t : ℝ≥0∞) ≤ R ∧ 0 < negJump g t)
  rw [← Finset.sum_filter, ← Finset.sum_coe_sort v]
  have hv (j : v) := (Finset.mem_filter.mp j.2).2
  exact sum_liveLayerJumpPowers_le_liminf_cutoff_outsideFillingDensity hq hpos hp m K M f hf hcad hg h
    hM hs' S hS (t := Subtype.val) Subtype.val_injective
    (fun j => (ENNReal.coe_le_coe.mp (hv j).2.1).trans_lt hRT) (fun j => (hv j).2.2)

end GrowthFragmentationMartingales.T68P
