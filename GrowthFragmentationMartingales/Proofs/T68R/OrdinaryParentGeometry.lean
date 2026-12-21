/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.ConditionalMapJoin

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open P63 K4InverseSampling T68 T68W

/-- A continuation certificate for a proper address entails a
retained split of the original watched root. -/
theorem SiblingContinuationReadout.exists_watchSplit
    {m : BMap} [Finite m.Dart] {K r ℓ : ℕ} {p : Bool → ℕ}
    (h : SiblingContinuationReadout K [] m r p)
    (hℓ : 0 < ℓ) {v : ℝ≥0} (hv : 0 < v) :
    ∃ t, WatchRetainedSplit (((K : ℝ) + 1) / ℓ) ((K : ℝ) / ℓ)
      (meshPath v (fun j => (layerAlgorithm.perimLargest m j : ℝ) / ℓ)) t := by
  obtain ⟨n, _, _, _, hslots⟩ := h
  obtain ⟨i, hi, _, _⟩ := hslots false
  obtain ⟨hlen, hm⟩ := retainedSlotAddress_spec hi
  let L := retainedAddresses layerAlgorithm m K n
  let z := L[i.val].1
  have H : (z, some [false]) ∈ L := by
    change (z, some [false]) ∈ retainedAddresses layerAlgorithm m K n
    change L[i.val].2 = some [false] at hm
    rw [← hm]
    exact List.getElem_mem hlen
  obtain ⟨k, _, hk⟩ := exists_watchRetainedSplit_of_retained_nonroot layerAlgorithm layerAlgorithm_exhaustive
    (List.cons_ne_nil false []) H hℓ hv
  exact ⟨_, hk⟩

/-- The good-window tolerance and compact perimeter range can be
chosen together from a countable list whenever both limiting sizes
strictly exceed the cutoff. -/
theorem exists_windowScale_for_two_masses
    {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) {x : Bool → ℝ} (hx : ∀ i, b < x i) :
    ∃ k : ℕ, let δ : ℝ := ((k : ℝ) + 1)⁻¹
      0 < δ ∧ δ < ε ∧ δ < b ∧ ∀ i, b + δ < x i ∧ x i < (k : ℝ) + 1 := by
  let δ (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  have hlim : Tendsto δ atTop (𝓝 0) := by
    have H : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    simpa only [δ, Function.comp_def, one_div, Nat.cast_add, Nat.cast_one] using
      (H.comp (tendsto_add_atTop_nat 1))
  have hmass (i : Bool) : ∀ᶠ n in atTop, b + δ n < x i ∧ x i < (n : ℝ) + 1 := by
    exact ((tendsto_const_nhds.add hlim).eventually_lt_const (by simpa only [add_zero] using hx i)).and
      (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (x i)).mono
        fun n hn => hn.trans (lt_add_one _))
  refine (show ∀ᶠ k in atTop, 0 < δ k ∧ δ k < ε ∧ δ k < b ∧
        ∀ i, b + δ k < x i ∧ x i < (k : ℝ) + 1 from ?_).exists
  filter_upwards [hlim.eventually_lt_const hε, hlim.eventually_lt_const hb, hmass false, hmass true] with n he hb hf ht
  exact ⟨by dsimp [δ]; positivity, he, hb, fun i => Bool.rec hf ht i⟩

/-- On a coupled sequence with no retained split in the limit, an
undershoot removes the certification and all proper map addresses. -/
theorem eventually_uncertified_of_no_split
    {m : ℕ → BMap} (hm : ∀ n, Finite (m n).Dart)
    {ℓ K : ℕ → ℕ} (hℓ : ∀ n, 0 < ℓ n) {v : ℕ → ℝ≥0} (hv : ∀ n, 0 < v n)
    {P : ℕ → Prop} {p : ℕ → Bool → ℕ}
    (hcode : ∀ n, P n → ∃ r, SiblingContinuationReadout (K n) [] (m n) r (p n))
    {g : Path} (hg : IsCadlag g) {align : ℕ → ℝ≥0 ≃o ℝ≥0} {T : ℝ≥0}
    (hmesh : TendstoUniformlyOn (fun n t => meshPath (v n)
      (fun j => (layerAlgorithm.perimLargest (m n) j : ℝ) / ℓ n) (align n t)) g atTop (Iic T))
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g)
    (hK : Tendsto (fun n => (K n : ℝ) / ℓ n) atTop (𝓝 b))
    (hK' : Tendsto (fun n => ((K n : ℝ) + 1) / ℓ n) atTop (𝓝 b))
    (hno : ∀ t ≤ T, ¬ WatchRetainedSplit b b g t) (hsmall : g T < b) :
    ∀ᶠ n in atTop, ¬ P n ∧ ∀ (θ : ℝ) t a, a ≠ [] → retainedLabelPathAt θ (K n) (ℓ n) (m n) t a = 0 := by
  let f (n : ℕ) := meshPath (v n) (fun j => (layerAlgorithm.perimLargest (m n) j : ℝ) / ℓ n)
  have hf (n : ℕ) : IsCadlag (f n) :=
    K4Clocks.isCadlag_natFloorPath _ (v n).2 (fun j => (layerAlgorithm.perimLargest (m n) j : ℝ) / ℓ n)
  filter_upwards [eventually_no_retainedSplit_of_aligned_undershoot hf hg (le_refl T)
    hmesh hb hreg hK' hK hno hsmall] with n hn
  let : Finite (m n).Dart := hm n
  exact ⟨fun h => let ⟨_, hr⟩ := hcode n h; let ⟨t, ht⟩ := hr.exists_watchSplit (hℓ n) (hv n); hn t ht,
    fun _ t _ ha => retainedLabelPathAt_eq_zero_off_root_of_no_watchRetainedSplit (hℓ n) (hv n) hn t ha⟩

/-- A matched split determines the two certified continuation masses,
the activation date, and the complete stopped root in parent units. -/
theorem tendsto_certified_parent_of_first_watchSplit
    {m : ℕ → BMap} (hm : ∀ n, Finite (m n).Dart)
    {ℓ K : ℕ → ℕ} (hℓ : ∀ n, 0 < ℓ n) (hℓInf : Tendsto ℓ atTop atTop)
    {θ : ℝ} (hθ : 1 < θ) {v : ℕ → ℝ≥0} (hv : ∀ n, 0 < v n) (hvInf : Tendsto v atTop atTop)
    {g : Path} (hg : IsCadlag g) {align : ℕ → ℝ≥0 ≃o ℝ≥0}
    (halign : TendstoUniformly (fun n t => align n t) id atTop)
    {ζ : ℝ≥0∞} {clock : ℝ≥0 → ℝ≥0} (hcc : ContinuousOn clock (beforeAbsorption ζ))
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g)
    (hK : Tendsto (fun n => (K n : ℝ) / ℓ n) atTop (𝓝 b))
    {s : ℝ≥0} (hs : 0 < s) (hζ : s ∈ beforeAbsorption ζ)
    (hsplit : WatchRetainedSplit b b g s) (hfirst : ∀ t < s, ¬ WatchRetainedSplit b b g t)
    {C : ℕ → Prop} {P : ℕ → StoppedRestartParent} {p : ℕ → Bool → ℕ}
    (hcert : ∀ n, (∃ i j, SiblingContinuationStop (K n) [] (m n) i j) → C n)
    (hphysical : ∀ n, C n → ∃ r : ℕ, (P n).1 = true ∧
        (P n).2.1 = Real.toNNReal ((r : ℝ) / (ℓ n : ℝ) ^ (θ - 1)) ∧
        (P n).2.2.1 = (fun i => (p n i : ℝ) / ℓ n) ∧
        SiblingContinuationReadout (K n) [] (m n) r (p n) ∧
        ∀ t, (P n).2.2.2 t = retainedLabelPathAt θ (K n) (ℓ n) (m n) t [])
    (hwin : ∀ k : ℕ, ∀ i : Bool, ∀ᶠ n in atTop, ∀ t j,
      RetainedSplitSlot layerAlgorithm (K n) [] i (m n) (t + 1) j →
      ((k : ℝ) + 1)⁻¹ * ℓ n ≤ daughterHalfPerim (m n) (t + 1) j 0 →
      (daughterHalfPerim (m n) (t + 1) j 0 : ℝ) ≤ ((k : ℝ) + 1) * ℓ n →
      ¬ DaughterWindowBad (m n) (t + 1) j (((k : ℝ) + 1)⁻¹ * ℓ n)) :
    let c (n : ℕ) := Real.toNNReal ((ℓ n : ℝ) ^ (θ - 1))
    let u (n j : ℕ) := (layerAlgorithm.perimLargest (m n) j : ℝ) / ℓ n
    let x (i : Bool) := if i then drop g s else g s
    (∀ T, TendstoUniformlyOn (fun n t => meshPath (v n) (u n) (align n t)) g atTop (Iic T)) →
    (∀ T ∈ beforeAbsorption ζ, TendstoUniformlyOn (fun n => meshPath (v n) (fun j =>
      (layerWatchHeight (m n) EdgePeelingAlgorithm.pickLargest j : ℝ≥0) / c n))
        clock atTop (Iic T)) →
    (∀ᶠ n in atTop, C n) ∧
      Tendsto (fun n => (P n).2.1) atTop (𝓝 (clock s)) ∧
      (∀ i, Tendsto (fun n => (p n i : ℝ) / ℓ n) atTop (𝓝 (x i))) ∧
      (∀ᶠ n in atTop, (P n).1 = true ∧
        (P n).2.2.1 = (fun i => (p n i : ℝ) / ℓ n) ∧
        (∀ t, (P n).2.2.2 t = retainedLabelPathAt θ (K n) (ℓ n) (m n) t []) ∧
        (∀ t < (P n).2.1, ((K n : ℝ) + 1) / ℓ n ≤ (P n).2.2.2 t) ∧
        (P n).2.2.2 (P n).2.1 = 0) := by
  intro c u x hu hclock
  let : ∀ n, Finite (m n).Dart := hm
  let height (n j : ℕ) := layerWatchHeight (m n) EdgePeelingAlgorithm.pickLargest j
  let L (n : ℕ) := ⌈v n * align n s⌉₊
  let V (n : ℕ) := meshPath (v n) (u n)
  have hc : Tendsto c atTop atTop :=
    Real.tendsto_toNNReal_atTop.comp ((tendsto_rpow_atTop (sub_pos.mpr hθ)).comp
      (tendsto_natCast_atTop_atTop.comp hℓInf))
  have hcost : Tendsto (fun n => (1 : ℝ) / ℓ n) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hℓInf
  have hK' : Tendsto (fun n => ((K n : ℝ) + 1) / ℓ n) atTop (𝓝 b) := by
    simpa only [add_div, add_zero] using hK.add hcost
  obtain ⟨hal, htime⟩ := tendsto_first_retainedSplit_drop_and_activation hvInf hc hg
    halign hu hclock hcc hb hreg hK' hK hs hζ hsplit hfirst
  obtain ⟨t, j₀, j₁, hslots, hmass⟩ := tendsto_ordinary_first_retainedSplit_slots
    (m := m) layerAlgorithm_exhaustive hℓ hℓInf hvInf hc hv hg halign hclock hcc
    hb hreg hK hs hζ hsplit hfirst hu
  let j (n : ℕ) (i : Bool) := if i then j₁ n else j₀ n
  let B (n : ℕ) (i : Bool) := (daughterHalfPerim (m n) (t n + 1) (j n i) 0 : ℝ) / ℓ n
  have heB (n : ℕ) (i : Bool) : B n i =
      ((((layerAlgorithm.explore (m n) (t n + 1)).holes[j n i]?).map
            (fun v => (v.length / 2 : ℕ) / (ℓ n : ℝ))).getD 0) := by
    unfold B daughterHalfPerim daughterAt
    cases (layerAlgorithm.explore (m n) (t n + 1)).holes[j n i]? with
    | none => simp
    | some z => rfl
  have hB (i : Bool) : Tendsto (fun n => B n i) atTop (𝓝 (x i)) := by
    simp_rw [heB]
    cases i
    · exact hmass.fst_nhds
    · exact hmass.snd_nhds.fst_nhds
  have hw : ∀ᶠ n in atTop,
      ∃ W : WatchedPeel layerAlgorithm (m n) EdgePeelingAlgorithm.pickLargest (L n - 1),
        W.time = t n ∧
        (∀ i, RetainedSplitSlot layerAlgorithm (K n) [] i (m n) (t n + 1) (j n i)) ∧
        (∀ k, activationLevel k (height n) (L n) =
          ((boundarySideHeight (m n) W.dart + 1 : ℕ) : ℝ≥0) / k) := by
    filter_upwards [hal, hslots] with n ha hd
    obtain ⟨W, j₀', j₁', h₀', h₁', _, _, _, hclock⟩ :=
      exists_watchedPeel_retained_root_split_of_first_mesh (hℓ n) (hv n) ha.1 ha.2
    have H := (isHistoryStop_retainedSplitSlot layerAlgorithm (K n) [] false).unique h₀' hd.1
    have he : W.time = t n := Nat.succ.inj H.1
    have hpos : 0 < L n := Nat.ceil_pos.mpr (mul_pos (hv n)
      ((align n).map_bot.symm.trans_lt ((align n).strictMono hs)))
    have hi : L n - 1 + 1 = L n := by omega
    refine ⟨W, he, fun i => Bool.rec hd.1 hd.2.1 i, fun k => ?_⟩
    simpa only [L, hi, height] using hclock k
  have hx (i : Bool) : b < x i := Bool.rec (hsplit.2 s le_rfl) hsplit.1 i
  have hwindows (ε : ℝ) (hε : 0 < ε) : ∃ δ ∈ Ioo (0 : ℝ) ε, ∀ᶠ n in atTop,
      δ * ℓ n ≤ (K n : ℝ) + 1 ∧ ∀ i,
        (K n : ℝ) + δ * ℓ n ≤ daughterHalfPerim (m n) (t n + 1) (j n i) 0 ∧
        ¬ DaughterWindowBad (m n) (t n + 1) (j n i) (δ * ℓ n) := by
    obtain ⟨k, hδ, hδε, hδb, hk⟩ := exists_windowScale_for_two_masses hb hε hx
    let δ : ℝ := ((k : ℝ) + 1)⁻¹
    refine ⟨δ, ⟨hδ, hδε⟩, ?_⟩
    have H (i : Bool) : ∀ᶠ n in atTop, δ ≤ B n i ∧ B n i ≤ (k : ℝ) + 1 ∧
        (K n : ℝ) / ℓ n + δ ≤ B n i := by
      have hδx : δ < x i := hδb.trans (hx i)
      filter_upwards [(hB i).eventually_const_lt hδx, (hB i).eventually_lt_const (hk i).2,
        (hK.add tendsto_const_nhds).eventually_lt (hB i) (hk i).1] with n hn h₁ h₂
      exact ⟨hn.le, h₁.le, h₂.le⟩
    filter_upwards [hw, H false, H true, hwin k false, hwin k true, hK'.eventually_const_lt hδb] with
      n ⟨W, he, hj, _⟩ hf ht h₀ h₁ hδK
    have hpos : 0 < (ℓ n : ℝ) := Nat.cast_pos.mpr (hℓ n)
    refine ⟨((lt_div_iff₀ hpos).mp hδK).le, fun i => ?_⟩
    have Hi (i : Bool) : δ ≤ B n i ∧ B n i ≤ (k : ℝ) + 1 ∧ (K n : ℝ) / ℓ n + δ ≤ B n i :=
      Bool.rec hf ht i
    obtain ⟨hlo, hhi, hgap⟩ := Hi i
    constructor
    · rw [← div_le_div_iff_of_pos_right hpos, add_div, mul_div_cancel_right₀ _ hpos.ne']
      exact hgap
    · cases i
      · exact h₀ _ _ (hj false) ((le_div_iff₀ hpos).mp hlo) ((div_le_iff₀ hpos).mp hhi)
      · exact h₁ _ _ (hj true) ((le_div_iff₀ hpos).mp hlo) ((div_le_iff₀ hpos).mp hhi)
  have hcert' : ∀ᶠ n in atTop, C n := by
    obtain ⟨δ, _, hδ⟩ := hwindows 1 zero_lt_one
    filter_upwards [hw, hδ] with n ⟨W, he, hj, _⟩ hd
    exact hcert n (exists_siblingContinuationStop_of_good_windows (he ▸ W.next_eq) (j n)
      hj hd.1 (fun i => (hd.2 i).1) (fun i => (hd.2 i).2))
  refine ⟨hcert', ?_, fun i => ?_, ?_⟩
  · apply htime.snd_nhds.congr'
    filter_upwards [hcert', hw] with n hn ⟨W, he, hj, hdate⟩
    obtain ⟨r, _, hP, _, hdata, _⟩ := hphysical n hn
    have hr := (hdata.split_height_and_mass_error (he ▸ W.next_eq) hj).1
    rw [hdate, hP, hr, Real.toNNReal_div (Nat.cast_nonneg _), Real.toNNReal_natCast]
  · have H : Tendsto (fun n => (p n i : ℝ) / ℓ n - B n i) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδε, hδ⟩ := hwindows ε hε
      filter_upwards [hcert', hw, hδ] with n hn ⟨W, he, hj, _⟩ hd
      obtain ⟨r, _, _, _, hdata, _⟩ := hphysical n hn
      have H := (hdata.split_height_and_mass_error (he ▸ W.next_eq) hj).2
        i hd.1 (hd.2 i).1 (hd.2 i).2
      have hpos : 0 < (ℓ n : ℝ) := Nat.cast_pos.mpr (hℓ n)
      change dist ((p n i : ℝ) / ℓ n - ((daughterHalfPerim (m n) (t n + 1) (j n i) 0 : ℕ) : ℝ) / ℓ n) 0 < ε
      rw [Real.dist_eq, sub_zero, ← sub_div, abs_div, abs_of_nonneg hpos.le, div_lt_iff₀ hpos]
      exact H.trans (mul_lt_mul_of_pos_right hδε.2 hpos)
    simpa only [sub_add_cancel, zero_add] using H.add (hB i)
  · filter_upwards [hcert', hw, hal] with n hn ⟨W, he, hj, _⟩ ha
    obtain ⟨r, hflag, hdate, hsize, hdata, hroot⟩ := hphysical n hn
    have hr := (hdata.split_height_and_mass_error (he ▸ W.next_eq) hj).1
    have hret := retainedLabelPathAt_root_stopped_at_watched_split (hℓ n) (hv n) ha.1 ha.2
      W θ (he.symm ▸ hj false)
    refine ⟨hflag, hsize, hroot, fun t ht => ?_, ?_⟩
    · rw [hroot]
      exact hret.1 t (by rwa [← hr, ← hdate])
    · rw [hroot]
      exact hret.2 _ (by rw [← hr, ← hdate])

end GrowthFragmentationMartingales.T68R
