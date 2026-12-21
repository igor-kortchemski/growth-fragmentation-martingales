/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.CellTaggedFreeze
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedCellSwitchLaw
public import GrowthFragmentationMartingales.Proofs.T68R.MotherSplitRestart

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc localJumpTimeCover localJumpTimeCover_spec)
open scoped NNReal ENNReal Classical Topology

namespace GrowthFragmentationMartingales.T68W

open T68R N5 N6 N21 N28

/-- At the first cutoff handoff the continuing physical mother has
survived the cutoff, and no earlier jump produced a retained daughter.
The tagged daughter born at this cut has mass at most the cutoff. -/
@[expose] def FirstRawTagHandoff (x b : ℝ) (s : ℝ≥0) (f : Path) : Prop :=
  (0 < rawMassDrop x f s ∧ rawMassDrop x f s ≤ b) ∧
  (∃ η > 0, ∀ t ≤ s, b + η ≤ x * Real.exp (f t)) ∧ ∀ t < s, rawMassDrop x f t ≤ b

/-- The handoff test is measurable on the stopped raw history. -/
theorem measurableSet_firstRawTagHandoff (x : ℝ) {b : ℝ} (hb : 0 < b) :
    MeasurableSet {w : ℝ≥0 × DLoc | FirstRawTagHandoff x b w.1 w.2.1} := by
  let j (k : ℕ) (g : DLoc) := (localJumpTimeCover k g).untopD 0
  have hj (k : ℕ) : Measurable (j k) := (localJumpTimeCover_spec.1 k).untopD 0
  have hdrop : Measurable (fun z : DLoc × ℝ≥0 => rawMassDrop x z.1.1 z.2) :=
    measurable_const.mul ((Real.measurable_exp.comp
      (BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun g => g.2)).sub
        (Real.measurable_exp.comp DLoc.measurable_eval₂))
  let J := ⋂ k : ℕ, {w : ℝ≥0 × DLoc | ¬ j k w.2 < w.1 ∨ rawMassDrop x w.2.1 (j k w.2) ≤ b}
  have hJ : MeasurableSet J := MeasurableSet.iInter fun k =>
    (measurableSet_lt ((hj k).comp measurable_snd) measurable_fst).compl.union
      (measurableSet_le (hdrop.comp (measurable_snd.prodMk ((hj k).comp measurable_snd))) measurable_const)
  have he (w : ℝ≥0 × DLoc) : w ∈ J ↔ ∀ t < w.1, rawMassDrop x w.2.1 t ≤ b := by
    constructor
    · intro hw t ht
      by_cases hd : w.2.1 t = Function.leftLim w.2.1 t
      · simp [rawMassDrop, hd, hb.le]
      · have ht0 : 0 < t := by
          by_contra! h
          have ht0 : t = 0 := le_antisymm h bot_le
          rw [ht0] at hd
          exact hd (leftLim_eq_of_isBot isBot_zero).symm
        obtain ⟨k, hk⟩ := localJumpTimeCover_spec.2 w.2 t ht0 hd
        have hkt : j k w.2 = t := by simp only [j, hk, WithTop.untopD_coe]
        have H := mem_iInter.mp hw k
        change ¬ j k w.2 < w.1 ∨ rawMassDrop x w.2.1 (j k w.2) ≤ b at H
        rw [hkt] at H
        exact H.resolve_left (not_not_intro ht)
    · intro hw
      exact mem_iInter.mpr fun k => or_iff_not_imp_left.mpr fun h => hw _ (not_not.mp h)
  let S := {w : ℝ≥0 × DLoc | ∃ η > 0, ∀ t ≤ w.1, b + η ≤ x * Real.exp (w.2.1 t)}
  have hS : MeasurableSet S :=
    measurableSet_has_prefix_margin measurable_fst
      (measurable_const.mul (Real.measurable_exp.comp (DLoc.measurable_eval₂.comp
        (measurable_fst.snd.prodMk measurable_snd))))
      (fun w => fun t =>
        (continuousWithinAt_const.mul (Real.continuous_exp.continuousAt.comp_continuousWithinAt (w.2.2.isRightContinuous t)))) b
  have hD := hdrop.comp ((measurable_snd : Measurable (Prod.snd : ℝ≥0 × DLoc → DLoc)).prodMk measurable_fst)
  have hA := (measurableSet_lt (measurable_const (a := (0 : ℝ))) hD).inter
    (measurableSet_le hD (measurable_const (a := b)))
  convert hA.inter (hS.inter hJ) using 1
  ext w
  exact and_congr_right fun _ => and_congr_right fun _ => (he w).symm

/-- The handoff test can be evaluated on the raw driver stopped
through the jump. -/
theorem firstRawTagHandoff_driverPrefix_iff (x b : ℝ) (s : ℝ≥0) (f : DLoc) :
    FirstRawTagHandoff x b s (driverPrefix s f).1 ↔ FirstRawTagHandoff x b s f.1 := by
  let g := driverPrefix s f
  have he (t : ℝ≥0) (ht : t ≤ s) : g.1 t = f.1 t := by
    change f.1 (min t s) = f.1 t
    rw [min_eq_left ht]
  have hl (t : ℝ≥0) (ht : t ≤ s) : Function.leftLim g.1 t = Function.leftLim f.1 t := by
    by_cases h0 : t = 0
    · simp [h0, leftLim_eq_of_isBot isBot_zero, he 0 bot_le]
    · let : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_of_ne_zero h0⟩
      apply leftLim_eq_of_tendsto
      refine (f.2.tendsto_nhdsLT_leftLim t).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (he u ((mem_Iio.mp hu).le.trans ht)).symm
  have hd (t : ℝ≥0) (ht : t ≤ s) : rawMassDrop x g.1 t = rawMassDrop x f.1 t := by
    rw [rawMassDrop, rawMassDrop, hl t ht, he t ht]
  change FirstRawTagHandoff x b s g.1 ↔ _
  unfold FirstRawTagHandoff
  exact and_congr (by rw [hd s le_rfl]) (and_congr
    (exists_congr fun η => and_congr_right fun _ =>
      forall_congr' fun t => forall_congr' fun ht : t ≤ s => by rw [he t ht])
    (forall_congr' fun t => forall_congr' fun ht : t < s => by rw [hd t ht.le]))

/-- If the first tagged cutoff event is a switch to a small daughter
with a surviving mother, the stopped raw history passes the handoff test. -/
theorem firstRawTagHandoff_of_first_tagged_stop
    {α x b : ℝ} (hb : 0 < b) (hx : 0 < x)
    {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} (hy : ∀ u, IsCadlag (y u)) (hy₀ : ∀ u, y u 0 = 0)
    (hfin : ∀ k, birthTime α x y ζ (leafAncestor ℓ k) ≠ ⊤)
    (hlife : ∀ j : ℕ, 0 < ζ [j])
    (hroot : IsCadlag (cell α x y ζ []))
    (hreg : b ∉ rationalPrefixInfima (cell α x y ζ []))
    {s : ℝ≥0} (hs : (s : ℝ≥0∞) < ζ []) :
    let t := eventTime α x (y []) s
    let g (v : ℝ≥0) := (taggedPath α x y ζ ℓ v).1
    IsCadlag g →
    birthTime α x y ζ (leafAncestor ℓ 1) = (t : ℝ≥0∞) →
    watchRetainedStop b b g = (t : ℝ≥0∞) →
    g t ≤ b → b < drop g t →
    FirstRawTagHandoff x b s (driverPrefix s (⟨y [], hy []⟩ : DLoc)).1 := by
  intro t g hg ht hstop hv hd
  let f := cell α x y ζ []
  obtain ⟨hprefix, hchild, hmother, hpos⟩ := taggedRoot_first_switch_readout hy hy₀ hfin hlife hroot t ht
  change g t = negJump f t at hchild
  change drop g t = f t at hmother
  have hre (v : ℝ≥0) (hv : v < t) : g v = f v := hprefix v (ht.symm ▸ ENNReal.coe_lt_coe.mpr hv)
  have he (v : ℝ≥0) (hv : v < t) : drop g v = drop f v := by
    rw [drop, drop, hre v hv]
    congr 1
    by_cases h : v = 0
    · subst v
      rw [leftLim_eq_of_isBot isBot_zero, leftLim_eq_of_isBot isBot_zero, hre 0 hv]
    · let : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_of_ne_zero h⟩
      apply leftLim_eq_of_tendsto
      refine (hroot.tendsto_nhdsLT_leftLim v).congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Iio v)] with u hu
      exact (hre u (hu.trans hv)).symm
  have htests (v : ℝ≥0) (hv : v < t) :=
    (lt_watchRetainedStop_iff hg hb v).mp (hstop.symm ▸ ENNReal.coe_lt_coe.mpr hv)
  have hvalue (v : ℝ≥0) (hv : v ≤ t) : b < f v := by
    rcases lt_or_eq_of_le hv with hv | rfl
    · rw [← hre v hv]
      exact (htests v hv).1 v le_rfl
    · exact hmother ▸ hd
  have hdropEnd : drop f t = negJump f t := by
    change 0 < negJump f t at hpos
    unfold negJump at hpos ⊢
    split_ifs at hpos ⊢
    · rfl
    · exact (lt_irrefl _ hpos).elim
  have hm := eventTime_strictMono (α := α) (hy []) hx
  have hraw (v : ℝ≥0) (hv : v ≤ s) :
      rawMassDrop x (y []) v = drop f (eventTime α x (y []) v) :=
    rawMassDrop_eq_drop_eventTime (hy []) hx ((ENNReal.coe_le_coe.mpr hv).trans_lt hs)
  let f₀ : DLoc := ⟨y [], hy []⟩
  apply (firstRawTagHandoff_driverPrefix_iff x b s f₀).2
  change FirstRawTagHandoff x b s (y [])
  obtain ⟨η, hη, hmargin⟩ := (prefix_gap_of_not_mem_rationalPrefixInfima hroot hreg (hvalue t le_rfl).ne').resolve_right
    (fun ⟨v, hvt, hlt⟩ => hlt.not_ge (hvalue v hvt).le)
  refine ⟨?_, ⟨η, hη, ?_⟩, ?_⟩
  · rw [hraw s le_rfl, show eventTime α x (y []) s = t from rfl, hdropEnd, ← hchild]
    exact ⟨hchild.symm ▸ hpos, hv⟩
  · intro v hv
    rw [← cellProcess_eventTime (α := α) (hy []) hx ((ENNReal.coe_le_coe.mpr hv).trans_lt hs)]
    exact hmargin _ (hm.monotone hv)
  · intro v hv
    have H := htests _ (hm hv)
    rw [hraw v hv.le, ← he _ (hm hv)]
    exact le_of_not_gt fun h => H.2 _ le_rfl ⟨h, H.1⟩

/-- A live tagged undershoot accompanied by a large drop can only be
the first switch of physical cell. The discarded tag is its newborn
daughter and the surviving ordinary piece is its physical mother. -/
theorem first_tagged_handoff_eq_first_switch
    {α x b : ℝ} (hb : 0 < b) {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {leaf : ℕ → ℕ} (hy : ∀ u, IsCadlag (y u)) (hy₀ : ∀ u, y u 0 = 0)
    (hfin : ∀ k, birthTime α x y ζ (leafAncestor leaf k) ≠ ⊤)
    (hlife : ∀ j : ℕ, 0 < ζ [j])
    (hroot : IsCadlag (cell α x y ζ []))
    (hstrict : ∀ t, 0 < negJump (cell α x y ζ []) t →
      negJump (cell α x y ζ []) t < cell α x y ζ [] t) :
    let g (s : ℝ≥0) := (taggedPath α x y ζ leaf s).1
    let B := birthTime α x y ζ (leafAncestor leaf 1)
    ∀ t : ℝ≥0, watchRetainedStop b b g = (t : ℝ≥0∞) →
      0 < g t → g t ≤ b → b < drop g t → B = (t : ℝ≥0∞) := by
  intro g B t hstop hpos hsmall hside
  have H := first_tagged_stop_le_first_switch (b := b) (ℓ := leaf) hy hy₀ hfin hlife hroot hstrict
  refine le_antisymm (le_of_not_gt fun hlt => ?_) (hstop ▸ H.1)
  let s := B.toNNReal
  have hB : B = (s : ℝ≥0∞) := (ENNReal.coe_toNNReal (hfin 1)).symm
  obtain ⟨hprefix,_,_,_⟩ := taggedRoot_first_switch_readout hy hy₀ hfin hlife hroot s hB
  have hval : g t = cell α x y ζ [] t := hprefix t hlt
  have ht₀ : 0 < t := by
    by_contra! h
    rw [le_antisymm h bot_le, drop, leftLim_eq_of_isBot isBot_zero, sub_self] at hside
    exact hb.not_gt hside
  have hleft : Function.leftLim g t = Function.leftLim (cell α x y ζ []) t := by
    let : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht₀⟩
    apply leftLim_eq_of_tendsto
    refine (hroot.tendsto_nhdsLT_leftLim t).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Iio t)] with v hv
    exact (hprefix v ((ENNReal.coe_lt_coe.mpr hv).trans hlt)).symm
  have hlarge : b < drop (cell α x y ζ []) t := by
    simpa only [drop, hleft, hval] using hside
  have hj : negJump (cell α x y ζ []) t = drop (cell α x y ζ []) t := by
    unfold negJump
    exact ite_eq_left ⟨hval ▸ hpos, sub_pos.mp (hb.trans hlarge)⟩
  have hs := hstrict t (hj.symm ▸ hb.trans hlarge)
  rw [hj, ← hval] at hs
  exact hlarge.not_ge (hs.le.trans hsmall)

/-- The live handoff has a unique first representative among the raw
jump codes. Its physical age is the tagged cutoff time. -/
theorem exists_rawCode_of_firstTaggedHandoff
    (A : DrivingArray) (e : ℕ → JumpCutIndex) (he : Function.Surjective e)
    {α x b : ℝ} (hx : 0 < x) (hb : 0 < b) (leaf : ℕ → ℕ) :
    let y (u : Ulam) := (A u).1.1
    let ζ (u : Ulam) := (A u).2
    let f := cell α x y ζ []
    let g (s : ℝ≥0) := (taggedPath α x y ζ leaf s).1
    (∀ u, y u 0 = 0) →
    (∀ j : ℕ, 0 < ζ [j]) →
    (∀ k, birthTime α x y ζ (leafAncestor leaf k) ≠ ⊤) →
    IsCadlag f → IsCadlag g →
    (∀ t, 0 < negJump f t → negJump f t < f t) →
    b ∉ rationalPrefixInfima f →
    ∀ t : ℝ≥0, watchRetainedStop b b g = (t : ℝ≥0∞) →
      0 < g t → g t ≤ b → b < drop g t →
      ∃ n,
        let H := jumpCutHistory (e n) (A []).1
        firstLiveJump e n (A []) ∧ FirstRawTagHandoff x b H.1 H.2.1 ∧
          switchAge α x H = t ∧ negJumpTime f (leaf 0) = (t : ℝ≥0∞) := by
  intro y ζ f g hzero hlife hfin hroot hg hstrict hreg t hstop hpos hsmall hside
  have hy (u : Ulam) : IsCadlag (y u) := (A u).1.2
  have hB := first_tagged_handoff_eq_first_switch hb hy hzero hfin hlife hroot hstrict
    t hstop hpos hsmall hside
  have ht₀ : 0 < t := by
    by_contra! h
    rw [le_antisymm h bot_le, drop, leftLim_eq_of_isBot isBot_zero, sub_self] at hside
    exact hb.not_gt hside
  have hnj := (taggedRoot_first_switch_readout hy hzero hfin hlife hroot t hB).2.2.2
  obtain ⟨s,hs0,hsl,hsign,htime⟩ := exists_eventTime_of_negJump_pos (hy []) hx ht₀ hnj
  have hne : y [] s ≠ Function.leftLim (y []) s := by
    intro h
    simp [Xi.signedJump, h] at hsign
  obtain ⟨i,hi⟩ := exists_jumpCut_eq (hy []) hs0 hne
  obtain ⟨j,rfl⟩ := he i
  let hxcode : ∃ n, jumpCut (e n) (y []) = (s : ℝ≥0∞) := ⟨j,hi⟩
  let n := Nat.find hxcode
  have hn := Nat.find_spec hxcode
  have hnfirst (j : Fin n) : jumpCut (e j) (y []) ≠ jumpCut (e n) (y []) :=
    fun h => Nat.find_min hxcode j.isLt (h.trans hn)
  have htest := firstRawTagHandoff_of_first_tagged_stop hb hx hy hzero hfin hlife hroot hreg hsl hg
    (htime.symm ▸ hB) (htime.symm ▸ hstop) (htime.symm ▸ hsmall) (htime.symm ▸ hside)
  refine ⟨n,⟨hnfirst,hn.symm ▸ hsl⟩, ?_, ?_, ?_⟩
  · change FirstRawTagHandoff x b (jumpCut (e n) (y [])).toNNReal
      (driverPrefix (jumpCut (e n) (y [])).toNNReal (A []).1).1
    rw [hn, ENNReal.toNNReal_coe]
    exact htest
  · rw [switchAge_jumpCutHistory]
    change eventTime α x (y []) (jumpCut (e n) (y [])).toNNReal = t
    rw [hn, ENNReal.toNNReal_coe]
    exact htime
  · change birthTime α x y ζ [leaf 0] = (t : ℝ≥0∞) at hB
    simpa only [birthTime, zero_add] using hB

/-- If the tagged cutoff freeze leaves the physical mother below the
cutoff, the erased tagged path is the entire binary root observation
and every proper address stays empty. -/
theorem cellBinaryReadout_eq_erased_of_tagged_freeze_without_handoff
    {α x b : ℝ} (hb : 0 < b) {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {leaf : ℕ → ℕ} (hy : ∀ u, IsCadlag (y u)) (hy₀ : ∀ u, y u 0 = 0)
    (hfin : ∀ k, birthTime α x y ζ (leafAncestor leaf k) ≠ ⊤)
    (hlife : ∀ j : ℕ, 0 < ζ [j])
    (hroot : IsCadlag (cell α x y ζ []))
    (hstrict : ∀ t, 0 < negJump (cell α x y ζ []) t →
      negJump (cell α x y ζ []) t < cell α x y ζ [] t)
    {p : ℝ} (hp : 0 ≤ p) (hpow : jumpPowerSum (cell α x y ζ []) p ⊤ ≠ ⊤)
    (hbirth : ∀ t, (retainedBirths α x b y ζ t).Finite) :
    let g (s : ℝ≥0) := (taggedPath α x y ζ leaf s).1
    IsCadlag g →
    ∀ s : ℝ≥0, watchRetainedStop b b g = (s : ℝ≥0∞) →
      g s ≤ b → drop g s ≤ b →
      ∀ t a, cellBinaryReadout α x b y ζ t a = if t < s ∧ a = [] then g t else 0 := by
  intro g hg s hstop hsmall hside t a
  let f := cell α x y ζ []
  let B := birthTime α x y ζ (leafAncestor leaf 1)
  have hS := first_tagged_stop_le_first_switch (b := b) (ℓ := leaf) hy hy₀ hfin hlife hroot hstrict
  have hsB : (s : ℝ≥0∞) ≤ B := hstop ▸ hS.1
  have hprefix (v : ℝ≥0) (hv : v < s) : g v = f v := hS.2 v (hstop.symm ▸ ENNReal.coe_lt_coe.mpr hv)
  have hsmall' : f s ≤ b := by
    rcases hsB.lt_or_eq with h | he
    · let u := B.toNNReal
      have hu : B = (u : ℝ≥0∞) := (ENNReal.coe_toNNReal (hfin 1)).symm
      have H := (taggedRoot_first_switch_readout hy hy₀ hfin hlife hroot u hu).1 s h
      change g s = f s at H
      rwa [← H]
    · have H := (taggedRoot_first_switch_readout hy hy₀ hfin hlife hroot s he.symm).2.2.1
      change drop g s = f s at H
      rwa [← H]
  have hno (v : ℝ≥0) (_hv : v ≤ t) : ¬ WatchRetainedSplit b b f v := by
    intro hspl
    by_cases h : s ≤ v
    · exact (hspl.2 s h).not_ge hsmall'
    · have hv' : v < s := lt_of_not_ge h
      have hd : drop f v = drop g v := by
        rw [drop,drop,hprefix v hv']
        congr 1
        by_cases hv₀ : v = 0
        · rw [hv₀, leftLim_eq_of_isBot isBot_zero, leftLim_eq_of_isBot isBot_zero, hprefix 0 (hv₀ ▸ hv')]
        · let : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,pos_of_ne_zero hv₀⟩
          apply (leftLim_eq_of_tendsto ?_).symm
          refine (hroot.tendsto_nhdsLT_leftLim v).congr' ?_
          filter_upwards [self_mem_nhdsWithin (s := Iio v)] with u hu
          exact (hprefix u (hu.trans hv')).symm
      have hh := (lt_watchRetainedStop_iff hg hb v).mp
        (hstop.symm ▸ ENNReal.coe_lt_coe.mpr hv')
      exact hh.2 v le_rfl ⟨hd ▸ hspl.1, fun u hu => (hprefix u (hu.trans_lt hv')).symm ▸ hspl.2 u hu⟩
  by_cases ht : t < s
  · have H := cellBinaryReadout_eq_tagged_prefix hb hy hy₀ hfin hlife hroot hstrict hp hpow
      (hbirth t) hg (hstop.symm ▸ ENNReal.coe_lt_coe.mpr ht) a
    simpa only [ht,true_and] using H
  · simp only [ht,false_and,ite_false]
    by_cases ha : a = []
    · rw [ha,cellBinaryReadout_root_eq_watchRetainedStop hb hp hpow hroot (fun j => hy [j])
        (fun j => hy₀ [j]) hlife (hbirth t)]
      exact ite_eq_right (fun hs =>
        (((lt_watchRetainedStop_iff hroot hb t).mp hs).1 s (le_of_not_gt ht)).not_ge hsmall')
    · exact cellBinaryReadout_eq_zero_off_root_of_no_watchRetainedSplit hb hp hpow
        (fun j => hy [j]) (fun j => hy₀ [j]) hlife hno ha

/-- The raw handoff test enforces survival of the physical mother and
absence of retained splits through its activation time. -/
theorem firstRawTagHandoff_physical_prefix
    {α x b : ℝ} (hb : 0 < b) (hx : 0 < x)
    {f : DLoc} {lifetime : ℝ≥0∞} {s : ℝ≥0} (hs : (s : ℝ≥0∞) < lifetime)
    (h : FirstRawTagHandoff x b s (driverPrefix s f).1) :
    let τ := eventTime α x f.1 s
    let g := cellProcess α x f.1 lifetime
    (∀ t ≤ τ, b < g t) ∧ (∀ t ≤ τ, ¬ WatchRetainedSplit b b g t) := by
  intro τ g
  obtain ⟨hd, ⟨η, hη, hsurvive⟩, hprev⟩ := (firstRawTagHandoff_driverPrefix_iff x b s f).mp h
  have hm := eventTime_strictMono (α := α) f.2 hx
  have hcut : ((clockScale α x * τ : ℝ≥0) : ℝ≥0∞) < lampertiTotal α f.1 lifetime := by
    rw [show τ = eventTime α x f.1 s from rfl, clockScale_eventTime f.2 hx,
      clock_lt_lampertiTotal_iff f.2]
    exact hs
  have hprefix (t : ℝ≥0) (ht : t ≤ τ) : b < g t := by
    have hc : ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α f.1 lifetime :=
      (show ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) ≤
          ((clockScale α x * τ : ℝ≥0) : ℝ≥0∞) by gcongr).trans_lt hcut
    let u := LampertiPath.inverseClock (-α) f.1 (clockScale α x * t)
    have he : eventTime α x f.1 u = t := eventTime_inverseClock f.2 hx hc
    have hu : u ≤ s := hm.le_iff_le.mp (he.symm ▸ ht)
    rw [show g t = cellProcess α x f.1 lifetime t from rfl, ← he,
      cellProcess_eventTime f.2 hx ((ENNReal.coe_le_coe.mpr hu).trans_lt hs)]
    exact (lt_add_of_pos_right b hη).trans_le (hsurvive u hu)
  refine ⟨hprefix, fun t ht hsplit => ?_⟩
  have hdrop := hb.trans hsplit.1
  have hneg : 0 < negJump g t := by
    rw [negJump, ite_eq_left ⟨hb.trans (hprefix t ht), sub_pos.mp hdrop⟩]
    exact hdrop
  have ht₀ : 0 < t := pos_of_ne_zero fun ht₀ => by rw [ht₀, negJump_zero] at hneg; exact (lt_irrefl _ hneg)
  obtain ⟨u, _, hul, _, he⟩ := exists_eventTime_of_negJump_pos f.2 hx ht₀ hneg
  have hu : u ≤ s := hm.le_iff_le.mp (he.symm ▸ ht)
  have he' : rawMassDrop x f.1 u = drop g t := (rawMassDrop_eq_drop_eventTime f.2 hx hul).trans
    (congrArg (drop g) he)
  rcases hu.lt_or_eq with hu | rfl
  · exact hsplit.1.not_ge (he' ▸ hprev u hu)
  · exact hsplit.1.not_ge (he' ▸ hd.2)

/-- Restrict the lower-root switch factorization on the stopped mother history.
The restriction is entirely on the stopped mother history. -/
theorem lintegral_taggedRootCut_reassembledTilt_on_history
    {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
    {c : Characteristics} (hξ : IsDriver c ξ ζ μ) (D₀ : DrivingArray) {α q : ℝ} (x : PositiveMass)
    (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (n : ℕ) {A : Set (ℝ≥0 × DLoc)} (hA : MeasurableSet A)
    {F : ((ℝ≥0 × DLoc) × OrdinarySwitchRows) × TaggedTree E → ℝ≥0∞} (hF : Measurable F)
    (hrows : ∀ (H : ℝ≥0 × DLoc) (R : KilledDriver) (D D' : SwitchSlot → DrivingArray),
      (∀ k, switchActive (switchAge α x.1 H) (switchPrefix α x.2 H).1
        (motherPath α (switchMass x.1 H) R) k → D k = D' k) →
      ∀ p, F ((H, ((switchTrees R D).1, (switchTrees R D).2.2)), p) =
        F ((H, ((switchTrees R D').1, (switchTrees R D').2.2)), p)) :
    let M := Measure.infinitePi (fun _ : Ulam => μ)
    let T := tiltedTreeKernel hξ α hq hneg ⟨1, one_pos⟩
    let h := isCellDriving_iidTree hξ
    let H (w : Ulam → E) := jumpCutHistory (e n) (drivingArray h w []).1
    let U := {w : Ulam → E | firstLiveJump e n (drivingArray h w [])}
    let M' := M.map (drivingArray h)
    let G := taggedRootCutData hξ α x.2 D₀ (e n)
    (∫⁻ p in taggedRootCutEvent hξ α x.1 e n ∩ (fun p => (G p).1.1) ⁻¹' A, F (G p)
      ∂reassembledTilt hξ α x hq hneg) =
      (ENNReal.ofReal (x.1 ^ q))⁻¹ *
      ∫⁻ H in A, switchBirthWeight α q x.2 H *
        (∫⁻ p, F ((H, p.1), p.2) ∂((M'.prod (Measure.infinitePi fun _ : ℕ => M')).prod T))
        ∂((M.restrict U).map H) := by
  intro M T h H U M' G
  let J := (fun z : ((ℝ≥0 × DLoc) × OrdinarySwitchRows) × TaggedTree E => z.1.1) ⁻¹' A
  have hJ : MeasurableSet J := measurable_fst.fst hA
  have hrows' : ∀ (H : ℝ≥0 × DLoc) (R : KilledDriver) (D D' : SwitchSlot → DrivingArray),
      (∀ k, switchActive (switchAge α x.1 H) (switchPrefix α x.2 H).1
        (motherPath α (switchMass x.1 H) R) k → D k = D' k) →
      ∀ p, J.indicator F ((H, ((switchTrees R D).1, (switchTrees R D).2.2)), p) =
        J.indicator F ((H, ((switchTrees R D').1, (switchTrees R D').2.2)), p) := by
    intro H R D D' he p
    change (if H ∈ A then F ((H, ((switchTrees R D).1, (switchTrees R D).2.2)), p) else 0) =
      (if H ∈ A then F ((H, ((switchTrees R D').1, (switchTrees R D').2.2)), p) else 0)
    by_cases h : H ∈ A
    · rw [ite_eq_left h, ite_eq_left h, hrows H R D D' he p]
    · rw [ite_eq_right h, ite_eq_right h]
  have hw := lintegral_taggedRootCut_reassembledTilt hξ D₀ x hq hneg e n (hF.indicator hJ) hrows'
  change (∫⁻ p in taggedRootCutEvent hξ α x.1 e n, J.indicator F (G p)
      ∂reassembledTilt hξ α x hq hneg) =
      (ENNReal.ofReal (x.1 ^ q))⁻¹ *
        ∫⁻ t, switchBirthWeight α q x.2 t *
          (∫⁻ p, J.indicator F ((t, p.1), p.2) ∂((M'.prod (Measure.infinitePi fun _ : ℕ => M')).prod T))
          ∂((M.restrict U).map H) at hw
  have hleft : (fun p => J.indicator F (G p)) =
      ((fun p => (G p).1.1) ⁻¹' A).indicator (fun p => F (G p)) := rfl
  have hG := measurable_taggedRootCutData hξ α x.2 D₀ (e n)
  rw [hleft, lintegral_indicator (hG.fst.fst hA), Measure.restrict_restrict (hG.fst.fst hA), inter_comm] at hw
  rw [← lintegral_indicator hA]
  refine hw.trans (congrArg ((ENNReal.ofReal (x.1 ^ q))⁻¹ * ·) (lintegral_congr fun t => ?_))
  by_cases ht : t ∈ A
  · rw [Set.indicator_of_mem ht]
    apply congrArg (switchBirthWeight α q x.2 t * ·)
    exact lintegral_congr fun p => Set.indicator_of_mem (show ((t, p.1), p.2) ∈ J from ht) _
  · rw [Set.indicator_of_notMem ht]
    have he (p : OrdinarySwitchRows × TaggedTree E) : J.indicator F ((t, p.1), p.2) = 0 :=
      Set.indicator_of_notMem (show ((t, p.1), p.2) ∉ J from ht) _
    simp only [he, lintegral_zero, mul_zero]

/-- Restrict the lower-root switch factorization to the raw handoff.
The restriction is entirely on the stopped mother history. -/
theorem lintegral_taggedRootCut_reassembledTilt_on_handoff
    {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
    {c : Characteristics} (hξ : IsDriver c ξ ζ μ) (D₀ : DrivingArray) {α q : ℝ} (x : PositiveMass)
    (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (n : ℕ) {b : ℝ} (hb : 0 < b)
    {F : ((ℝ≥0 × DLoc) × OrdinarySwitchRows) × TaggedTree E → ℝ≥0∞} (hF : Measurable F)
    (hrows : ∀ (H : ℝ≥0 × DLoc) (R : KilledDriver) (D D' : SwitchSlot → DrivingArray),
      (∀ k, switchActive (switchAge α x.1 H) (switchPrefix α x.2 H).1
        (motherPath α (switchMass x.1 H) R) k → D k = D' k) →
      ∀ p, F ((H, ((switchTrees R D).1, (switchTrees R D).2.2)), p) =
        F ((H, ((switchTrees R D').1, (switchTrees R D').2.2)), p)) :
    let M := Measure.infinitePi (fun _ : Ulam => μ)
    let T := tiltedTreeKernel hξ α hq hneg ⟨1, one_pos⟩
    let h := isCellDriving_iidTree hξ
    let H (w : Ulam → E) := jumpCutHistory (e n) (drivingArray h w []).1
    let U := {w : Ulam → E | firstLiveJump e n (drivingArray h w [])}
    let M' := M.map (drivingArray h)
    let A := {w : ℝ≥0 × DLoc | FirstRawTagHandoff x.1 b w.1 w.2.1}
    let G := taggedRootCutData hξ α x.2 D₀ (e n)
    (∫⁻ p in taggedRootCutEvent hξ α x.1 e n ∩ (fun p => (G p).1.1) ⁻¹' A, F (G p)
      ∂reassembledTilt hξ α x hq hneg) =
      (ENNReal.ofReal (x.1 ^ q))⁻¹ *
      ∫⁻ H in A, switchBirthWeight α q x.2 H *
        (∫⁻ p, F ((H, p.1), p.2) ∂((M'.prod (Measure.infinitePi fun _ : ℕ => M')).prod T))
        ∂((M.restrict U).map H) :=
  lintegral_taggedRootCut_reassembledTilt_on_history hξ D₀ x hq hneg e n
    (measurableSet_firstRawTagHandoff x.1 hb) hF hrows

/-- At a first retained split with the mark in the daughter, the stopped
history selects an independent ordinary mother and tilted daughter.
The restriction is entirely on the stopped mother history. -/
theorem lintegral_taggedRootCut_reassembledTilt_first_retained_split
    {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
    {c : Characteristics} (hξ : IsDriver c ξ ζ μ) (D₀ : DrivingArray) {α q : ℝ} (x : PositiveMass)
    (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (n : ℕ) {b : ℝ} (hb : 0 < b)
    {F : ((ℝ≥0 × DLoc) × OrdinarySwitchRows) × TaggedTree E → ℝ≥0∞} (hF : Measurable F)
    (hrows : ∀ (H : ℝ≥0 × DLoc) (R : KilledDriver) (D D' : SwitchSlot → DrivingArray),
      (∀ k, switchActive (switchAge α x.1 H) (switchPrefix α x.2 H).1
        (motherPath α (switchMass x.1 H) R) k → D k = D' k) →
      ∀ p, F ((H, ((switchTrees R D).1, (switchTrees R D).2.2)), p) =
        F ((H, ((switchTrees R D').1, (switchTrees R D').2.2)), p)) :
    let M := Measure.infinitePi (fun _ : Ulam => μ)
    let T := tiltedTreeKernel hξ α hq hneg ⟨1, one_pos⟩
    let h := isCellDriving_iidTree hξ
    let H (w : Ulam → E) := jumpCutHistory (e n) (drivingArray h w []).1
    let U := {w : Ulam → E | firstLiveJump e n (drivingArray h w [])}
    let M' := M.map (drivingArray h)
    let A := {w : ℝ≥0 × DLoc | FirstRetainedRawSplit x.1 b w.1 w.2.1}
    let G := taggedRootCutData hξ α x.2 D₀ (e n)
    (∫⁻ p in taggedRootCutEvent hξ α x.1 e n ∩ (fun p => (G p).1.1) ⁻¹' A, F (G p)
      ∂reassembledTilt hξ α x hq hneg) =
      (ENNReal.ofReal (x.1 ^ q))⁻¹ *
      ∫⁻ H in A, switchBirthWeight α q x.2 H *
        (∫⁻ p, F ((H, p.1), p.2) ∂((M'.prod (Measure.infinitePi fun _ : ℕ => M')).prod T))
        ∂((M.restrict U).map H) :=
  lintegral_taggedRootCut_reassembledTilt_on_history hξ D₀ x hq hneg e n
    (measurableSet_firstRetainedRawSplit x.1 hb) hF hrows

end GrowthFragmentationMartingales.T68W
