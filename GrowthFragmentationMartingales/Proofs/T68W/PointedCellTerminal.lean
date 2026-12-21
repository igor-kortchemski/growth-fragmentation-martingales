/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.PointedCellSelection

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc)
open scoped NNReal ENNReal Classical Topology

namespace GrowthFragmentationMartingales.T68W

open T68R N5 N6 N21

private theorem leftLim_eq_of_eq_before {f g : Path} (hf : IsCadlag f) {t : ℝ≥0}
    (ht : 0 < t) (h : ∀ s < t, g s = f s) :
    Function.leftLim g t = Function.leftLim f t := by
  let : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  apply leftLim_eq_of_tendsto
  refine (hf.tendsto_nhdsLT_leftLim t).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Iio t)] with s hs
  exact (h s hs).symm

/-- At the first tagged retained split, the physical root splits at the
same date. If this is the leaf's first switch, the two daughters are
read in the opposite order by the tagged path. -/
theorem first_tagged_retained_split_eq_physical
    {α x b : ℝ} (hb : 0 < b) {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {leaf : ℕ → ℕ} (hy : ∀ u, IsCadlag (y u)) (hy₀ : ∀ u, y u 0 = 0)
    (hfin : ∀ k, birthTime α x y ζ (leafAncestor leaf k) ≠ ⊤)
    (hlife : ∀ j : ℕ, 0 < ζ [j]) (hroot : IsCadlag (cell α x y ζ []))
    (hstrict : ∀ t, 0 < negJump (cell α x y ζ []) t →
      negJump (cell α x y ζ []) t < cell α x y ζ [] t) :
    let G (t : ℝ≥0) := (taggedPath α x y ζ leaf t).1
    let f := cell α x y ζ []
    IsCadlag G → ∀ t : ℝ≥0, watchRetainedStop b b G = (t : ℝ≥0∞) →
      WatchRetainedSplit b b G t →
      WatchRetainedSplit b b f t ∧ (∀ s < t, ¬ WatchRetainedSplit b b f s) ∧
        (∀ s < t, G s = f s) ∧
        ((G t,drop G t) = (f t,drop f t) ∨ (G t,drop G t) = (drop f t,f t)) := by
  intro G f hG t hstop hs
  let B := birthTime α x y ζ (leafAncestor leaf 1)
  have H := first_tagged_stop_le_first_switch (b := b) (ℓ := leaf) hy hy₀ hfin hlife hroot hstrict
  have htB : (t : ℝ≥0∞) ≤ B := hstop ▸ H.1
  have ht₀ : 0 < t := by
    by_contra! h
    have H := hs.1
    rw [le_antisymm h bot_le,drop,leftLim_eq_of_isBot isBot_zero,sub_self] at H
    exact hb.not_gt H
  have hp (s : ℝ≥0) (h : s < t) : G s = f s :=
    H.2 s (hstop.symm ▸ ENNReal.coe_lt_coe.mpr h)
  have hleft := leftLim_eq_of_eq_before hroot ht₀ hp
  have hm : (G t,drop G t) = (f t,drop f t) ∨ (G t,drop G t) = (drop f t,f t) := by
    rcases htB.lt_or_eq with h | he
    · let u := B.toNNReal
      have hu : B = (u : ℝ≥0∞) := (ENNReal.coe_toNNReal (hfin 1)).symm
      have hv : G t = f t := (taggedRoot_first_switch_readout hy hy₀ hfin hlife hroot u hu).1 t h
      exact Or.inl (Prod.ext hv (by rw [drop, hleft, hv, drop]))
    · obtain ⟨_,hg,hd,_⟩ := taggedRoot_first_switch_readout hy hy₀ hfin hlife hroot t he.symm
      change G t = negJump f t at hg
      change drop G t = f t at hd
      have hsum : G t + drop G t = Function.leftLim f t := by rw [drop,hleft]; ring
      have hswap : G t = drop f t := by rw [drop, ← hsum, ← hd]; ring
      exact Or.inr (Prod.ext hswap hd)
  have hval : b < f t ∧ b < drop f t := by
    rcases hm with he | he
    · have h₁ : G t = f t := congrArg Prod.fst he
      have h₂ : drop G t = drop f t := congrArg Prod.snd he
      exact ⟨h₁ ▸ hs.2 t le_rfl,h₂ ▸ hs.1⟩
    · have h₁ : G t = drop f t := congrArg Prod.fst he
      have h₂ : drop G t = f t := congrArg Prod.snd he
      exact ⟨h₂ ▸ hs.1,h₁ ▸ hs.2 t le_rfl⟩
  refine ⟨⟨hval.2,fun s hst => ?_⟩, ?_, hp, hm⟩
  · rcases hst.lt_or_eq with h | rfl
    · rw [← hp s h]; exact hs.2 s h.le
    · exact hval.1
  · intro s hst hspl
    have hd : drop G s = drop f s := by
      by_cases h : s = 0
      · rw [h,drop,drop,leftLim_eq_of_isBot isBot_zero,leftLim_eq_of_isBot isBot_zero,sub_self,sub_self]
      · rw [drop,drop,hp s hst,leftLim_eq_of_eq_before hroot (pos_of_ne_zero h)
          (fun r hr => hp r (hr.trans hst))]
    have hh := (lt_watchRetainedStop_iff hG hb s).1 (hstop.symm ▸ ENNReal.coe_lt_coe.mpr hst)
    exact hh.2 s le_rfl ⟨hd.symm ▸ hspl.1,fun v hv => (hp v (hv.trans_lt hst)).symm ▸ hspl.2 v hv⟩

/-- At a first retained split the continuous depth-zero path is the
tagged prefix erased at activation. -/
theorem cellBinaryReadout_root_eq_erased_of_first_tagged_split
    {α x b : ℝ} (hb : 0 < b) {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {leaf : ℕ → ℕ} (hy : ∀ u, IsCadlag (y u)) (hy₀ : ∀ u, y u 0 = 0)
    (hfin : ∀ k, birthTime α x y ζ (leafAncestor leaf k) ≠ ⊤)
    (hlife : ∀ j : ℕ, 0 < ζ [j]) (hroot : IsCadlag (cell α x y ζ []))
    (hstrict : ∀ t, 0 < negJump (cell α x y ζ []) t →
      negJump (cell α x y ζ []) t < cell α x y ζ [] t)
    {p : ℝ} (hp : 0 ≤ p) (hpow : jumpPowerSum (cell α x y ζ []) p ⊤ ≠ ⊤)
    (hbirth : ∀ t, (retainedBirths α x b y ζ t).Finite) :
    let G (t : ℝ≥0) := (taggedPath α x y ζ leaf t).1
    IsCadlag G → ∀ t : ℝ≥0, watchRetainedStop b b G = (t : ℝ≥0∞) →
      WatchRetainedSplit b b G t →
      ∀ s, cellBinaryReadout α x b y ζ s [] = if s < t then G s else 0 := by
  intro G hG t hstop hs s
  obtain ⟨hS,hfirst,hprefix,_⟩ := first_tagged_retained_split_eq_physical hb hy hy₀ hfin
    hlife hroot hstrict hG t hstop hs
  rw [cellBinaryReadout_root_eq_watchRetainedStop hb hp hpow hroot (fun j => hy [j])
    (fun j => hy₀ [j]) hlife (hbirth s),watchRetainedStop_eq_of_first_split hS hfirst]
  by_cases h : s < t
  · rw [ite_eq_left h,ite_eq_left (ENNReal.coe_lt_coe.mpr h)]
    exact (hprefix s h).symm
  · rw [ite_eq_right h,ite_eq_right (fun hs => h (ENNReal.coe_lt_coe.mp hs))]

/-- A selected raw cylinder certifies a first tagged cutoff handoff.
This rules out handoff codes on a first retained split or a freeze with
both daughters discarded. -/
theorem firstTaggedHandoff_of_rawCode
    (A : DrivingArray) (i : JumpCutIndex) {α x b : ℝ} (hx : 0 < x) (hb : 0 < b)
    (leaf : ℕ → ℕ) :
    let y (u : Ulam) := (A u).1.1
    let l (u : Ulam) := (A u).2
    let d := A []
    let H := jumpCutHistory i d.1
    let t := switchAge α x H
    let f := cell α x y l []
    let G (s : ℝ≥0) := (taggedPath α x y l leaf s).1
    (∀ u, y u 0 = 0) → (∀ j : ℕ, 0 < l [j]) →
    (∀ k, birthTime α x y l (leafAncestor leaf k) ≠ ⊤) →
    IsCadlag f → IsCadlag G →
    jumpCut i d.1.1 < d.2 → negJumpTime f (leaf 0) = (t : ℝ≥0∞) →
    FirstRawTagHandoff x b H.1 H.2.1 →
    watchRetainedStop b b G = (t : ℝ≥0∞) ∧ 0 < G t ∧ G t ≤ b ∧ b < drop G t := by
  intro y l d H t f G hzero hlife hfin hroot hG hl htag hraw
  have htB : birthTime α x y l (leafAncestor leaf 1) = (t : ℝ≥0∞) := by
    change birthTime α x y l [leaf 0] = (t : ℝ≥0∞)
    simpa only [birthTime,zero_add] using htag
  obtain ⟨hg,hsize,hdrop,hpos⟩ := taggedRoot_first_switch_readout
    (fun u => (A u).1.2) hzero hfin hlife hroot t htB
  have hage : t = eventTime α x d.1.1 (jumpCut i d.1.1).toNNReal :=
    switchAge_jumpCutHistory α x i d.1
  have hl' : ((jumpCut i d.1.1).toNNReal : ℝ≥0∞) < d.2 :=
    (ENNReal.coe_toNNReal (ne_top_of_lt hl)).symm ▸ hl
  have Hpre := firstRawTagHandoff_physical_prefix (α := α) hb hx hl' hraw
  change (∀ s ≤ eventTime α x d.1.1 (jumpCut i d.1.1).toNNReal, b < f s) ∧
    (∀ s ≤ eventTime α x d.1.1 (jumpCut i d.1.1).toNNReal, ¬ WatchRetainedSplit b b f s) at Hpre
  rw [← hage] at Hpre
  change G t = negJump f t at hsize
  change drop G t = f t at hdrop
  have hsmall : G t ≤ b := by
    have hh := (firstRawTagHandoff_driverPrefix_iff x b H.1 d.1).mp hraw
    have he := rawMassDrop_eq_drop_eventTime (α := α) d.1.2 hx hl'
    change rawMassDrop x d.1.1 (jumpCut i d.1.1).toNNReal =
      drop f (eventTime α x d.1.1 (jumpCut i d.1.1).toNNReal) at he
    rw [← hage] at he
    have hd' : negJump f t = drop f t := by
      unfold negJump at hpos ⊢
      split at hpos <;> rename_i hh'
      · rw [ite_eq_left hh']
        rfl
      · exact (lt_irrefl _ hpos).elim
    rw [hsize,hd',← he]
    exact hh.1.2
  have hprefix (s : ℝ≥0) (hs : s < t) : G s = f s :=
    hg s (htB.symm ▸ ENNReal.coe_lt_coe.mpr hs)
  refine ⟨le_antisymm ((min_le_left _ _).trans (watchFreezeTime_le_of_le hsmall))
    (le_of_not_gt fun h => ?_), hsize.symm ▸ hpos,hsmall,hdrop.symm ▸ Hpre.1 t le_rfl⟩
  let r := (watchRetainedStop b b G).toNNReal
  have hr' : (r : ℝ≥0∞) = watchRetainedStop b b G := ENNReal.coe_toNNReal (ne_top_of_lt h)
  have hr : r < t := ENNReal.coe_lt_coe.mp (hr'.trans_lt h)
  have hsurvive (s : ℝ≥0) (hs : s ≤ r) : b < G s := by
    rw [hprefix s (hs.trans_lt hr)]
    exact Hpre.1 s (hs.trans hr.le)
  have hnos (s : ℝ≥0) (hs : s ≤ r) : ¬ WatchRetainedSplit b b G s := by
    intro hspl
    have he : drop G s = drop f s := by
      by_cases hz : s = 0
      · rw [hz,drop,drop,leftLim_eq_of_isBot isBot_zero,leftLim_eq_of_isBot isBot_zero,sub_self,sub_self]
      · rw [drop,drop,hprefix s (hs.trans_lt hr),leftLim_eq_of_eq_before hroot (pos_of_ne_zero hz)
          (fun v hv => hprefix v (hv.trans (hs.trans_lt hr)))]
    exact Hpre.2 s (hs.trans hr.le) ⟨he ▸ hspl.1,
      fun v hv => (hprefix v (hv.trans_lt (hs.trans_lt hr))) ▸ hspl.2 v hv⟩
  exact (lt_watchRetainedStop_iff hG hb r).2 ⟨hsurvive,hnos⟩ |>.ne hr'

end GrowthFragmentationMartingales.T68W
