/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedBinaryReadout
public import GrowthFragmentationMartingales.Proofs.T68R.CellStop

public section

open Set Filter PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped NNReal ENNReal Classical Topology

namespace GrowthFragmentationMartingales.T68W

open T68R N5 N6 N21 N28

/-- At a strict spine label where the tagged mass is below the cutoff
and the relinquished mass is above it, the spine took the newborn
daughter. That birth is absent from every retained birth history. The
surviving mass belongs to the continuing mother. -/
theorem cell_tagged_freeze_switch_of_label {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} {n r j : ℕ}
    (hy : ∀ u, IsCadlag (y u)) (hy₀ : ∀ u, y u 0 = 0)
    (hfin : ∀ k, birthTime α x y ζ (leafAncestor ℓ k) ≠ ⊤)
    (hr : labelDaughter α x y ζ ℓ n r = some j)
    (hstrict : let f := cell α x y ζ (leafAncestor ℓ n)
      let d := (negJumpTime f j).toNNReal
      negJump f d < f d)
    {b : ℝ} :
    let t := (labelBirthTime α x y ζ ℓ n r).toNNReal
    let g s := (taggedPath α x y ζ ℓ s).1
    g t ≤ b → b < drop g t →
      j = ℓ n ∧
        cell α x y ζ (leafAncestor ℓ n) (negJumpTime (cell α x y ζ (leafAncestor ℓ n)) j).toNNReal =
          drop g t ∧
        ∀ s, leafAncestor ℓ (n+1) ∉ retainedBirths α x b y ζ s := by
  intro t g hf hs
  have hbit := (tagged_spine_label_bit hy hy₀ hfin hr hstrict).2
  have hj : j = ℓ n := by
    have H := decide_eq_true (hf.trans_lt hs)
    rw [H] at hbit
    exact of_decide_eq_true hbit.symm
  have he : labelJumpSize α x y ζ ℓ n r = negJump g t :=
    (N28.labelJumpSize_eq_negJump_taggedPath hy hy₀ hfin hr).symm
  have hh (k : ℕ) : negJumpTime (cell α x y ζ (leafAncestor ℓ k)) (ℓ k) ≠ ⊤ := by
    have H := hfin (k+1)
    rw [leafAncestor_succ, birthTime, ENNReal.add_ne_top] at H
    exact H.2
  have hpos : 0 < negJump g t := by
    rw [← he, labelJumpSize, hr]
    exact taggedJumpSize_pos_of_mem (hh n) (labelDaughter_some_spec hr).1
  have hdrop : drop g t = negJump g t := by
    unfold negJump at hpos ⊢
    split at hpos
    · rename_i h
      rw [ite_eq_left h]
      rfl
    · exact (lt_irrefl _ hpos).elim
  have hmother : cell α x y ζ (leafAncestor ℓ n)
      (negJumpTime (cell α x y ζ (leafAncestor ℓ n)) j).toNNReal = drop g t := by
    rw [hdrop, ← he, labelJumpSize, hr]
    simp [taggedJumpSize, hj]
  have htime : (t : ℝ≥0∞) = birthTime α x y ζ (leafAncestor ℓ (n+1)) := by
    dsimp only [t]
    rw [labelBirthTime, hr, hj, leafAncestor_succ]
    have H := hfin (n+1)
    rw [leafAncestor_succ] at H
    exact ENNReal.coe_toNNReal H
  have hnext : (t : ℝ≥0∞) < birthTime α x y ζ (leafAncestor ℓ (n+2)) := by
    rw [htime]
    rw [show birthTime α x y ζ (leafAncestor ℓ (n+2)) =
      birthTime α x y ζ (leafAncestor ℓ (n+1)) +
        negJumpTime (cell α x y ζ (leafAncestor ℓ (n+1))) (ℓ (n+1)) by rw [leafAncestor_succ, birthTime]]
    apply ENNReal.lt_add_right (hfin (n+1))
    obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp (hh (n+1))
    rw [negJumpTime_of_rank hs]
    have hn : s ≠ 0 := by
      intro hz
      have hp := hs.1
      rw [hz, negJump_zero] at hp
      exact (lt_irrefl _ hp).elim
    exact_mod_cast hn
  have hnew : g t = cell α x y ζ (leafAncestor ℓ (n+1)) 0 := by
    dsimp only [g]
    rw [taggedPath_eq_of_birthInterval htime.ge hnext]
    change cellAt α x y ζ (leafAncestor ℓ (n+1)) t = _
    rw [cellAt, ite_eq_left htime.ge, ← htime, ENNReal.toNNReal_coe, tsub_self]
  refine ⟨hj, hmother, fun s hs' => ?_⟩
  have hkeep := hs'.2.2
  rw [leafAncestor_succ] at hkeep hnew
  exact (not_lt_of_ge (hnew ▸ hf)) (hkeep.1 0 le_rfl)

/-- At the first physical switch the tagged mass is the newborn
daughter and its loss is the continuing mother. The same readout
identifies the tagged prefix before the switch. -/
theorem taggedRoot_first_switch_readout
    {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} (hy : ∀ u, IsCadlag (y u)) (hy₀ : ∀ u, y u 0 = 0)
    (hfin : ∀ k, birthTime α x y ζ (leafAncestor ℓ k) ≠ ⊤)
    (hlife : ∀ j : ℕ, 0 < ζ [j])
    (hroot : IsCadlag (cell α x y ζ [])) :
    let g (s : ℝ≥0) := (taggedPath α x y ζ ℓ s).1
    let B := birthTime α x y ζ (leafAncestor ℓ 1)
    ∀ t : ℝ≥0, B = (t : ℝ≥0∞) →
      (∀ s : ℝ≥0, (s : ℝ≥0∞) < B → g s = cell α x y ζ [] s) ∧
      g t = negJump (cell α x y ζ []) t ∧
      drop g t = cell α x y ζ [] t ∧ 0 < negJump (cell α x y ζ []) t := by
  intro g B t' htime'
  have hB (k : ℕ) : birthTime α x y ζ (leafAncestor ℓ (k + 1)) =
      birthTime α x y ζ (leafAncestor ℓ k) +
        negJumpTime (cell α x y ζ (leafAncestor ℓ k)) (ℓ k) := by
    rw [leafAncestor_succ, birthTime]
  have hzero : birthTime α x y ζ (leafAncestor ℓ 0) = 0 := rfl
  have hcut (k : ℕ) : negJumpTime (cell α x y ζ (leafAncestor ℓ k)) (ℓ k) ≠ ⊤ := by
    have H := hfin (k + 1)
    rw [hB, ENNReal.add_ne_top] at H
    exact H.2
  obtain ⟨t, ht⟩ := negJumpTime_ne_top_iff.mp (hcut 0)
  have ht₀ : 0 < t := by
    by_contra! h
    have hd := ht.1
    rw [le_antisymm h bot_le, negJump_zero] at hd
    exact (lt_irrefl _ hd).elim
  have htime : birthTime α x y ζ (leafAncestor ℓ 1) = (t : ℝ≥0∞) := by
    change birthTime α x y ζ (leafAncestor ℓ (0 + 1)) = _
    rw [hB, hzero, zero_add, negJumpTime_of_rank ht]
  have hnext : (t : ℝ≥0∞) < birthTime α x y ζ (leafAncestor ℓ (1 + 1)) := by
    rw [← htime, hB 1]
    apply ENNReal.lt_add_right (hfin 1)
    obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp (hcut 1)
    rw [negJumpTime_of_rank hs]
    have hs' : s ≠ 0 := by
      intro he
      have hh := hs.1
      rw [he, negJump_zero] at hh
      exact (lt_irrefl _ hh).elim
    exact_mod_cast hs'
  have hg (s : ℝ≥0) (hs : (s : ℝ≥0∞) < B) : g s = cell α x y ζ [] s := by
    have hs₀ : birthTime α x y ζ (leafAncestor ℓ 0) ≤ s := hzero ▸ zero_le
    dsimp only [g]
    rw [taggedPath_eq_of_birthInterval hs₀ hs]
    change cellAt α x y ζ (leafAncestor ℓ 0) s = _
    rw [cellAt, ite_eq_left hs₀, hzero, ENNReal.toNNReal_zero, tsub_zero]
    rfl
  have hchild : g t = negJump (cell α x y ζ []) t := by
    dsimp only [g]
    rw [taggedPath_eq_of_birthInterval htime.le hnext]
    change cellAt α x y ζ (leafAncestor ℓ 1) t = _
    rw [cellAt, ite_eq_left htime.le, htime, ENNReal.toNNReal_coe, tsub_self]
    have hsize : initialSize α x y ζ (leafAncestor ℓ 1) = negJump (cell α x y ζ []) t := by
      change negJumpSize (cell α x y ζ []) (ℓ 0) = _
      exact negJumpSize_of_rank ht
    have hz : 0 < ζ (leafAncestor ℓ 1) := hlife (ℓ 0)
    have hpos' : 0 < initialSize α x y ζ (leafAncestor ℓ 1) := hsize ▸ ht.1
    rw [cell_eq_cellProcess]
    simpa only [eventTime_zero, hy₀, Real.exp_zero, mul_one, hsize] using
      cellProcess_eventTime (α := α) (hy (leafAncestor ℓ 1))
        hpos' (s := 0)
        (by simpa only [ENNReal.coe_zero] using hz)
  have hl : Function.leftLim g t = Function.leftLim (cell α x y ζ []) t := by
    let : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht₀⟩
    apply leftLim_eq_of_tendsto
    apply (hroot.tendsto_nhdsLT_leftLim t).congr'
    filter_upwards [self_mem_nhdsWithin (s := Iio t)] with s hs
    have htimeB : B = (t : ℝ≥0∞) := htime
    exact (hg s (htimeB.symm ▸ ENNReal.coe_lt_coe.mpr hs)).symm
  have hpos : 0 < negJump (cell α x y ζ []) t := ht.1
  have hdiff : negJump (cell α x y ζ []) t =
      Function.leftLim (cell α x y ζ []) t - cell α x y ζ [] t := by
    unfold negJump at hpos ⊢
    split_ifs at hpos ⊢
    · rfl
    · exact (lt_irrefl _ hpos).elim
  have hdrop : drop g t = cell α x y ζ [] t := by
    rw [drop, hchild, hl, hdiff]
    ring
  have ht' : t' = t := ENNReal.coe_inj.mp (htime'.symm.trans (show B = (t : ℝ≥0∞) from htime))
  subst t'
  exact ⟨hg, hchild, hdrop, hpos⟩

/-- If the tagged leaf first changes physical cell at a strict
daughter, the first cutoff event occurs no later than that switch.
The tagged path is the original mother on the whole preceding prefix. -/
theorem first_tagged_stop_le_first_switch
    {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} (hy : ∀ u, IsCadlag (y u)) (hy₀ : ∀ u, y u 0 = 0)
    (hfin : ∀ k, birthTime α x y ζ (leafAncestor ℓ k) ≠ ⊤)
    (hlife : ∀ j : ℕ, 0 < ζ [j])
    (hroot : IsCadlag (cell α x y ζ []))
    (hstrict : ∀ t, 0 < negJump (cell α x y ζ []) t →
      negJump (cell α x y ζ []) t < cell α x y ζ [] t) :
    let g (s : ℝ≥0) := (taggedPath α x y ζ ℓ s).1
    let B := birthTime α x y ζ (leafAncestor ℓ 1)
    watchRetainedStop b b g ≤ B ∧
      ∀ s : ℝ≥0, (s : ℝ≥0∞) < watchRetainedStop b b g → g s = cell α x y ζ [] s := by
  intro g B
  let t := B.toNNReal
  have htime : B = (t : ℝ≥0∞) := (ENNReal.coe_toNNReal (hfin 1)).symm
  obtain ⟨hg, hchild, hdrop, hpos⟩ := taggedRoot_first_switch_readout hy hy₀ hfin hlife hroot t htime
  change g t = negJump (cell α x y ζ []) t at hchild
  change drop g t = cell α x y ζ [] t at hdrop
  have hBstop : watchRetainedStop b b g ≤ B := by
    rw [htime]
    by_cases h : g t ≤ b
    · exact (min_le_left _ _).trans (watchFreezeTime_le_of_le h)
    · by_contra! hs
      have H (s : ℝ≥0) (hst : s ≤ t) : b < g s := by
        by_contra! hsmall
        exact hs.not_ge ((min_le_left _ _).trans ((watchFreezeTime_le_of_le hsmall).trans
          (ENNReal.coe_le_coe.mpr hst)))
      have hspl : WatchRetainedSplit b b g t :=
        ⟨(lt_of_not_ge h).trans (by rw [hdrop, hchild]; exact hstrict _ hpos), H⟩
      exact hs.not_ge ((min_le_right _ _).trans (iInf_le_of_le t (iInf_le _ hspl)))
  exact ⟨hBstop, fun s hs => hg s (hs.trans_le hBstop)⟩

/-- Before the first cutoff event the continuous binary root already
has the tagged mass. No proper binary address has appeared. -/
theorem cellBinaryReadout_eq_tagged_prefix
    {α x b : ℝ} (hb : 0 < b) {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} (hy : ∀ u, IsCadlag (y u)) (hy₀ : ∀ u, y u 0 = 0)
    (hfin : ∀ k, birthTime α x y ζ (leafAncestor ℓ k) ≠ ⊤)
    (hlife : ∀ j : ℕ, 0 < ζ [j])
    (hroot : IsCadlag (cell α x y ζ []))
    (hstrict : ∀ s, 0 < negJump (cell α x y ζ []) s →
      negJump (cell α x y ζ []) s < cell α x y ζ [] s)
    {p : ℝ} (hp : 0 ≤ p) (hpow : jumpPowerSum (cell α x y ζ []) p ⊤ ≠ ⊤)
    {t : ℝ≥0} (hbirth : (retainedBirths α x b y ζ t).Finite) :
    let g (s : ℝ≥0) := (taggedPath α x y ζ ℓ s).1
    IsCadlag g → (t : ℝ≥0∞) < watchRetainedStop b b g →
    ∀ a, cellBinaryReadout α x b y ζ t a = if a = [] then g t else 0 := by
  intro g hg ht a
  let f := cell α x y ζ []
  have hprefix (s : ℝ≥0) (hs : s ≤ t) : g s = f s :=
    (first_tagged_stop_le_first_switch (b := b) (ℓ := ℓ) hy hy₀ hfin hlife hroot hstrict).2 s
      ((ENNReal.coe_le_coe.mpr hs).trans_lt ht)
  have hdrop (s : ℝ≥0) (hs : s ≤ t) : drop g s = drop f s := by
    rw [drop, drop, hprefix s hs]
    congr 1
    by_cases h : s = 0
    · rw [h, leftLim_eq_of_isBot isBot_zero, leftLim_eq_of_isBot isBot_zero, hprefix 0 zero_le]
    · have hpos : 0 < s := pos_of_ne_zero h
      let : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
      apply leftLim_eq_of_tendsto
      apply (hroot.tendsto_nhdsLT_leftLim s).congr'
      filter_upwards [self_mem_nhdsWithin (s := Iio s)] with v hv
      exact (hprefix v ((show v < s from hv).le.trans hs)).symm
  have H := (lt_watchRetainedStop_iff hg hb t).mp ht
  have hval (s : ℝ≥0) (hs : s ≤ t) : b < f s := by
    rw [← hprefix s hs]
    exact H.1 s hs
  have hsplit (s : ℝ≥0) (hs : s ≤ t) : ¬ WatchRetainedSplit b b f s := by
    intro h
    exact H.2 s hs
      ⟨(hdrop s hs).symm ▸ h.1, fun v hv => (hprefix v (hv.trans hs)).symm ▸ h.2 v hv⟩
  have hf : (t : ℝ≥0∞) < watchRetainedStop b b f :=
    (lt_watchRetainedStop_iff hroot hb t).mpr ⟨hval, hsplit⟩
  by_cases ha : a = []
  · subst a
    rw [ite_eq_left rfl, cellBinaryReadout_root_eq_watchRetainedStop hb hp hpow hroot
      (fun j => hy [j]) (fun j => hy₀ [j]) hlife hbirth, ite_eq_left hf, hprefix t le_rfl]
  · rw [ite_eq_right ha]
    exact cellBinaryReadout_eq_zero_off_root_of_no_watchRetainedSplit hb hp hpow
      (fun j => hy [j]) (fun j => hy₀ [j]) hlife hsplit ha

end GrowthFragmentationMartingales.T68W
