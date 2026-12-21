/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.LabelPopulation
public import GrowthFragmentationMartingales.Proofs.S42.Extinction
public import GrowthFragmentationMartingales.Proofs.Area.RealTime

@[expose] public section

open Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open N5 N6 N21

private theorem leftLim_eq_of_agree_before {f g : Path} {b t d : ℝ≥0}
    (hd : 0 < d) (ht : b + d = t)
    (hg : Tendsto g (𝓝[<] d) (𝓝 (Function.leftLim g d)))
    (he : ∀ s ∈ Ico b t, f s = g (s - b)) :
    Function.leftLim f t = Function.leftLim g d := by
  have hb : b < t := by rw [← ht]; exact lt_add_of_pos_right _ hd
  let _ : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨b, hb⟩
  have hsub : t - b = d := by rw [← ht, add_tsub_cancel_left]
  have hright : ∀ᶠ s in 𝓝[<] t, b < s :=
    nhdsWithin_le_nhds (lt_mem_nhds hb)
  have hc : Tendsto (fun s : ℝ≥0 => s - b) (𝓝[<] t) (𝓝[<] d) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [hsub] using
        (continuous_sub_right b).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[<] t ≤ 𝓝 t)
    · filter_upwards [hright, self_mem_nhdsWithin (s := Iio t)] with s hbs hst
      change s - b < d
      have hh : s - b + b < d + b := by rw [tsub_add_cancel_of_le hbs.le, add_comm d b, ht]; exact hst
      exact lt_of_add_lt_add_right hh
  apply leftLim_eq_of_tendsto
  refine (hg.comp hc).congr' ?_
  filter_upwards [hright, self_mem_nhdsWithin (s := Iio t)] with s hs hst
  exact (he s ⟨hs.le, hst⟩).symm

/-- At each positive local age through the switch, the left value of the
tagged path is the left value of the mother at that age. -/
theorem leftLim_taggedPath_eq_mother {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} {n : ℕ} {d : ℝ≥0}
    (hfin : birthTime α x y ζ (leafAncestor ℓ n) ≠ ⊤)
    (hd : 0 < d)
    (ht : ((birthTime α x y ζ (leafAncestor ℓ n)).toNNReal + d : ℝ≥0) ≤
      birthTime α x y ζ (leafAncestor ℓ (n + 1)))
    (hc : IsCadlag (fun s => cell α x y ζ (leafAncestor ℓ n) (min s d))) :
    Function.leftLim (fun s => (taggedPath α x y ζ ℓ s).1)
        ((birthTime α x y ζ (leafAncestor ℓ n)).toNNReal + d) =
      Function.leftLim (cell α x y ζ (leafAncestor ℓ n)) d := by
  let u := leafAncestor ℓ n
  let b := (birthTime α x y ζ u).toNNReal
  let f := cell α x y ζ u
  let g : Path := fun s => f (min s d)
  have hb : (b : ℝ≥0∞) = birthTime α x y ζ u := ENNReal.coe_toNNReal hfin
  rw [leftLim_eq_stop_of_le hd le_rfl hc]
  refine leftLim_eq_of_agree_before hd rfl (hc.tendsto_nhdsLT_leftLim d) ?_
  intro s hs
  have hbs : b ≤ s := hs.1
  have hsd : s < b + d := hs.2
  have h₁ : birthTime α x y ζ u ≤ s := hb ▸ ENNReal.coe_le_coe.mpr hbs
  have h₂ : (s : ℝ≥0∞) < birthTime α x y ζ (leafAncestor ℓ (n + 1)) :=
    (ENNReal.coe_lt_coe.mpr hsd).trans_le ht
  rw [taggedPath_eq_of_birthInterval h₁ h₂]
  change cellAt α x y ζ u s = f (min (s - b) d)
  have hsd' : s - b ≤ d := tsub_le_iff_right.mpr (by simpa only [add_comm d b] using hsd.le)
  rw [min_eq_left hsd', cellAt, ite_eq_left h₁]

/-- At a realized side birth strictly before the next switch, the mass
lost by the tagged path is the side daughter's initial mass. -/
theorem negJump_taggedPath_eq_before_switch {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} {n r j : ℕ} {d : ℝ≥0}
    (hfin : birthTime α x y ζ (leafAncestor ℓ n) ≠ ⊤)
    (hd : 0 < d)
    (hτ : negJumpTime (cell α x y ζ (leafAncestor ℓ n)) j = d)
    (ht : ((birthTime α x y ζ (leafAncestor ℓ n)).toNNReal + d : ℝ≥0) <
      birthTime α x y ζ (leafAncestor ℓ (n + 1)))
    (hc : IsCadlag (fun s => cell α x y ζ (leafAncestor ℓ n) (min s d)))
    (hr : labelDaughter α x y ζ ℓ n r = some j) :
    negJump (fun s => (taggedPath α x y ζ ℓ s).1)
      ((birthTime α x y ζ (leafAncestor ℓ n)).toNNReal + d) =
      labelJumpSize α x y ζ ℓ n r := by
  let u := leafAncestor ℓ n
  let b := (birthTime α x y ζ u).toNNReal
  let t := b + d
  let f := cell α x y ζ u
  have hb : (b : ℝ≥0∞) = birthTime α x y ζ u := ENNReal.coe_toNNReal hfin
  have hbt : birthTime α x y ζ u ≤ t :=
    hb ▸ ENNReal.coe_le_coe.mpr (le_add_of_nonneg_right hd.le)
  have hj : j ≠ ℓ n := by
    intro he
    have hh := ht
    rw [leafAncestor_succ, birthTime, ← he, hτ, ← hb, ENNReal.coe_add] at hh
    exact (lt_irrefl _ hh).elim
  have hpath : (taggedPath α x y ζ ℓ t).1 = f d := by
    rw [taggedPath_eq_of_birthInterval hbt ht]
    change cellAt α x y ζ u t = f d
    rw [cellAt, ite_eq_left hbt, show t - b = d by rw [show t = b + d from rfl, add_tsub_cancel_left]]
  have hleft := leftLim_taggedPath_eq_mother hfin hd ht.le hc
  obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp (hτ.trans_ne ENNReal.coe_ne_top)
  have hsd : s = d := ENNReal.coe_inj.mp ((negJumpTime_of_rank hs).symm.trans hτ)
  rw [labelJumpSize, hr]
  change _ = taggedJumpSize α x y ζ ℓ n j
  rw [taggedJumpSize, ite_eq_right hj, negJumpSize_of_rank hs, hsd]
  unfold negJump
  change (taggedPath α x y ζ ℓ ((birthTime α x y ζ (leafAncestor ℓ n)).toNNReal + d)).1 =
    cell α x y ζ (leafAncestor ℓ n) d at hpath
  simp only [hpath, hleft]

/-- At a switch the lost tagged mass is the surviving mother. The new
tagged mass at the switch equals the selected daughter's initial mass. -/
theorem negJump_taggedPath_eq_at_switch {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} {n r : ℕ} {d : ℝ≥0}
    (hfin : birthTime α x y ζ (leafAncestor ℓ n) ≠ ⊤)
    (hd : 0 < d)
    (hτ : negJumpTime (cell α x y ζ (leafAncestor ℓ n)) (ℓ n) = d)
    (hc : IsCadlag (fun s => cell α x y ζ (leafAncestor ℓ n) (min s d)))
    (hr : labelDaughter α x y ζ ℓ n r = some (ℓ n))
    (hchild : (taggedPath α x y ζ ℓ
      ((birthTime α x y ζ (leafAncestor ℓ n)).toNNReal + d)).1 =
        negJump (cell α x y ζ (leafAncestor ℓ n)) d) :
    negJump (fun s => (taggedPath α x y ζ ℓ s).1)
      ((birthTime α x y ζ (leafAncestor ℓ n)).toNNReal + d) =
      labelJumpSize α x y ζ ℓ n r := by
  let u := leafAncestor ℓ n
  let f := cell α x y ζ u
  let b := (birthTime α x y ζ u).toNNReal
  let t := b + d
  have hb : (b : ℝ≥0∞) = birthTime α x y ζ u := ENNReal.coe_toNNReal hfin
  have ht : (t : ℝ≥0∞) = birthTime α x y ζ (leafAncestor ℓ (n + 1)) := by
    rw [leafAncestor_succ, birthTime, hτ, ← hb, ← ENNReal.coe_add]
  have hleft := leftLim_taggedPath_eq_mother hfin hd ht.le hc
  obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp (hτ.trans_ne ENNReal.coe_ne_top)
  have hsd : s = d := ENNReal.coe_inj.mp ((negJumpTime_of_rank hs).symm.trans hτ)
  have hpos : 0 < negJump f d := hsd ▸ hs.1
  have hdrop : 0 < f d ∧ f d < Function.leftLim f d := by
    unfold negJump at hpos
    split_ifs at hpos with h
    · exact h
    · exact (lt_irrefl _ hpos).elim
  have hdif : negJump f d = Function.leftLim f d - f d := ite_eq_left hdrop
  have hlt : negJump f d < Function.leftLim f d := by rw [hdif]; linarith [hdrop.1]
  rw [labelJumpSize, hr]
  change _ = taggedJumpSize α x y ζ ℓ n (ℓ n)
  rw [taggedJumpSize, ite_eq_left rfl, hτ, ENNReal.toNNReal_coe]
  unfold negJump
  simp only [hchild, hleft]
  change (if 0 < negJump f d ∧ negJump f d < Function.leftLim f d then _ else _) = f d
  rw [ite_eq_left ⟨hpos, hlt⟩, hdif]
  ring

private theorem negJumpTime_ne_zero_of_ne_top {f : Path} {j : ℕ}
    (h : negJumpTime f j ≠ ⊤) : 0 < (negJumpTime f j).toNNReal := by
  obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp h
  rw [negJumpTime_of_rank hs, ENNReal.toNNReal_coe]
  apply pos_of_ne_zero
  rintro rfl
  have hh := hs.1
  simp only [negJump_zero] at hh
  exact (lt_irrefl _ hh).elim

/-- Each realized label gives a negative jump of the tagged mass path
at the label's absolute birth time, with its relinquished mass. -/
theorem labelJumpSize_eq_negJump_taggedPath {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} {n r j : ℕ}
    (hy : ∀ u, IsCadlag (y u)) (hy₀ : ∀ u, y u 0 = 0)
    (hfin : ∀ k, birthTime α x y ζ (leafAncestor ℓ k) ≠ ⊤)
    (hr : labelDaughter α x y ζ ℓ n r = some j) :
    negJump (fun s => (taggedPath α x y ζ ℓ s).1)
        (labelBirthTime α x y ζ ℓ n r).toNNReal =
      labelJumpSize α x y ζ ℓ n r := by
  let u := leafAncestor ℓ n
  let f := cell α x y ζ u
  let b := birthTime α x y ζ u
  have hm := (labelDaughter_some_spec hr).1
  change negJumpTime f j ≤ negJumpTime f (ℓ n) at hm
  have hτ' (k : ℕ) : birthTime α x y ζ (leafAncestor ℓ (k + 1)) =
      birthTime α x y ζ (leafAncestor ℓ k) +
        negJumpTime (cell α x y ζ (leafAncestor ℓ k)) (ℓ k) := by
    rw [leafAncestor_succ, birthTime]
  have hcut (k : ℕ) : negJumpTime (cell α x y ζ (leafAncestor ℓ k)) (ℓ k) ≠ ⊤ := by
    have hh := hfin (k + 1)
    rw [hτ', ENNReal.add_ne_top] at hh
    exact hh.2
  have hd₀ := ne_top_of_le_ne_top (hcut n) hm
  let d := (negJumpTime f j).toNNReal
  have hd : 0 < d := negJumpTime_ne_zero_of_ne_top hd₀
  have hτ : negJumpTime f j = (d : ℝ≥0∞) := (ENNReal.coe_toNNReal hd₀).symm
  have hbirth : (labelBirthTime α x y ζ ℓ n r).toNNReal = b.toNNReal + d := by
    rw [labelBirthTime, hr]
    change (b + negJumpTime f j).toNNReal = _
    rw [ENNReal.toNNReal_add (hfin n) hd₀]
  rw [hbirth]
  have hfpos : 0 < f d := pos_at_negJumpTime hτ
  have hc : IsCadlag (fun s => f (min s d)) := by
    have hf : 0 < initialSize α x y ζ u := by
      by_contra! h
      rw [show f = _ from cell_eq_cellProcess α x y ζ u, cellProcess] at hfpos
      simp only [not_lt.mpr h, false_and, ite_false, lt_irrefl] at hfpos
    simpa only [f, cell_eq_cellProcess] using
      isCadlag_cellProcess_stop (hy u) hf (show 0 <
        cellProcess α (initialSize α x y ζ u) (y u) (ζ u) d from
          (cell_eq_cellProcess α x y ζ u) ▸ hfpos)
  have he : ((b.toNNReal + d : ℝ≥0) : ℝ≥0∞) = b + negJumpTime f j := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal (hfin n), ← hτ]
  by_cases hj : j = ℓ n
  · subst j
    let v := leafAncestor ℓ (n + 1)
    let t := b.toNNReal + d
    have ht : (t : ℝ≥0∞) = birthTime α x y ζ v := by
      exact he.trans (hτ' n).symm
    have hnext : (t : ℝ≥0∞) < birthTime α x y ζ (leafAncestor ℓ (n + 2)) := by
      rw [ht, hτ' (n + 1)]
      exact ENNReal.lt_add_right (hfin (n + 1))
        (ENNReal.toNNReal_pos_iff.mp (negJumpTime_ne_zero_of_ne_top (hcut (n + 1)))).1.ne'
    have hsize : initialSize α x y ζ v = negJump f d := by
      rw [show v = ℓ n :: u from leafAncestor_succ ℓ n]
      change negJumpSize f (ℓ n) = _
      obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp (hcut n)
      have hd' := ENNReal.coe_inj.mp ((negJumpTime_of_rank hs).symm.trans hτ)
      rw [negJumpSize_of_rank hs, hd']
    have hvpos : 0 < initialSize α x y ζ v := by
      obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp (hcut n)
      have hd' := ENNReal.coe_inj.mp ((negJumpTime_of_rank hs).symm.trans hτ)
      rw [hsize, ← hd']
      exact hs.1
    have hl : 0 < ζ v := by
      obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp (hcut (n + 1))
      have hh := pos_at_negJumpTime (negJumpTime_of_rank hs)
      rw [cell_eq_cellProcess] at hh
      obtain ⟨r, hr, _⟩ := N26.exists_cellProcess_eq (hy v) hh |>.2
      exact zero_le.trans_lt hr
    have hchild : (taggedPath α x y ζ ℓ t).1 = negJump f d := by
      rw [taggedPath_eq_of_birthInterval ht.ge hnext]
      change cellAt α x y ζ v t = _
      rw [cellAt, ite_eq_left ht.ge, ← ht, ENNReal.toNNReal_coe, tsub_self, cell_eq_cellProcess]
      simpa only [N5.eventTime_zero, hy₀ v, Real.exp_zero, mul_one, hsize] using
        N5.cellProcess_eventTime (α := α) (hy v) hvpos (s := 0) (by simpa only [ENNReal.coe_zero] using hl)
    exact negJump_taggedPath_eq_at_switch (hfin n) hd hτ hc hr hchild
  · have hlt : negJumpTime f j < negJumpTime f (ℓ n) := by
      apply lt_of_le_of_ne hm
      exact fun he => hj (rank_eq_of_time_eq hd₀ he)
    have ht : ((b.toNNReal + d : ℝ≥0) : ℝ≥0∞) <
        birthTime α x y ζ (leafAncestor ℓ (n + 1)) := by
      rw [he, hτ']
      exact ENNReal.add_lt_add_left (hfin n) hlt
    exact negJump_taggedPath_eq_before_switch (hfin n) hd hτ ht hc hr

/-- The first time of a given tagged generation, reconstructed from
rational evaluations of the generation coordinate. -/
noncomputable def taggedBirthFromPath (p : ℝ≥0 → ℝ × ℕ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ r : ℚ, if n ≤ (p (r : ℝ).toNNReal).2 then ((r : ℝ).toNNReal : ℝ≥0∞) else ⊤

theorem measurable_taggedBirthFromPath (n : ℕ) : Measurable (fun p => taggedBirthFromPath p n) := by
  apply Measurable.iInf
  intro r
  exact measurable_const.ite (measurableSet_le measurable_const (measurable_pi_apply _).snd)
    measurable_const

/-- The rational readback gives the actual birth time of every finite
ancestral generation of the tagged cell. -/
theorem taggedBirthFromPath_eq {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} (hfin : ∀ k, birthTime α x y ζ (leafAncestor ℓ k) ≠ ⊤) (n : ℕ) :
    taggedBirthFromPath (taggedPath α x y ζ ℓ) n = birthTime α x y ζ (leafAncestor ℓ n) := by
  let b (k : ℕ) := birthTime α x y ζ (leafAncestor ℓ k)
  have hnn (k : ℕ) : (b k).toNNReal < (b (k + 1)).toNNReal := by
    have hh := hfin (k + 1)
    rw [leafAncestor_succ, birthTime, ENNReal.add_ne_top] at hh
    change (b k).toNNReal < (birthTime α x y ζ (leafAncestor ℓ (k + 1))).toNNReal
    rw [leafAncestor_succ, birthTime, ENNReal.toNNReal_add hh.1 hh.2]
    exact lt_add_of_pos_right _ (negJumpTime_ne_zero_of_ne_top hh.2)
  apply le_antisymm
  · by_contra! h
    let B := taggedBirthFromPath (taggedPath α x y ζ ℓ) n
    have hnB : ((b n).toNNReal : ℝ≥0∞) < B := by rw [ENNReal.coe_toNNReal (hfin n)]; exact h
    let gap : ℝ≥0 := min (b (n + 1)).toNNReal
      (if B = ⊤ then (b (n + 1)).toNNReal else B.toNNReal)
    have hgap : (b n).toNNReal < gap := by
      unfold gap
      apply lt_min (hnn n)
      split_ifs with hB
      · exact hnn n
      · exact (ENNReal.toNNReal_lt_toNNReal (hfin n) hB).mpr h
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hgap)
    have hrpos : 0 < (r : ℝ) := (NNReal.coe_nonneg _).trans_lt hr
    have hrt : (b n).toNNReal < (r : ℝ).toNNReal := (Real.lt_toNNReal_iff_coe_lt).mpr hr
    have hrn : (r : ℝ).toNNReal < (b (n + 1)).toNNReal := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hrpos.le]
      exact hr'.trans_le (NNReal.coe_le_coe.mpr (min_le_left _ _))
    have ht : ((r : ℝ).toNNReal : ℝ≥0∞) < B := by
      by_cases hB : B = ⊤
      · simp [hB]
      · have hGB : gap ≤ B.toNNReal := by
          unfold gap
          rw [ite_eq_right hB]
          exact min_le_right _ _
        have hbnd : (r : ℝ) < B.toNNReal := hr'.trans_le (NNReal.coe_le_coe.mpr hGB)
        rw [← ENNReal.coe_toNNReal hB, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
          Real.coe_toNNReal _ hrpos.le]
        exact hbnd
    have hday := taggedPath_eq_of_birthInterval (α := α) (x := x) (y := y) (ζ := ζ)
      (ℓ := ℓ) (n := n) (t := (r : ℝ).toNNReal)
      (by rw [← ENNReal.coe_toNNReal (hfin n)]; exact ENNReal.coe_le_coe.mpr hrt.le)
      (by rw [← ENNReal.coe_toNNReal (hfin (n + 1))]; exact ENNReal.coe_lt_coe.mpr hrn)
    have hle : B ≤ ((r : ℝ).toNNReal : ℝ≥0∞) := by
      unfold B taggedBirthFromPath
      exact (iInf_le _ r).trans (by rw [hday]; simp)
    exact ht.not_ge hle
  · apply le_iInf
    intro r
    split_ifs with hr
    · by_cases ht : (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < leafBirthTime α x y ζ ℓ
      · obtain ⟨k, hk, hk'⟩ := exists_birthInterval_of_lt_leafBirthTime ht
        rw [taggedPath_eq_of_birthInterval hk hk'] at hr
        exact (monotone_leafAncestor_birthTime hr).trans hk
      · have he : n = 0 := by
          rw [taggedPath, ite_eq_right ht] at hr
          exact Nat.eq_zero_of_le_zero hr
        simp [he, birthTime]
    · exact le_top

end GrowthFragmentationMartingales.N28
