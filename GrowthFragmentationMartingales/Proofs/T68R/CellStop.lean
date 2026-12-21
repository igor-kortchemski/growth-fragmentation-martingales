/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.BirthThresholds
public import GrowthFragmentationMartingales.Proofs.T68R.FreezeTime
public import GrowthFragmentationMartingales.Proofs.T68R.BinaryPath

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68R

private theorem retainedBirths_nonempty_iff_root_daughter
    {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞} {t : ℝ≥0} :
    (retainedBirths α x b y ζ t).Nonempty ↔ ∃ j, [j] ∈ retainedBirths α x b y ζ t := by
  refine ⟨?_, fun ⟨j, hj⟩ => ⟨[j], hj⟩⟩
  rintro ⟨u, hu⟩
  induction u with
  | nil => exact (hu.1 rfl).elim
  | cons j u ih =>
    cases u with
    | nil => exact ⟨j, hu⟩
    | cons i u =>
      apply ih
      rcases hu with ⟨_, ht, _, hret⟩
      refine ⟨List.cons_ne_nil _ _, le_self_add.trans ht, ?_⟩
      exact ⟨fun s hs => hret.1 s (hs.trans bot_le), hret.2⟩

/-- A retained root daughter gives a retained split at her actual
birth date. -/
theorem watchRetainedSplit_of_retained_root_daughter {α x b : ℝ}
    {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞} {t : ℝ≥0} {j : ℕ}
    (hb : 0 < b) (hy : IsCadlag (y [j])) (hy0 : y [j] 0 = 0)
    (hζ : 0 < ζ [j]) (hj : [j] ∈ retainedBirths α x b y ζ t) :
    let s := (birthTime α x y ζ [j]).toNNReal
    s ≤ t ∧ WatchRetainedSplit b b (cell α x y ζ []) s := by
  intro s
  obtain ⟨ht, hsz, hsurvive⟩ := (mem_retainedBirths_cons_iff hy hy0 hζ).mp hj
  have htime : negJumpTime (cell α x y ζ []) j ≤ (t : ℝ≥0∞) := by simpa [birthTime] using ht
  obtain ⟨r, hr⟩ := N6.negJumpTime_ne_top_iff.mp
    (ne_top_of_le_ne_top ENNReal.coe_ne_top htime)
  have he : negJumpTime (cell α x y ζ []) j = (r : ℝ≥0∞) := N6.negJumpTime_of_rank hr
  have hs : s = r := by simp only [s, birthTime, zero_add, he, ENNReal.toNNReal_coe]
  rw [hs]
  refine ⟨ENNReal.coe_le_coe.mp (he ▸ htime), ?_, ?_⟩
  · rw [N6.negJumpSize_of_rank hr] at hsz
    unfold negJump at hsz
    split at hsz
    · exact hsz
    · exact (hb.not_gt hsz).elim
  · simpa only [cellRetainedAtAge, he, ENNReal.toNNReal_coe] using hsurvive

private theorem root_daughter_iff_watchRetainedSplit {α x b : ℝ}
    {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞} {t : ℝ≥0} {p : ℝ}
    (hb : 0 < b) (hp : 0 ≤ p) (hpow : jumpPowerSum (cell α x y ζ []) p ⊤ ≠ ⊤)
    (hy : ∀ j : ℕ, IsCadlag (y [j])) (hy0 : ∀ j : ℕ, y [j] 0 = 0)
    (hζ : ∀ j : ℕ, 0 < ζ [j]) :
    (∃ j, [j] ∈ retainedBirths α x b y ζ t) ↔
      ∃ s ≤ t, WatchRetainedSplit b b (cell α x y ζ []) s := by
  let g := cell α x y ζ []
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨_, watchRetainedSplit_of_retained_root_daughter hb (hy j) (hy0 j) (hζ j) hj⟩
  · rintro ⟨s, hs, hd, hsurvive⟩
    have hj : 0 < negJump g s := by
      have he : negJump g s = drop g s :=
        ite_eq_left ⟨hb.trans (hsurvive s le_rfl), sub_pos.mp (hb.trans hd)⟩
      rw [he]
      exact hb.trans hd
    obtain ⟨j, hRank⟩ := N6.exists_rank_of_jumpPowerSum_ne_top hp hpow hj
    refine ⟨j, (mem_retainedBirths_cons_iff (hy j) (hy0 j) (hζ j)).mpr ⟨?_, ?_, ?_⟩⟩
    · simpa only [birthTime, zero_add, N6.negJumpTime_of_rank hRank, ENNReal.coe_le_coe] using hs
    · rw [N6.negJumpSize_of_rank hRank, negJump,
        ite_eq_left ⟨hb.trans (hsurvive s le_rfl), sub_pos.mp (hb.trans hd)⟩]
      exact hd
    · simpa only [N6.negJumpTime_of_rank hRank, ENNReal.toNNReal_coe, cellRetainedAtAge] using hsurvive

/-- The first retained split is the head of the actual chronological
birth word at every finite observation after the split. -/
theorem retainedBirthHistory_first_watchRetainedSplit
    {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {τ t : ℝ≥0} (ht : τ ≤ t) {p : ℝ}
    (hb : 0 < b) (hp : 0 ≤ p) (hpow : jumpPowerSum (cell α x y ζ []) p ⊤ ≠ ⊤)
    (hy : ∀ j : ℕ, IsCadlag (y [j])) (hy0 : ∀ j : ℕ, y [j] 0 = 0)
    (hζ : ∀ j : ℕ, 0 < ζ [j])
    (hfin : (retainedBirths α x b y ζ t).Finite)
    (hs : WatchRetainedSplit b b (cell α x y ζ []) τ)
    (hfirst : ∀ r < τ, ¬ WatchRetainedSplit b b (cell α x y ζ []) r) :
    ∃ j l, retainedBirthHistory α x b y ζ t = [j] :: l ∧
      birthTime α x y ζ [j] = (τ : ℝ≥0∞) := by
  obtain ⟨j, hj⟩ := (root_daughter_iff_watchRetainedSplit hb hp hpow hy hy0 hζ).mpr ⟨τ, le_rfl, hs⟩
  have hjt : [j] ∈ retainedBirths α x b y ζ t := ⟨hj.1, hj.2.1.trans (ENNReal.coe_le_coe.mpr ht), hj.2.2⟩
  have hm := (mem_retainedBirthHistory hfin [j]).mpr hjt
  have hnil : retainedBirthHistory α x b y ζ t ≠ [] := fun h => List.not_mem_nil (h ▸ hm)
  obtain ⟨u, l, hu⟩ := List.exists_cons_of_ne_nil hnil
  obtain ⟨i, rfl⟩ := retainedBirthHistory_head_root_daughter hfin hu
  have hi := (mem_retainedBirthHistory hfin [i]).mp (hu.symm ▸ List.mem_cons_self ..)
  have htij : birthTime α x y ζ [i] ≤ birthTime α x y ζ [j] := by
    have H := retainedBirthHistory_pairwise α x b y ζ t
    rw [hu, List.pairwise_cons] at H
    rcases List.mem_cons.mp (hu ▸ hm) with he | hj
    · rw [he]
    · exact Prod.Lex.monotone_fst_ofLex (H.1 _ hj)
  have hf : birthTime α x y ζ [i] ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hi.2.1
  have hl : τ ≤ (birthTime α x y ζ [i]).toNNReal :=
    le_of_not_gt (fun h => hfirst _ h
      (watchRetainedSplit_of_retained_root_daughter hb (hy i) (hy0 i) (hζ i) hi).2)
  exact ⟨i, l, hu, le_antisymm (htij.trans hj.2.1) (by
    simpa only [ENNReal.coe_toNNReal hf] using ENNReal.coe_le_coe.mpr hl)⟩

/-- Identify the actual continuous depth-zero address with the root
watch stopped at the first freeze or retained split. -/
theorem cellBinaryReadout_root_eq_watchRetainedStop {α x b : ℝ}
    {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞} {t : ℝ≥0} {p : ℝ}
    (hb : 0 < b) (hp : 0 ≤ p) (hpow : jumpPowerSum (cell α x y ζ []) p ⊤ ≠ ⊤)
    (hg : IsCadlag (cell α x y ζ []))
    (hy : ∀ j : ℕ, IsCadlag (y [j])) (hy0 : ∀ j : ℕ, y [j] 0 = 0)
    (hζ : ∀ j : ℕ, 0 < ζ [j]) (hfin : (retainedBirths α x b y ζ t).Finite) :
    cellBinaryReadout α x b y ζ t [] =
      if (t : ℝ≥0∞) < watchRetainedStop b b (cell α x y ζ []) then cell α x y ζ [] t else 0 := by
  have H : retainedBirthHistory α x b y ζ t = [] ↔
      ∀ s ≤ t, ¬ WatchRetainedSplit b b (cell α x y ζ []) s := by
    constructor
    · intro he s hs h
      obtain ⟨u, hu⟩ := retainedBirths_nonempty_iff_root_daughter.mpr
        ((root_daughter_iff_watchRetainedSplit hb hp hpow hy hy0 hζ).mpr ⟨s, hs, h⟩)
      exact List.not_mem_nil (he ▸ (mem_retainedBirthHistory hfin u).mpr hu)
    · intro hn
      by_contra he
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ he
      obtain ⟨s, hs, h⟩ := (root_daughter_iff_watchRetainedSplit hb hp hpow hy hy0 hζ).mp
        (retainedBirths_nonempty_iff_root_daughter.mp ⟨u, (mem_retainedBirthHistory hfin u).mp hu⟩)
      exact hn s hs h
  rw [cellBinaryReadout_root, retainedCellAt]
  simp only [birthTime, ENNReal.toNNReal_zero, tsub_zero, cellRetainedAtAge, cellAt,
    zero_le, ite_true]
  have hstop := lt_watchRetainedStop_iff hg hb (b := b) t
  by_cases h : (t : ℝ≥0∞) < watchRetainedStop b b (cell α x y ζ [])
  · obtain ⟨hv, hs⟩ := hstop.mp h
    rw [ite_eq_left h, ite_eq_left (H.mpr hs), ite_eq_left hv]
  · rw [ite_eq_right h]
    by_cases hnil : retainedBirthHistory α x b y ζ t = []
    · rw [ite_eq_left hnil, ite_eq_right (fun hv => h (hstop.mpr ⟨hv, H.mp hnil⟩))]
    · exact ite_eq_right hnil

/-- No proper binary address is occupied before a retained root split.
This also applies after a freeze when no retained split took place. -/
theorem cellBinaryReadout_eq_zero_off_root_of_no_watchRetainedSplit
    {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞} {t : ℝ≥0} {p : ℝ}
    (hb : 0 < b) (hp : 0 ≤ p) (hpow : jumpPowerSum (cell α x y ζ []) p ⊤ ≠ ⊤)
    (hy : ∀ j : ℕ, IsCadlag (y [j])) (hy0 : ∀ j : ℕ, y [j] 0 = 0)
    (hζ : ∀ j : ℕ, 0 < ζ [j])
    (hno : ∀ s ≤ t, ¬ WatchRetainedSplit b b (cell α x y ζ []) s)
    {a : List Bool} (ha : a ≠ []) :
    cellBinaryReadout α x b y ζ t a = 0 := by
  have H : retainedBirthHistory α x b y ζ t = [] := by
    by_cases hfin : (retainedBirths α x b y ζ t).Finite
    · by_contra hn
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hn
      have he := (mem_retainedBirthHistory hfin u).mp hu
      obtain ⟨s, hs, hsplit⟩ := (root_daughter_iff_watchRetainedSplit hb hp hpow hy hy0 hζ).mp
        (retainedBirths_nonempty_iff_root_daughter.mp ⟨u, he⟩)
      exact hno s hs hsplit
    · exact retainedBirthHistory_eq_nil_of_not_finite hfin
  rw [cellBinaryReadout_eq_readBirthWord, H]
  simp [readBirthWord, ha.symm]

end GrowthFragmentationMartingales.T68R
