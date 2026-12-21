/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.CellSplitWord
public import Mathlib.Data.List.Induction

public section

open Set PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68R

open N6

/-- Translate the root-daughter rank when reading the future of the
continuing mother. The other ranks are those of unchanged drivers. -/
@[expose] def relabelMotherRank (rank : ℕ → ℕ) : Ulam → Ulam
  | [] => []
  | [i] => [rank i]
  | i :: j :: u => i :: relabelMotherRank rank (j :: u)

theorem relabelMotherRank_append (rank : ℕ → ℕ) (u : Ulam) (i : ℕ) :
    relabelMotherRank rank (u ++ [i]) = u ++ [rank i] := by
  induction u with
  | nil => rfl
  | cons j u ih =>
    cases u with
    | nil => rfl
    | cons k u => exact congrArg (j :: ·) ih

/-- The selected rank matches both the full birth date and all
descendant sizes. The time translation is the cut time, independently
of how many more generations are observed. -/
theorem continuingMother_row_birth_and_cell
    {α x x' : ℝ} {y Y : Ulam → Path} {ζ L : Ulam → ℝ≥0∞}
    {τ : ℝ≥0} {i j : ℕ}
    (hyRow : ∀ u, Y (u ++ [i]) = y (u ++ [j]))
    (hζRow : ∀ u, L (u ++ [i]) = ζ (u ++ [j]))
    (hsize : negJumpSize (cell α x' Y L []) i = negJumpSize (cell α x y ζ []) j)
    (htime : negJumpTime (cell α x y ζ []) j = (τ : ℝ≥0∞) + negJumpTime (cell α x' Y L []) i)
    (u : Ulam) :
    birthTime α x y ζ (u ++ [j]) = (τ : ℝ≥0∞) + birthTime α x' Y L (u ++ [i]) ∧
      cell α x y ζ (u ++ [j]) = cell α x' Y L (u ++ [i]) := by
  have hx' : initialSize α x' Y L [i] = initialSize α x y ζ [j] := hsize
  have ht' : birthTime α x y ζ [j] = (τ : ℝ≥0∞) + birthTime α x' Y L [i] := by
    simpa only [birthTime, zero_add] using htime
  have hY : (fun v => Y (v ++ [i])) = fun v => y (v ++ [j]) := funext hyRow
  have hL : (fun v => L (v ++ [i])) = fun v => ζ (v ++ [j]) := funext hζRow
  constructor
  · rw [birthTime_subtree, birthTime_subtree, ht', hx', hY, hL, add_assoc]
  · rw [cell_subtree, cell_subtree, hx', hY, hL]

/-- At each finite observation age, a matched later-born row has the
same retained birth status and retained size in both observations. -/
theorem continuingMother_row_retained_readout
    {α x b : ℝ} {y Y : Ulam → Path} {ζ L : Ulam → ℝ≥0∞}
    {τ : ℝ≥0} (hy : IsCadlag (y [])) (hx : 0 < x)
    (ht : 0 < cell α x y ζ [] τ) (hprefix : ∀ s ≤ τ, b < cell α x y ζ [] s)
    (hY : Y [] = TailAtomless.futurePath (y []) (LampertiPath.inverseClock (-α) (y []) (N5.clockScale α x * τ)))
    (hL : L [] = ζ [] - (LampertiPath.inverseClock (-α) (y []) (N5.clockScale α x * τ) : ℝ≥0))
    {i j : ℕ} (hyRow : ∀ u, Y (u ++ [i]) = y (u ++ [j]))
    (hζRow : ∀ u, L (u ++ [i]) = ζ (u ++ [j]))
    (hsize : negJumpSize (cell α (cell α x y ζ [] τ) Y L []) i = negJumpSize (cell α x y ζ []) j)
    (htime : negJumpTime (cell α x y ζ []) j =
      (τ : ℝ≥0∞) + negJumpTime (cell α (cell α x y ζ [] τ) Y L []) i)
    (hfin : negJumpTime (cell α (cell α x y ζ [] τ) Y L []) i ≠ ⊤)
    (u : Ulam) (s : ℝ≥0) :
    let m := cell α x y ζ [] τ
    (u ++ [j] ∈ retainedBirths α x b y ζ (τ + s) ↔
      u ++ [i] ∈ retainedBirths α m b Y L s) ∧
    retainedCellAt α x b y ζ (τ + s) (u ++ [j]) =
      retainedCellAt α m b Y L s (u ++ [i]) := by
  intro m
  obtain ⟨hb, hc⟩ := continuingMother_row_birth_and_cell hyRow hζRow hsize htime u
  have H (r : ℝ≥0) := cellRetainedAtAge_continuingMother_row hy hx ht hprefix hY hL
    hyRow hζRow hsize htime hfin u r
  have hle : birthTime α x y ζ (u ++ [j]) ≤ ((τ + s : ℝ≥0) : ℝ≥0∞) ↔
      birthTime α m Y L (u ++ [i]) ≤ (s : ℝ≥0∞) := by
    rw [hb, ENNReal.coe_add, ENNReal.add_le_add_iff_left ENNReal.coe_ne_top]
  refine ⟨?_, ?_⟩
  · unfold retainedBirths
    simp only [mem_ofPred_eq]
    exact and_congr (iff_of_true (by simp) (by simp)) (and_congr hle (H 0))
  · by_cases hs : birthTime α m Y L (u ++ [i]) ≤ (s : ℝ≥0∞)
    · have hft := ne_top_of_le_ne_top ENNReal.coe_ne_top hs
      have ha : τ + s - (birthTime α x y ζ (u ++ [j])).toNNReal =
          s - (birthTime α m Y L (u ++ [i])).toNNReal := by
        rw [hb, ENNReal.toNNReal_add ENNReal.coe_ne_top hft, ENNReal.toNNReal_coe, add_tsub_add_eq_tsub_left]
      unfold retainedCellAt cellAt
      rw [ite_eq_left (hle.mpr hs), ite_eq_left hs, ha, hc, H]
    · have hzero : cellAt α x y ζ (u ++ [j]) (τ + s) = 0 := by
        rw [cellAt, ite_eq_right (hle.not.mpr hs)]
      have hzero' : cellAt α m Y L (u ++ [i]) s = 0 := by rw [cellAt, ite_eq_right hs]
      simp only [retainedCellAt, hzero, hzero', ite_self]

private theorem birthTime_firstRank_ne_top {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {u : Ulam} {i : ℕ} {t : ℝ≥0} (ht : birthTime α x y ζ (u ++ [i]) ≤ t) :
    negJumpTime (cell α x y ζ []) i ≠ ⊤ := by
  rw [birthTime_subtree] at ht
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top
    ((show negJumpTime (cell α x y ζ []) i ≤ birthTime α x y ζ [i] +
      birthTime α (initialSize α x y ζ [i]) (fun w => y (w ++ [i])) (fun w => ζ (w ++ [i])) u by
      change _ ≤ (0 + negJumpTime (cell α x y ζ []) i) + _
      rw [zero_add]
      exact le_self_add).trans ht)

private theorem singleton_suffix_append_iff (u : Ulam) (i j : ℕ) :
    [i] <:+ (u ++ [j]) ↔ i = j := by
  constructor
  · rintro ⟨v, h⟩
    simpa only [List.getLast?_append_cons, List.getLast?_singleton, Option.some.injEq] using
      congrArg List.getLast? h
  · rintro rfl
    exact ⟨u, rfl⟩

private theorem mem_bornLabels_iff_of_finite {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {t : ℝ≥0} (hf : (retainedBirths α x b y ζ t).Finite) (u : Ulam) :
    u ∈ bornLabels α x b y ζ t ↔ u = [] ∨ u ∈ retainedBirths α x b y ζ t := by
  simp only [bornLabels, Finset.mem_insert, List.mem_toFinset, mem_retainedBirthHistory hf]

private theorem retained_root_daughter_after_first {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {τ t : ℝ≥0} {j k : ℕ} {l : List Ulam}
    (hfin : (retainedBirths α x b y ζ t).Finite)
    (hword : retainedBirthHistory α x b y ζ t = [j] :: l)
    (hj : birthTime α x y ζ [j] = (τ : ℝ≥0∞))
    (hk : [k] ∈ retainedBirths α x b y ζ t) (hne : k ≠ j) :
    (τ : ℝ≥0∞) < negJumpTime (cell α x y ζ []) k := by
  have hm := (mem_retainedBirthHistory hfin [k]).mpr hk
  rw [hword, List.mem_cons] at hm
  have hl := hm.resolve_left (by simpa only [List.cons.injEq, and_true] using hne)
  have hc := retainedBirthHistory_pairwise α x b y ζ t
  rw [hword, List.pairwise_cons] at hc
  have hle : birthTime α x y ζ [j] ≤ birthTime α x y ζ [k] :=
    Prod.Lex.monotone_fst_ofLex (hc.1 _ hl)
  have hne' : birthTime α x y ζ [j] ≠ birthTime α x y ζ [k] := by
    intro he
    change 0 + negJumpTime (cell α x y ζ []) j = 0 + negJumpTime (cell α x y ζ []) k at he
    simp only [zero_add] at he
    exact hne (rank_eq_of_time_eq (birthTime_firstRank_ne_top (u := []) hk.2.1) he.symm)
  have H := lt_of_le_of_ne hle hne'
  rw [hj] at H
  simpa only [birthTime, zero_add] using H

/-- The continuing mother is the `false` branch. The rank data are
those of the restarted mother's realized jumps, with the matched
original driver rows at those ranks. -/
theorem cellBinaryReadout_at_first_split_mother
    {α x b : ℝ} {y Y : Ulam → Path} {ζ L : Ulam → ℝ≥0∞}
    {τ s : ℝ≥0} {j : ℕ} {l : List Ulam}
    (hy : IsCadlag (y [])) (hx : 0 < x)
    (hm : 0 < cell α x y ζ [] τ) (hprefix : ∀ t ≤ τ, b < cell α x y ζ [] t)
    (hY : Y [] = TailAtomless.futurePath (y []) (LampertiPath.inverseClock (-α) (y []) (N5.clockScale α x * τ)))
    (hL : L [] = ζ [] - (LampertiPath.inverseClock (-α) (y []) (N5.clockScale α x * τ) : ℝ≥0))
    (hfin : (retainedBirths α x b y ζ (τ + s)).Finite)
    (hword : retainedBirthHistory α x b y ζ (τ + s) = [j] :: l)
    (hj : birthTime α x y ζ [j] = (τ : ℝ≥0∞))
    (rank : ℕ → ℕ) :
    let m := cell α x y ζ [] τ
    (∀ i, negJumpTime (cell α m Y L []) i ≠ ⊤ →
      (∀ u, Y (u ++ [i]) = y (u ++ [rank i])) ∧
      (∀ u, L (u ++ [i]) = ζ (u ++ [rank i])) ∧
      negJumpSize (cell α m Y L []) i = negJumpSize (cell α x y ζ []) (rank i) ∧
      negJumpTime (cell α x y ζ []) (rank i) = (τ : ℝ≥0∞) + negJumpTime (cell α m Y L []) i) →
    (∀ k, (τ : ℝ≥0∞) < negJumpTime (cell α x y ζ []) k →
      negJumpTime (cell α x y ζ []) k ≠ ⊤ →
      ∃ i, negJumpTime (cell α m Y L []) i ≠ ⊤ ∧ rank i = k) →
    ∀ a : List Bool, cellBinaryReadout α x b y ζ (τ + s) (false :: a) = cellBinaryReadout α m b Y L s a := by
  intro m hmatch hcover a
  let e := relabelMotherRank rank
  have he (u : Ulam) (i : ℕ) : e (u ++ [i]) = u ++ [rank i] := relabelMotherRank_append rank u i
  have hp (i : ℕ) (hi : negJumpTime (cell α m Y L []) i ≠ ⊤) :
      (τ : ℝ≥0∞) < negJumpTime (cell α x y ζ []) (rank i) := by
    rw [(hmatch i hi).2.2.2]
    obtain ⟨t, ht⟩ := negJumpTime_ne_top_iff.mp hi
    have H : t ≠ 0 := by
      intro h
      have hh := ht.1
      rw [h, negJump_zero] at hh
      exact (lt_irrefl _ hh).elim
    exact ENNReal.lt_add_right ENNReal.coe_ne_top (by rw [negJumpTime_of_rank ht]; exact_mod_cast H)
  have hRankNe (i : ℕ) (hi : negJumpTime (cell α m Y L []) i ≠ ⊤) : rank i ≠ j := by
    intro h
    have hh := hp i hi
    rw [h, ← show birthTime α x y ζ [j] = negJumpTime (cell α x y ζ []) j from zero_add _,
      hj] at hh
    exact (lt_irrefl _ hh)
  have hI {i k : ℕ} (hi : negJumpTime (cell α m Y L []) i ≠ ⊤)
      (hk : negJumpTime (cell α m Y L []) k ≠ ⊤) (h : rank i = rank k) : i = k :=
    rank_eq_of_time_eq hi ((ENNReal.add_right_inj ENNReal.coe_ne_top).mp
      (((hmatch i hi).2.2.2).symm.trans (h ▸ (hmatch k hk).2.2.2)))
  have hrow (u : Ulam) (i : ℕ) (hi : negJumpTime (cell α m Y L []) i ≠ ⊤) :=
    continuingMother_row_retained_readout hy hx hm hprefix hY hL
      (hmatch i hi).1 (hmatch i hi).2.1 (hmatch i hi).2.2.1 (hmatch i hi).2.2.2 hi u s
  have hb (u : Ulam) (hu : u ∈ retainedBirths α m b Y L s) :
      e u ∈ retainedBirths α x b y ζ (τ + s) := by
    cases u using List.reverseRecOn with
    | nil => exact (hu.1 rfl).elim
    | append_singleton u i _ =>
      rw [he]
      exact (hrow u i (birthTime_firstRank_ne_top hu.2.1)).1.mpr hu
  have hinj : InjOn e ({[]} ∪ retainedBirths α m b Y L s) := by
    intro u hu v hv huv
    cases u using List.reverseRecOn with
    | nil =>
      cases v using List.reverseRecOn with
      | nil => rfl
      | append_singleton v k _ =>
        rw [show e [] = [] from rfl, he] at huv
        simp at huv
    | append_singleton u i _ =>
      cases v using List.reverseRecOn with
      | nil =>
        rw [show e [] = [] from rfl, he] at huv
        simp at huv
      | append_singleton v k _ =>
        rw [he, he] at huv
        have hU : u ++ [i] ∈ retainedBirths α m b Y L s :=
          (show u ++ [i] = [] ∨ u ++ [i] ∈ retainedBirths α m b Y L s from hu).resolve_left (by simp)
        have hV : v ++ [k] ∈ retainedBirths α m b Y L s :=
          (show v ++ [k] = [] ∨ v ++ [k] ∈ retainedBirths α m b Y L s from hv).resolve_left (by simp)
        have hRank : rank i = rank k := by
          simpa only [List.getLast?_append_cons, List.getLast?_singleton, Option.some.injEq] using
            congrArg List.getLast? huv
        have hh := hI (birthTime_firstRank_ne_top hU.2.1) (birthTime_firstRank_ne_top hV.2.1) hRank
        subst k
        rw [List.append_cancel_right huv]
  have hfin' : (retainedBirths α m b Y L s).Finite :=
    ((hfin.subset (image_subset_iff.mpr hb))).of_finite_image
      (hinj.mono subset_union_right)
  have hinj' : InjOn e (↑(bornLabels α m b Y L s) : Set Ulam) := by
    simpa only [InjOn, Finset.mem_coe, mem_bornLabels_iff_of_finite hfin', mem_union, mem_singleton_iff]
      using hinj
  refine cellBinaryReadout_at_first_split_branch false hfin hword (e := e) hinj' rfl ?_ ?_ ?_ ?_ ?_ ?_ a
  · intro i u hu
    refine ⟨mem_bornLabels_parent hfin' hu, ?_⟩
    cases u using List.reverseRecOn with
    | nil => exact ⟨rank i, rfl⟩
    | append_singleton u k _ =>
      exact ⟨i, by rw [← List.cons_append, he, he]; rfl⟩
  · intro u hu
    apply (mem_bornLabels_iff_of_finite hfin _).mpr
    rcases (mem_bornLabels_iff_of_finite hfin' _).mp hu with rfl | hu'
    · exact Or.inl rfl
    · exact Or.inr (hb _ hu')
  · intro u hu
    cases u using List.reverseRecOn with
    | nil => exact decide_eq_false (by simp [e, relabelMotherRank])
    | append_singleton u i _ =>
      have hU := ((mem_bornLabels_iff_of_finite hfin' _).mp hu).resolve_left (by simp)
      rw [he]
      exact decide_eq_false ((singleton_suffix_append_iff _ _ _).not.mpr
        (hRankNe i (birthTime_firstRank_ne_top hU.2.1)).symm)
  · intro v hv hbit
    cases v using List.reverseRecOn with
    | nil =>
      exact ⟨[], Finset.mem_insert_self .., rfl⟩
    | append_singleton u k _ =>
      have hV := ((mem_bornLabels_iff_of_finite hfin _).mp hv).resolve_left (by simp)
      have hkFin := birthTime_firstRank_ne_top hV.2.1
      have hk : [k] ∈ retainedBirths α x b y ζ (τ + s) := by
        refine ⟨List.cons_ne_nil _ _, ?_, (cellRetainedAtAge_subtree α x b y ζ [k] u 0).mp hV.2.2 |>.2⟩
        have H := hV.2.1
        rw [birthTime_subtree] at H
        exact le_self_add.trans H
      have hne : k ≠ j := (fun H => (of_decide_eq_false hbit) ((singleton_suffix_append_iff _ _ _).mpr H.symm))
      obtain ⟨i, hi, hRank⟩ :=
        hcover k (retained_root_daughter_after_first hfin hword hj hk hne) hkFin
      have hret := (hrow u i hi).1.mp (hRank.symm ▸ hV)
      exact ⟨u ++ [i], (mem_bornLabels_iff_of_finite hfin' _).mpr (Or.inr hret), by rw [he, hRank]⟩
  · intro u hu
    have H := (mem_retainedBirthHistory hfin' u).mp hu
    cases u using List.reverseRecOn with
    | nil => exact (H.1 rfl).elim
    | append_singleton u i _ =>
      have hi := birthTime_firstRank_ne_top H.2.1
      obtain ⟨hYrow, hLrow, hsz, ht⟩ := hmatch i hi
      rw [he, add_tsub_cancel_right]
      exact (continuingMother_row_birth_and_cell hYrow hLrow hsz ht u).1
  · intro u hu
    cases u using List.reverseRecOn with
    | nil =>
      have hpath (r : ℝ≥0) : cell α x y ζ [] (τ + r) = cell α m Y L [] r := by
        simpa only [cell, m, hY, hL] using (continuingMother_restart hy hx hm).1 r
      have hret := continuingMother_survival_iff hy hx hm hprefix s
      have hcond : cellRetainedAtAge α x y ζ b [] (τ + s) ↔ cellRetainedAtAge α m Y L b [] s := by
        simpa only [cellRetainedAtAge, cell, m, hY, hL] using hret
      classical
      simp only [e, relabelMotherRank, retainedCellAt, cellAt, birthTime, ENNReal.toNNReal_zero,
        zero_le, ite_true]
      rw [tsub_zero, tsub_zero, hcond, hpath]
    | append_singleton u i _ =>
      have hU := ((mem_bornLabels_iff_of_finite hfin' _).mp hu).resolve_left (by simp)
      rw [he]
      exact (hrow u i (birthTime_firstRank_ne_top hU.2.1)).2

end GrowthFragmentationMartingales.T68R
