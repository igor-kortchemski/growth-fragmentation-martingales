/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.CellSplitMother
public import GrowthFragmentationMartingales.Proofs.T68R.CellStop

public section

open Set PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68W

open T68R N6

/-- A continuation at the same address preserves the whole chronological
address assignment when its retained births correspond to all ambient
retained births, with dates translated by the activation time. -/
theorem cellBirthAddress_eq_of_same_address_restart
    {α x x' b : ℝ} {y Y : Ulam → Path} {ζ L : Ulam → ℝ≥0∞}
    {t s τ : ℝ≥0}
    (hfin : (retainedBirths α x b y ζ t).Finite)
    (hfin' : (retainedBirths α x' b Y L s).Finite)
    {e : Ulam → Ulam} (he : InjOn e (↑(bornLabels α x' b Y L s) : Set Ulam))
    (hparent : ∀ i u, i :: u ∈ retainedBirthHistory α x' b Y L s →
      u ∈ bornLabels α x' b Y L s ∧ ∃ k, e (i :: u) = k :: e u)
    (hbirth : e '' retainedBirths α x' b Y L s = retainedBirths α x b y ζ t)
    (hdate : ∀ u ∈ retainedBirths α x' b Y L s,
      birthTime α x y ζ (e u) = (τ : ℝ≥0∞) + birthTime α x' Y L u)
    {u : Ulam} (hu : u ∈ bornLabels α x' b Y L s) :
    cellBirthAddress α x b y ζ t (e u) = cellBirthAddress α x' b Y L s u := by
  classical
  let R := retainedBirthHistory α x' b Y L s
  let S := retainedBirthHistory α x b y ζ t
  have hmem {v : Ulam} (hv : v ∈ R) : v ∈ bornLabels α x' b Y L s := by
    exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hv)
  have hnR : (R.map e).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (retainedBirthHistory_nodup ..)).imp_of_mem
      (fun hv hw h hEq => h (he (hmem hv) (hmem hw) hEq))
  have hperm : S.Perm (R.map e) := by
    apply (List.perm_ext_iff_of_nodup (retainedBirthHistory_nodup ..) hnR).mpr
    intro v
    rw [show v ∈ S ↔ v ∈ retainedBirths α x b y ζ t from mem_retainedBirthHistory hfin v, ← hbirth]
    simp only [List.mem_map, Set.mem_image, R, mem_retainedBirthHistory hfin']
  have hchron : S.Pairwise (fun u v => birthTime α x y ζ u ≤ birthTime α x y ζ v) :=
    (retainedBirthHistory_pairwise ..).imp (fun h => Prod.Lex.monotone_fst_ofLex h)
  have hchron' : R.Pairwise (fun u v => birthTime α x' Y L u ≤ birthTime α x' Y L v) :=
    (retainedBirthHistory_pairwise ..).imp (fun h => Prod.Lex.monotone_fst_ofLex h)
  have hchronmap : (R.map e).Pairwise (fun u v => birthTime α x y ζ u ≤ birthTime α x y ζ v) := by
    rw [List.pairwise_map]
    exact hchron'.imp_of_mem fun hv hw h => by
      rw [hdate _ ((mem_retainedBirthHistory hfin' _).mp hv),
        hdate _ ((mem_retainedBirthHistory hfin' _).mp hw)]
      exact add_le_add_right h _
  have hfold : S.foldl extendBirthAddress (fun _ => []) =
      (R.map e).foldl extendBirthAddress (fun _ => []) := by
    apply foldl_extendBirthAddress_eq_of_chronological_perm (birthTime α x y ζ)
      hperm hchron hchronmap
    intro v hv w hw hd f
    have hv' := (mem_retainedBirthHistory hfin v).mp hv
    have hw' := (mem_retainedBirthHistory hfin w).mp hw
    exact extendBirthAddress_comm_of_same_birthTime hv'.1 hw'.1 hv'.2.1 hd f
  change S.foldl extendBirthAddress (fun _ => []) (e u) = R.foldl extendBirthAddress (fun _ => []) u
  rw [hfold, foldl_extendBirthAddress_map_reindex he R
    (fun h => ((mem_retainedBirthHistory hfin' []).mp h).1 rfl)
    (fun _ => hmem) hparent (fun _ _ => rfl) hu]

/-- At a same-address restart, matching the retained cells and their
births identifies the actual readout at every finite binary address. -/
theorem cellBinaryReadout_eq_of_same_address_restart
    {α x x' b : ℝ} {y Y : Ulam → Path} {ζ L : Ulam → ℝ≥0∞}
    {t s τ : ℝ≥0}
    (hfin : (retainedBirths α x b y ζ t).Finite)
    (hfin' : (retainedBirths α x' b Y L s).Finite)
    {e : Ulam → Ulam} (he : InjOn e (↑(bornLabels α x' b Y L s) : Set Ulam))
    (hroot : e [] = [])
    (hparent : ∀ i u, i :: u ∈ retainedBirthHistory α x' b Y L s →
      u ∈ bornLabels α x' b Y L s ∧ ∃ k, e (i :: u) = k :: e u)
    (hbirth : e '' retainedBirths α x' b Y L s = retainedBirths α x b y ζ t)
    (hdate : ∀ u ∈ retainedBirths α x' b Y L s,
      birthTime α x y ζ (e u) = (τ : ℝ≥0∞) + birthTime α x' Y L u)
    (hsize : ∀ u ∈ bornLabels α x' b Y L s,
      retainedCellAt α x b y ζ t (e u) = retainedCellAt α x' b Y L s u)
    (a : List Bool) :
    cellBinaryReadout α x b y ζ t a = cellBinaryReadout α x' b Y L s a := by
  classical
  have hborn (v : Ulam) : v ∈ bornLabels α x b y ζ t ↔ v = [] ∨ v ∈ retainedBirths α x b y ζ t := by
    simp only [bornLabels, Finset.mem_insert, List.mem_toFinset, mem_retainedBirthHistory hfin]
  have hborn' (v : Ulam) : v ∈ bornLabels α x' b Y L s ↔ v = [] ∨ v ∈ retainedBirths α x' b Y L s := by
    simp only [bornLabels, Finset.mem_insert, List.mem_toFinset, mem_retainedBirthHistory hfin']
  have hforward (v : Ulam) (hv : v ∈ bornLabels α x' b Y L s) : e v ∈ bornLabels α x b y ζ t := by
    rcases (hborn' v).mp hv with rfl | hv'
    · exact (hborn _).mpr (Or.inl hroot)
    · exact (hborn _).mpr (Or.inr (hbirth ▸ mem_image_of_mem e hv'))
  have hback (v : Ulam) (hv : v ∈ bornLabels α x b y ζ t) :
      ∃ w ∈ bornLabels α x' b Y L s, e w = v := by
    rcases (hborn v).mp hv with rfl | hv'
    · exact ⟨[], (hborn' []).mpr (Or.inl rfl), hroot⟩
    · obtain ⟨w, hw, hew⟩ := hbirth.symm ▸ hv'
      exact ⟨w, (hborn' w).mpr (Or.inr hw), hew⟩
  have haddr (v : Ulam) (hv : v ∈ bornLabels α x' b Y L s) :=
    cellBirthAddress_eq_of_same_address_restart hfin hfin' he hparent hbirth hdate hv
  by_cases ha : ∃ v : bornLabels α x' b Y L s, cellBirthAddress α x' b Y L s v.val = a
  · obtain ⟨v, rfl⟩ := ha
    calc
      _ = retainedCellAt α x b y ζ t (e v.val) := by
        rw [← haddr v.val v.property]
        exact cellBinaryReadout_at_address α x b y ζ t ⟨e v.val, hforward v.val v.property⟩
      _ = retainedCellAt α x' b Y L s v.val := hsize v.val v.property
      _ = _ := (cellBinaryReadout_at_address α x' b Y L s v).symm
  · have ha' : ¬ ∃ v : bornLabels α x b y ζ t, cellBirthAddress α x b y ζ t v.val = a := by
      rintro ⟨v, hv⟩
      obtain ⟨w, hw, hew⟩ := hback v.val v.property
      exact ha ⟨⟨w, hw⟩, (haddr w hw).symm.trans (hew ▸ hv)⟩
    rw [cellBinaryReadout, dite_eq_right ha', cellBinaryReadout, dite_eq_right ha]

private theorem handoff_birthTime_firstRank_ne_top {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {u : Ulam} {i : ℕ} {t : ℝ≥0} (ht : birthTime α x y ζ (u ++ [i]) ≤ t) :
    negJumpTime (cell α x y ζ []) i ≠ ⊤ := by
  rw [birthTime_subtree] at ht
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top
    ((show negJumpTime (cell α x y ζ []) i ≤ birthTime α x y ζ [i] +
      birthTime α (initialSize α x y ζ [i]) (fun w => y (w ++ [i])) (fun w => ζ (w ++ [i])) u by
      change _ ≤ (0 + negJumpTime (cell α x y ζ []) i) + _
      rw [zero_add]
      exact le_self_add).trans ht)


private theorem handoff_mem_bornLabels_iff_of_finite {α x b : ℝ}
    {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞} {t : ℝ≥0}
    (hf : (retainedBirths α x b y ζ t).Finite) (u : Ulam) :
    u ∈ bornLabels α x b y ζ t ↔ u = [] ∨ u ∈ retainedBirths α x b y ζ t := by
  simp only [bornLabels, Finset.mem_insert, List.mem_toFinset, mem_retainedBirthHistory hf]

/-- A surviving physical mother keeps the entire binary address space
when there has been no retained split by the activation time. -/
theorem cellBinaryReadout_at_same_address_mother
    {α x b : ℝ} {y Y : Ulam → Path} {ζ L : Ulam → ℝ≥0∞}
    {τ s : ℝ≥0}
    (hy : IsCadlag (y [])) (hx : 0 < x)
    (hm : 0 < cell α x y ζ [] τ) (hprefix : ∀ t ≤ τ, b < cell α x y ζ [] t)
    (hY : Y [] = TailAtomless.futurePath (y []) (LampertiPath.inverseClock (-α) (y []) (N5.clockScale α x * τ)))
    (hL : L [] = ζ [] - (LampertiPath.inverseClock (-α) (y []) (N5.clockScale α x * τ) : ℝ≥0))
    (hfin : (retainedBirths α x b y ζ (τ + s)).Finite)
    (hb : 0 < b) (hc : ∀ j : ℕ, IsCadlag (y [j]))
    (hz : ∀ j : ℕ, y [j] 0 = 0) (hζ : ∀ j : ℕ, 0 < ζ [j])
    (hno : ∀ t ≤ τ, ¬ WatchRetainedSplit b b (cell α x y ζ []) t)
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
    ∀ a : List Bool, cellBinaryReadout α x b y ζ (τ + s) a = cellBinaryReadout α m b Y L s a := by
  intro m hmatch hcover a
  let e := relabelMotherRank rank
  have he (u : Ulam) (i : ℕ) : e (u ++ [i]) = u ++ [rank i] := relabelMotherRank_append rank u i
  have hI {i k : ℕ} (hi : negJumpTime (cell α m Y L []) i ≠ ⊤)
      (hk : negJumpTime (cell α m Y L []) k ≠ ⊤) (h : rank i = rank k) : i = k :=
    rank_eq_of_time_eq hi ((ENNReal.add_right_inj ENNReal.coe_ne_top).mp
      (((hmatch i hi).2.2.2).symm.trans (h ▸ (hmatch k hk).2.2.2)))
  have hrow (u : Ulam) (i : ℕ) (hi : negJumpTime (cell α m Y L []) i ≠ ⊤) :=
    continuingMother_row_retained_readout hy hx hm hprefix hY hL
      (hmatch i hi).1 (hmatch i hi).2.1 (hmatch i hi).2.2.1 (hmatch i hi).2.2.2 hi u s
  have hbirthIn (u : Ulam) (hu : u ∈ retainedBirths α m b Y L s) :
      e u ∈ retainedBirths α x b y ζ (τ + s) := by
    cases u using List.reverseRecOn with
    | nil => exact (hu.1 rfl).elim
    | append_singleton u i _ =>
      rw [he]
      exact (hrow u i (handoff_birthTime_firstRank_ne_top hu.2.1)).1.mpr hu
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
        have hh := hI (handoff_birthTime_firstRank_ne_top hU.2.1) (handoff_birthTime_firstRank_ne_top hV.2.1) hRank
        subst k
        rw [List.append_cancel_right huv]
  have hfin' : (retainedBirths α m b Y L s).Finite :=
    ((hfin.subset (image_subset_iff.mpr hbirthIn))).of_finite_image
      (hinj.mono subset_union_right)
  have hinj' : InjOn e (↑(bornLabels α m b Y L s) : Set Ulam) := by
    simpa only [InjOn, Finset.mem_coe, handoff_mem_bornLabels_iff_of_finite hfin', mem_union, mem_singleton_iff]
      using hinj
  refine cellBinaryReadout_eq_of_same_address_restart (τ := τ) hfin hfin' hinj' rfl ?_ ?_ ?_ ?_ a
  · intro i u hu
    refine ⟨mem_bornLabels_parent hfin' hu, ?_⟩
    cases u using List.reverseRecOn with
    | nil => exact ⟨rank i, rfl⟩
    | append_singleton u k _ =>
      exact ⟨i, by rw [← List.cons_append, he, he]; rfl⟩
  · ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hbirthIn u hu
    · intro hv
      cases v using List.reverseRecOn with
      | nil => exact (hv.1 rfl).elim
      | append_singleton u k _ =>
        have hkFin := handoff_birthTime_firstRank_ne_top hv.2.1
        have hk : [k] ∈ retainedBirths α x b y ζ (τ + s) := by
          refine ⟨List.cons_ne_nil _ _, ?_, (cellRetainedAtAge_subtree α x b y ζ [k] u 0).mp hv.2.2 |>.2⟩
          have H := hv.2.1
          rw [birthTime_subtree] at H
          exact le_self_add.trans H
        have hka := (watchRetainedSplit_of_retained_root_daughter hb (hc k) (hz k) (hζ k) hk).2
        have hkt : (τ : ℝ≥0∞) < negJumpTime (cell α x y ζ []) k := by
          by_contra! h
          apply hno _ _ hka
          simpa only [birthTime, zero_add, ENNReal.toNNReal_coe] using ENNReal.toNNReal_mono ENNReal.coe_ne_top h
        obtain ⟨i, hi, hRank⟩ := hcover k hkt hkFin
        exact ⟨u ++ [i], (hrow u i hi).1.mp (hRank.symm ▸ hv), by rw [he, hRank]⟩
  · intro u hu
    cases u using List.reverseRecOn with
    | nil => exact (hu.1 rfl).elim
    | append_singleton u i _ =>
      have hi := handoff_birthTime_firstRank_ne_top hu.2.1
      obtain ⟨hYrow, hLrow, hsz, ht⟩ := hmatch i hi
      rw [he]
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
      have hU := ((handoff_mem_bornLabels_iff_of_finite hfin' _).mp hu).resolve_left (by simp)
      rw [he]
      exact (hrow u i (handoff_birthTime_firstRank_ne_top hU.2.1)).2

end GrowthFragmentationMartingales.T68W
