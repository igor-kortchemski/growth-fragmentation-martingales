/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.RetainedLabels
public import GrowthFragmentationMartingales.Proofs.T68R.RetainedSplitStop
public import GrowthFragmentationMartingales.Proofs.T68R.GlobalBirth
public import GrowthFragmentationMartingales.Proofs.T68R.SampledStop
public import GrowthFragmentationMartingales.Proofs.T68R.CutoffSequence
public import GrowthFragmentationMartingales.Proofs.T68R.NestedRestart

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open K4InverseSampling Filter
open scoped NNReal ENNReal Classical Topology

namespace GrowthFragmentationMartingales.T68R

open T68

private noncomputable def soleLargeCycle {D : Type} (cutoff : ℕ) (l : List (List D)) :
    Option (List D) :=
  match l.filter (fun b => decide (cutoff < b.length / 2)) with
  | [b] => some b
  | _ => none

private theorem soleLargeCycle_discovery {D : Type} (cutoff : ℕ) (a : List D) :
    soleLargeCycle cutoff [a] =
      if cutoff < a.length / 2 then EdgePeelingAlgorithm.pickLargest [a] else none := by
  by_cases h : cutoff < a.length / 2 <;> simp [soleLargeCycle, EdgePeelingAlgorithm.pickLargest, h]

private theorem soleLargeCycle_gluing {D : Type} (cutoff : ℕ)
    (x y : List D) {a b : ℕ} (hx : x.length = 2 * a) (hy : y.length = 2 * b) :
    soleLargeCycle cutoff ([x, y].filter (· ≠ [])) =
      if cutoff < max a b ∧ min a b ≤ cutoff then
        EdgePeelingAlgorithm.pickLargest ([x, y].filter (· ≠ []))
      else none := by
  have ha : x.length / 2 = a := by omega
  have hb : y.length / 2 = b := by omega
  have hnilx : x = [] → a = 0 := fun h => by simp [h] at ha; exact ha.symm
  have hnily : y = [] → b = 0 := fun h => by simp [h] at hb; exact hb.symm
  have hnotx : cutoff < a → x ≠ [] := fun h hn => by rw [hnilx hn] at h; omega
  have hnoty : cutoff < b → y ≠ [] := fun h hn => by rw [hnily hn] at h; omega
  have hab (h : a ≤ b) : x.length ≤ y.length := by omega
  have hba (h : b ≤ a) : y.length ≤ x.length := by omega
  by_cases h₁ : cutoff < a <;> by_cases h₂ : cutoff < b
  · have hm : ¬ min a b ≤ cutoff := by exact not_le.mpr (lt_min h₁ h₂)
    simp [soleLargeCycle, hnotx h₁, hnoty h₂, ha, hb, h₁, h₂, hm]
  · have hlt : b < a := (le_of_not_gt h₂).trans_lt h₁
    by_cases h : y = [] <;> simp [soleLargeCycle, EdgePeelingAlgorithm.pickLargest,
      hnotx h₁, h, ha, hb, h₁, h₂, max_eq_left hlt.le, min_eq_right hlt.le, hba hlt.le]
  · have hlt : a < b := (le_of_not_gt h₁).trans_lt h₂
    have hlen : ¬ y.length ≤ x.length := fun h => by omega
    by_cases h : x = [] <;> simp [soleLargeCycle, EdgePeelingAlgorithm.pickLargest,
      hnoty h₂, h, ha, hb, h₁, h₂, max_eq_right hlt.le, min_eq_left hlt.le, hab hlt.le, hlen]
  · have hm : ¬ cutoff < max a b := not_lt.mpr (max_le (le_of_not_gt h₁) (le_of_not_gt h₂))
    by_cases h : x = [] <;> by_cases h' : y = [] <;> simp [soleLargeCycle, h, h', ha, hb, h₁, h₂, hm]

private theorem realizedLetter_peel_data {A : EdgePeelingAlgorithm} {m : BMap} {j p p' : ℕ}
    {s : OrientedStep} (h : RealizedLetter (m := m) A j p p' s) :
    ∃ (d : m.Dart) (cy : List m.Dart), A.next m (A.explore m j) = some d ∧
      cy ∈ (A.explore m j).holes ∧ d ∈ cy ∧
      match s with
      | .discovery _ => m.leftFace d ∉ (A.explore m j).faces
      | .gluing a front =>
        m.leftFace d ∈ (A.explore m j).faces ∧
          (gluingFront d cy).length = 2 * (if front then p' else a) ∧
          (gluingBack d cy).length = 2 * (if front then a else p') := by
  cases h with
  | discovery hd hc hm hf _ _ =>
    exact ⟨_, _, hd, hc.symm ▸ List.mem_append_right _ (List.mem_cons_self ..), hm, hf⟩
  | front hd hc hm hf _ ha hb | back hd hc hm hf _ ha hb =>
    exact ⟨_, _, hd, hc.symm ▸ List.mem_append_right _ (List.mem_cons_self ..), hm, hf, ha, hb⟩

/-- At the next own peel of the ordinary watch, the empty address
survives exactly when the continuing size exceeds the cutoff and
the watched drop is at most cutoff plus the single glued edge. -/
theorem retainedRootAtPeel_succ_of_largest_step {m : BMap} [Finite m.Dart] {A : EdgePeelingAlgorithm}
    {cutoff i r j : ℕ} {cy : List m.Dart} {d : m.Dart}
    (hi : A.distSeq m EdgePeelingAlgorithm.pickLargest i = (r, some cy))
    (hr : r ≤ j) (hd : A.next m (A.explore m j) = some d) (hdc : d ∈ cy)
    (hfirst : ∀ t, r ≤ t → t < j → ∀ e ∈ cy, A.next m (A.explore m t) ≠ some e)
    (hroot : retainedRootAtPeel A m cutoff j = some cy) :
    retainedRootAtPeel A m cutoff (j + 1) =
      if cutoff < A.perimLargest m (i + 1) ∧
        (A.perimLargest m i : ℝ) - A.perimLargest m (i + 1) ≤ cutoff + 1
      then (A.distSeq m EdgePeelingAlgorithm.pickLargest (i + 1)).2 else none := by
  have hc := P66.distSeq_some_mem_holes A m _ (fun h => List.mem_of_find?_eq_some h) i hi
  have hcj := P66.mem_holes_of_unpeeled A m hr hc hfirst
  obtain ⟨o, ho⟩ := P66.exists_orderedPeel hd hcj hdc
  have hnext := ho.perimLargest_succ hi hr hd hdc hfirst
  have hprev : A.perimLargest m i = cy.length / 2 := by
    simp [EdgePeelingAlgorithm.perimLargest, EdgePeelingAlgorithm.distHalfPerim, hi]
  rw [distSeq_succ_of_first A m _ hi hr hd hdc hfirst, hnext, hprev]
  rw [retainedRootAtPeel, hroot]
  simp only [Option.bind, hd, ite_eq_left hdc]
  suffices H : soleLargeCycle cutoff (peelHole (A.explore m j).faces d (after d cy)) = _ by
    unfold soleLargeCycle at H
    generalize List.filter (fun b => decide (cutoff < b.length / 2))
      (peelHole (A.explore m j).faces d (after d cy)) = l at H ⊢
    cases l with
    | nil => exact H
    | cons b l => cases l <;> exact H
  have hF := frontier_of_reachable (perimeter_pos m) (explore_reachable A m j)
  have hsize := ho.pickLargest_halfPerim hd hcj hdc
  cases o with
  | discovery k =>
    obtain ⟨d', cy', hd', hc', hdc', hf⟩ := realizedLetter_peel_data (show
      RealizedLetter (m := m) A j (cy.length / 2) (cy.length / 2 + k) (.discovery k) from ho)
    have he := Option.some.inj (hd.symm.trans hd')
    subst d'
    have hcy := P66.frontier_hole_eq_of_common_dart hF hcj hc' hdc hdc'
    subst cy'
    rw [P66.OrderedPeel.keepLargest]
    have he₁ : (↑(cy.length / 2) : ℝ) - ↑(cy.length / 2 + k) ≤ ↑cutoff + 1 := by
      rw [Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) cutoff]
    simp only [he₁, and_true]
    rw [peelHole, ite_eq_right hf, soleLargeCycle_discovery]
    simp only [peelHole, ite_eq_right hf, EdgePeelingAlgorithm.pickLargest, List.find?_cons,
      List.forall_mem_singleton, le_refl, decide_true, Option.map_some, Option.getD_some,
      P66.OrderedPeel.keepLargest] at hsize
    rw [hsize]
  | gluing a b =>
    obtain ⟨hp, hl⟩ := ho
    obtain ⟨d', cy', hd', hc', hdc', hf, ha, hb⟩ := realizedLetter_peel_data hl
    have he := Option.some.inj (hd.symm.trans hd')
    subst d'
    have hcy := P66.frontier_hole_eq_of_common_dart hF hcj hc' hdc hdc'
    subst cy'
    simp only [ite_true] at ha hb
    rw [peelHole_eq_gluingDaughters hf, soleLargeCycle_gluing cutoff _ _ ha hb,
      P66.OrderedPeel.keepLargest, hp]
    have H : ((a + b + 1 : ℕ) : ℝ) - (max a b : ℕ) = (min a b : ℝ) + 1 := by
      have hsum : (min a b : ℝ) + (max a b : ℕ) = (a : ℝ) + b := by exact_mod_cast min_add_max a b
      push_cast at hsum ⊢
      linarith
    rw [H, ← Nat.cast_min]
    simp only [add_le_add_iff_right, Nat.cast_le]


theorem retainedRootAtPeel_none_of_le {A : EdgePeelingAlgorithm} {m : BMap} {cutoff r j : ℕ}
    (hr : r ≤ j) (hn : retainedRootAtPeel A m cutoff r = none) :
    retainedRootAtPeel A m cutoff j = none := by
  induction j, hr using Nat.le_induction with
  | base => exact hn
  | succ j _ ih => rw [retainedRootAtPeel, ih]; rfl

theorem retainedRootAtPeel_eq_of_no_own_peels {A : EdgePeelingAlgorithm} {m : BMap} {cutoff r j : ℕ}
    {cy : List m.Dart} (hr : r ≤ j) (hc : retainedRootAtPeel A m cutoff r = some cy)
    (hfirst : ∀ t, r ≤ t → t < j → ∀ e ∈ cy, A.next m (A.explore m t) ≠ some e) :
    retainedRootAtPeel A m cutoff j = some cy := by
  induction j, hr using Nat.le_induction with
  | base => exact hc
  | succ t hrt ih =>
    rw [retainedRootAtPeel, ih (fun n hn hn' => hfirst n hn (hn'.trans (Nat.lt_succ_self _)))]
    cases hd : A.next m (A.explore m t) with
    | none => simp [hd]
    | some d =>
      have hdc : d ∉ cy := fun h => hfirst t hrt (Nat.lt_succ_self t) d h hd
      simp [hd, hdc]

/-- At every own peel index, the ordinary root readout is obtained
by the two peeling-mesh threshold tests. -/
theorem retainedRootAtPeel_at_largest_index {m : BMap} [Finite m.Dart]
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) (cutoff i : ℕ) :
    let S := A.distSeq m EdgePeelingAlgorithm.pickLargest
    let P := A.perimLargest m
    retainedRootAtPeel A m cutoff (S i).1 =
      if (∀ j ≤ i, cutoff < P j) ∧ (∀ j < i, (P j : ℝ) - P (j + 1) ≤ cutoff + 1)
      then (S i).2 else none := by
  classical
  let S := A.distSeq m EdgePeelingAlgorithm.pickLargest
  let P := A.perimLargest m
  let good (i : ℕ) := (∀ j ≤ i, cutoff < P j) ∧ (∀ j < i, (P j : ℝ) - P (j + 1) ≤ cutoff + 1)
  have hgood (i : ℕ) : good (i + 1) ↔
      good i ∧ cutoff < P (i + 1) ∧ (P i : ℝ) - P (i + 1) ≤ cutoff + 1 := by
    constructor
    · intro h
      exact ⟨⟨fun j hj => h.1 j (hj.trans (Nat.le_succ i)),
        fun j hj => h.2 j (hj.trans (Nat.lt_succ_self i))⟩,
        h.1 _ le_rfl, h.2 _ (Nat.lt_succ_self i)⟩
    · rintro ⟨h, ha, hb⟩
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rcases (Nat.le_succ_iff_eq_or_le.mp hj) with rfl | hj
        · exact ha
        · exact h.1 j hj
      · rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | hj'
        · exact hb
        · exact h.2 j hj'
  change retainedRootAtPeel A m cutoff (S i).1 = if good i then (S i).2 else none
  induction i with
  | zero =>
    have hS : S 0 = (0, some m.boundary) := rfl
    have hP : P 0 = m.boundary.length / 2 := rfl
    have hg : good 0 ↔ cutoff < m.boundary.length / 2 := by simp [good, hP]
    rw [hS, retainedRootAtPeel]
    by_cases h : good 0
    · rw [ite_eq_left h, ite_eq_left (hg.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hh => h (hg.mpr hh))]
  | succ i ih =>
    by_cases hg : good i
    · rw [ite_eq_left hg] at ih
      cases hS : S i with
      | mk r o =>
        cases o with
        | none =>
          have hP : P i = 0 := by
            change (((S i).2.map List.length).getD 0) / 2 = 0
            rw [hS]
            simp
          exact (Nat.not_lt_zero cutoff (hP ▸ hg.1 i le_rfl)).elim
        | some cy =>
          have hs : A.distSeq m EdgePeelingAlgorithm.pickLargest i = (r, some cy) := hS
          have hm := P66.distSeq_some_mem_holes A m _ (fun h => List.mem_of_find?_eq_some h) i hs
          obtain ⟨k, hk, d, hdc, hd, ht⟩ :
              ∃ k, r ≤ k ∧ ∃ d ∈ cy, A.next m (A.explore m k) = some d ∧
                ∀ t, r ≤ t → t < k → ∀ e ∈ cy, A.next m (A.explore m t) ≠ some e := by
            have hex := P66.exists_peel_on_hole_of_finite A hA m hm
            obtain ⟨hk, d, hdc, hd⟩ := Nat.find_spec hex
            exact ⟨Nat.find hex, hk, d, hdc, hd, fun t htr htk e he ht' =>
              htk.not_ge (Nat.find_min' hex ⟨htr, e, he, ht'⟩)⟩
          have hr : retainedRootAtPeel A m cutoff r = some cy := by simpa only [hS] using ih
          have H := retainedRootAtPeel_succ_of_largest_step hs hk hd hdc ht
            (retainedRootAtPeel_eq_of_no_own_peels hk hr ht)
          have htime : (S (i + 1)).1 = k + 1 :=
            congrArg Prod.fst (distSeq_succ_of_first A m _ hs hk hd hdc ht)
          rw [htime]
          change _ = if good (i + 1) then (S (i + 1)).2 else none
          simpa only [hgood, hg, true_and] using H
    · rw [ite_eq_right hg] at ih
      have hle : (S i).1 ≤ (S (i + 1)).1 :=
        P66.distSeq_time_monotone A hA m _ (fun h => List.mem_of_find?_eq_some h) (Nat.le_succ i)
      rw [retainedRootAtPeel_none_of_le hle ih, ite_eq_right fun h => hg ((hgood i).mp h).1]

/-- The retained root, while present, is the current cycle of the
largest watch before its next own peel. -/
theorem exists_largest_index_of_retainedRootAtPeel {m : BMap} [Finite m.Dart]
    (A : EdgePeelingAlgorithm) {cutoff j : ℕ} {cy : List m.Dart}
    (h : retainedRootAtPeel A m cutoff j = some cy) :
    ∃ i r, A.distSeq m EdgePeelingAlgorithm.pickLargest i = (r, some cy) ∧ r ≤ j ∧
      ∀ t, r ≤ t → t < j → ∀ e ∈ cy, A.next m (A.explore m t) ≠ some e := by
  induction j generalizing cy with
  | zero =>
    have hcy : cy = m.boundary := by
      unfold retainedRootAtPeel at h
      split at h
      · exact (Option.some.inj h).symm
      · contradiction
    subst cy
    exact ⟨0, 0, rfl, le_rfl, fun _ _ ht => (not_lt_zero ht).elim⟩
  | succ j ih =>
    cases hroot : retainedRootAtPeel A m cutoff j with
    | none =>
      have H := retainedRootAtPeel_none_of_le (Nat.le_succ j) hroot
      rw [h] at H
      contradiction
    | some u =>
      obtain ⟨i, r, hi, hr, hpre⟩ := ih hroot
      cases hd : A.next m (A.explore m j) with
      | none =>
        have he : u = cy := by simpa only [retainedRootAtPeel, hroot, hd, Option.bind_some, Option.some.injEq] using h
        subst cy
        exact ⟨i, r, hi, hr.trans (Nat.le_succ _), fun t ht hlt e he heq =>
          ((Nat.lt_succ_iff.mp hlt).eq_or_lt.elim
            (fun he' => by rw [he', hd] at heq; contradiction)
            (fun hlt' => hpre t ht hlt' e he heq))⟩
      | some d =>
        by_cases hdu : d ∈ u
        · have H := retainedRootAtPeel_succ_of_largest_step hi hr hd hdu hpre hroot
          rw [h] at H
          split at H
          · have hs := distSeq_succ_of_first A m EdgePeelingAlgorithm.pickLargest hi hr hd hdu hpre
            refine ⟨i + 1, j + 1, ?_, le_rfl, fun _ ht hlt => ((not_lt_of_ge ht) hlt).elim⟩
            have htime := congrArg (fun z : ℕ × Option (List m.Dart) => z.1) hs
            exact Prod.ext htime H.symm
          · contradiction
        · have he : u = cy := by
            simpa only [retainedRootAtPeel, hroot, hd, Option.bind_some, ite_eq_right hdu, Option.some.injEq] using h
          subst cy
          exact ⟨i, r, hi, hr.trans (Nat.le_succ _), fun t ht hlt e he heq =>
            ((Nat.lt_succ_iff.mp hlt).eq_or_lt.elim
              (fun he' => hdu ((Option.some.inj (hd.symm.trans (he' ▸ heq))).symm ▸ he))
              (fun hlt' => hpre t ht hlt' e he heq))⟩

private theorem two_large_of_nonroot_daughter {m : BMap} {cutoff : ℕ}
    {L : List (List m.Dart)} (hl : L.length ≤ 2) {cy : List m.Dart}
    {a : List Bool} (ha : a ≠ []) (hm : (cy, some a) ∈ labelCutoffDaughters cutoff (some []) L) :
    ∃ c d, L = [c, d] ∧ cutoff < c.length / 2 ∧ cutoff < d.length / 2 := by
  rcases L with _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩
  · simp [labelCutoffDaughters] at hm
  · by_cases hc : cutoff < c.length / 2 <;> simp [labelCutoffDaughters, hc, ha] at hm
  · by_cases hc : cutoff < c.length / 2 <;> by_cases hd : cutoff < d.length / 2
    · exact ⟨c, d, rfl, hc, hd⟩
    all_goals simp [labelCutoffDaughters, hc, hd, ha] at hm
  · simp at hl

private theorem two_large_step_of_retainedRoot {m : BMap} [Finite m.Dart]
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {cutoff j : ℕ} {cy : List m.Dart} {d : m.Dart}
    (hroot : retainedRootAtPeel A m cutoff j = some cy)
    (hd : A.next m (A.explore m j) = some d) (hdc : d ∈ cy)
    (hTwo : ∃ c e, peelHole (A.explore m j).faces d (after d cy) = [c, e] ∧
      cutoff < c.length / 2 ∧ cutoff < e.length / 2) :
    ∃ i, (∀ k ≤ i + 1, cutoff < A.perimLargest m k) ∧
      (cutoff : ℝ) + 1 < (A.perimLargest m i : ℝ) - A.perimLargest m (i + 1) ∧
      (A.distSeq m EdgePeelingAlgorithm.pickLargest (i + 1)).1 = j + 1 := by
  obtain ⟨i, r, hi, hr, hpre⟩ := exists_largest_index_of_retainedRootAtPeel A hroot
  have hc := P66.distSeq_some_mem_holes A m _ (fun h => List.mem_of_find?_eq_some h) i hi
  have hcj := P66.mem_holes_of_unpeeled A m hr hc hpre
  obtain ⟨o, ho⟩ := P66.exists_orderedPeel hd hcj hdc
  have hnext := ho.perimLargest_succ hi hr hd hdc hpre
  have hprev : A.perimLargest m i = cy.length / 2 := by
    simp [EdgePeelingAlgorithm.perimLargest, EdgePeelingAlgorithm.distHalfPerim, hi]
  have hF := frontier_of_reachable (perimeter_pos m) (explore_reachable A m j)
  have hlive : ∀ k ≤ i, cutoff < A.perimLargest m k := by
    have H := retainedRootAtPeel_at_largest_index (m := m) A hA cutoff i
    change retainedRootAtPeel A m cutoff (A.distSeq m EdgePeelingAlgorithm.pickLargest i).1 = _ at H
    rw [hi] at H
    split at H
    · rename_i h; exact h.1
    · have hnone : retainedRootAtPeel A m cutoff r = none := H
      have hh := retainedRootAtPeel_none_of_le hr hnone
      rw [hroot] at hh
      contradiction
  have Hlarge : cutoff < A.perimLargest m (i + 1) ∧
      (cutoff : ℝ) + 1 < (A.perimLargest m i : ℝ) - A.perimLargest m (i + 1) := by
    cases o with
    | discovery k =>
      obtain ⟨d', cy', hd', hc', hdc', hf⟩ := realizedLetter_peel_data (show
        RealizedLetter (m := m) A j (cy.length / 2) (cy.length / 2 + k) (.discovery k) from ho)
      have hd' := Option.some.inj (hd.symm.trans hd')
      subst d'
      have hcy := P66.frontier_hole_eq_of_common_dart hF hcj hc' hdc hdc'
      subst cy'
      obtain ⟨c, e, h, _, _⟩ := hTwo
      rw [peelHole, ite_eq_right hf] at h
      have H := congrArg List.length h
      simp at H
    | gluing a b =>
      obtain ⟨hp, hl⟩ := ho
      obtain ⟨d', cy', hd', hc', hdc', hf, hA, hB⟩ := realizedLetter_peel_data hl
      have hd' := Option.some.inj (hd.symm.trans hd')
      subst d'
      have hcy := P66.frontier_hole_eq_of_common_dart hF hcj hc' hdc hdc'
      subst cy'
      simp only [ite_true] at hA hB
      obtain ⟨c, e, h, hc, he⟩ := hTwo
      rw [peelHole_eq_gluingDaughters hf] at h
      have hfront : gluingFront d cy ≠ [] := by
        intro hz
        by_cases hw : gluingBack d cy = [] <;> simp [hz, hw] at h
      have hback : gluingBack d cy ≠ [] := by
        intro hz
        by_cases hw : gluingFront d cy = [] <;> simp [hz, hw] at h
      have hlists : [gluingFront d cy, gluingBack d cy] = [c, e] := by
        simpa [hfront, hback] using h
      have hj := List.cons.inj hlists
      have hmin : cutoff < min a b := by
        rw [lt_min_iff]
        have hfront' : cutoff < (gluingFront d cy).length / 2 := hj.1.symm ▸ hc
        have hback' : cutoff < (gluingBack d cy).length / 2 := (List.cons.inj hj.2).1.symm ▸ he
        omega
      have hright : A.perimLargest m (i + 1) = max a b := by
        simpa only [P66.OrderedPeel.keepLargest] using hnext
      rw [hright, hprev, hp]
      refine ⟨hmin.trans_le ((min_le_left _ _).trans (le_max_left _ _)), ?_⟩
      have hsum : ((min a b : ℕ) : ℝ) + (max a b : ℕ) = (a : ℝ) + b := by exact_mod_cast min_add_max a b
      have H : (cutoff : ℝ) < (min a b : ℕ) := by exact_mod_cast hmin
      push_cast
      push_cast at hsum H
      linarith
  refine ⟨i, fun k hk => ?_, Hlarge.2, congrArg (fun z : ℕ × Option (List m.Dart) => z.1)
    (distSeq_succ_of_first A m EdgePeelingAlgorithm.pickLargest hi hr hd hdc hpre)⟩
  rcases Nat.le_succ_iff_eq_or_le.mp hk with rfl | hk
  · exact Hlarge.1
  · exact hlive k hk

/-- Any proper address certifies that the root has undergone a retained
split on the largest watch and has retired from the frontier. -/
theorem exists_watchRetainedSplit_and_root_retired_of_retained_nonroot {m : BMap} [Finite m.Dart]
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {cutoff n : ℕ} {a : List Bool}
    (ha : a ≠ []) {cy : List m.Dart} (hc : (cy, some a) ∈ retainedAddresses A m cutoff n)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {v : ℝ≥0} (hv : 0 < v) :
    retainedRootAtPeel A m cutoff n = none ∧
      ∃ i : ℕ, (A.distSeq m EdgePeelingAlgorithm.pickLargest (i + 1)).1 ≤ n ∧
      WatchRetainedSplit (((cutoff : ℝ) + 1) / ℓ) ((cutoff : ℝ) / ℓ)
        (meshPath v (fun k => (A.perimLargest m k : ℝ) / ℓ)) ((i + 1 : ℕ) / v) := by
  let G (n : ℕ) := retainedRootAtPeel A m cutoff n = none ∧ ∃ i, (A.distSeq m EdgePeelingAlgorithm.pickLargest (i + 1)).1 ≤ n ∧
    (∀ k ≤ i + 1, cutoff < A.perimLargest m k) ∧
      (cutoff : ℝ) + 1 < (A.perimLargest m i : ℝ) - A.perimLargest m (i + 1)
  have H (n : ℕ) (cy : List m.Dart) (a : List Bool) (ha : a ≠ [])
      (hc : (cy, some a) ∈ retainedAddresses A m cutoff n) : G n := by
    induction n generalizing cy a with
    | zero =>
      by_cases h : cutoff < m.boundary.length / 2 <;> simp [retainedAddresses, h, ha] at hc
    | succ n ih =>
      have hmono : G n → G (n + 1) := fun ⟨hroot, i, hi, hs⟩ =>
        ⟨retainedRootAtPeel_none_of_le (Nat.le_succ _) hroot, i, hi.trans (Nat.le_succ _), hs⟩
      cases hd : A.next m (A.explore m n) with
      | none => exact hmono (ih cy a ha (by simpa only [retainedAddresses, hd] using hc))
      | some d =>
        rw [retainedAddresses, hd, List.mem_flatMap] at hc
        obtain ⟨⟨c, o⟩, hco, hmem⟩ := hc
        dsimp only at hmem
        by_cases hdc : d ∈ c
        · rw [ite_eq_left hdc] at hmem
          obtain ⟨u, rfl, _⟩ := prefix_of_mem_labelCutoffDaughters hmem
          by_cases hu : u = []
          · subst u
            have hroot := (mem_retainedAddresses_root_iff A m cutoff n c).mp hco
            have hTwo := two_large_of_nonroot_daughter (peelHole_length_le_two ..) ha hmem
            obtain ⟨i, hi, hi', ht⟩ := two_large_step_of_retainedRoot A hA hroot hd hdc hTwo
            obtain ⟨l, r, hTwo, hl, hr⟩ := hTwo
            have hz : retainedRootAtPeel A m cutoff (n + 1) = none := by
              simp [retainedRootAtPeel, hroot, hd, hdc, hTwo, hl, hr]
            exact ⟨hz, i, ht.le, hi, hi'⟩
          · exact hmono (ih c u hu hco)
        · rw [ite_eq_right hdc, List.mem_singleton] at hmem
          exact hmono (ih cy a ha (hmem.symm ▸ hco))
  obtain ⟨hroot, i, hi, hprefix, hdrop⟩ := H n cy a ha hc
  refine ⟨hroot, i, hi, ?_, ?_⟩
  · let t : ℝ≥0 := (i + 1 : ℕ) / v
    have ht : 0 < t := div_pos (by positivity) hv
    have hgrid : v * t = (i + 1 : ℕ) := mul_div_cancel₀ _ hv.ne'
    change _ < drop (meshPath v (fun k => (A.perimLargest m k : ℝ) / ℓ)) t
    rw [drop, leftLim_meshPath hv ht, meshPath, hgrid, Nat.ceil_natCast,
      Nat.floor_natCast, Nat.add_sub_cancel, ← sub_div]
    exact (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hℓ)).mpr hdrop
  · apply (mesh_prefix_iff hv).mpr
    rw [mul_div_cancel₀ _ hv.ne', Nat.floor_natCast]
    intro k hk
    exact (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hℓ)).mpr (by exact_mod_cast hprefix k hk)


/-- A proper retained address can only appear after a retained root
split on the largest watch. -/
theorem exists_watchRetainedSplit_of_retained_nonroot {m : BMap} [Finite m.Dart]
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive) {cutoff n : ℕ} {a : List Bool}
    (ha : a ≠ []) {cy : List m.Dart} (hc : (cy, some a) ∈ retainedAddresses A m cutoff n)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {v : ℝ≥0} (hv : 0 < v) :
    ∃ i : ℕ, (A.distSeq m EdgePeelingAlgorithm.pickLargest (i + 1)).1 ≤ n ∧
      WatchRetainedSplit (((cutoff : ℝ) + 1) / ℓ) ((cutoff : ℝ) / ℓ)
        (meshPath v (fun k => (A.perimLargest m k : ℝ) / ℓ)) ((i + 1 : ℕ) / v) :=
  (exists_watchRetainedSplit_and_root_retired_of_retained_nonroot A hA ha hc hℓ hv).2

private theorem largest_layerWatchStart_time_le_firstSettled {m : BMap} [Finite m.Dart]
    {r n : ℕ} (hn : FirstSettled m r n) :
    (layerAlgorithm.distSeq m EdgePeelingAlgorithm.pickLargest
      (layerWatchStart m EdgePeelingAlgorithm.pickLargest r)).1 ≤ n := by
  let pick := @EdgePeelingAlgorithm.pickLargest m.Dart
  let S := layerAlgorithm.distSeq m pick
  let k := layerWatchStart m pick r
  have H := layerWatchStart_spec (P63.finite_hasFiniteApproximants m) pick
    (fun _ _ => List.mem_of_find?_eq_some) r
  suffices hh : ∀ i ≤ k, (S i).1 ≤ n by exact hh k le_rfl
  intro i hi
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hik : i < k := Nat.lt_of_succ_le hi
    obtain ⟨s, b, a, hs, ha, hr⟩ := H.2 i hik
    have hs' : s ≤ n := by
      have hh := ih hik.le
      rw [show S i = (s, some b) from hs] at hh
      exact hh
    have hm := P66.distSeq_some_mem_holes layerAlgorithm m pick (fun h => List.mem_of_find?_eq_some h) i hs
    have hex := P66.exists_peel_on_hole_of_finite layerAlgorithm layerAlgorithm_exhaustive m hm
    obtain ⟨hstart, d, hdc, hd⟩ := Nat.find_spec hex
    have hfirst (t : ℕ) (ht : s ≤ t) (ht' : t < Nat.find hex) (b' : m.Dart) (hb : b' ∈ b) :
        layerAlgorithm.next m (layerAlgorithm.explore m t) ≠ some b' :=
      fun hbad => ht'.not_ge (Nat.find_min' hex ⟨ht, b', hb, hbad⟩)
    have hlt : Nat.find hex < n := by
      by_contra! hle
      have hb := P66.mem_holes_of_unpeeled layerAlgorithm m hs' hm
        (fun t ht ht' => hfirst t ht (ht'.trans_le hle))
      have F := valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m n)
      have hh := exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m
        (P63.finite_hasFiniteApproximants m) n _ (F.right_side b hb a ha))
      have h := hn.1 b hb a ha
      rw [hh] at h
      exact hr.not_ge (WithTop.coe_le_coe.mp h)
    rw [show S (i + 1) = _ from distSeq_succ_of_first layerAlgorithm m pick hs hstart hd hdc hfirst]
    exact Nat.succ_le_of_lt hlt

/-- At the global settled frontier, the ordinary depth-zero cycle
equals the stopped largest watch at the corresponding layer index. -/
theorem retainedRootAtPeel_eq_at_largest_layerWatchStart {m : BMap} [Finite m.Dart]
    {r n : ℕ} (hn : FirstSettled m r n) (cutoff : ℕ) :
    let i := layerWatchStart m EdgePeelingAlgorithm.pickLargest r
    let j := (layerAlgorithm.distSeq m EdgePeelingAlgorithm.pickLargest i).1
    retainedRootAtPeel layerAlgorithm m cutoff n = retainedRootAtPeel layerAlgorithm m cutoff j := by
  dsimp only
  let pick := @EdgePeelingAlgorithm.pickLargest m.Dart
  let i := layerWatchStart m pick r
  let S := layerAlgorithm.distSeq m pick i
  have hle : S.1 ≤ n := largest_layerWatchStart_time_le_firstSettled hn
  have hroot := retainedRootAtPeel_at_largest_index (m := m) layerAlgorithm layerAlgorithm_exhaustive cutoff i
  dsimp only at hroot
  change retainedRootAtPeel layerAlgorithm m cutoff n = retainedRootAtPeel layerAlgorithm m cutoff S.1
  cases hcase : retainedRootAtPeel layerAlgorithm m cutoff S.1 with
  | none => exact retainedRootAtPeel_none_of_le hle hcase
  | some b =>
    have hcycle : S.2 = some b := by
      change retainedRootAtPeel layerAlgorithm m cutoff S.1 = _ at hroot
      rw [hcase] at hroot
      split at hroot
      · exact hroot.symm
      · contradiction
    have H := layerWatchStart_spec (P63.finite_hasFiniteApproximants m) pick
      (fun _ _ => List.mem_of_find?_eq_some) r
    exact retainedRootAtPeel_eq_of_no_own_peels hle hcase
      (fun t _ ht e he hnext =>
        ((peel_before_firstSettled_iff (P63.finite_hasFiniteApproximants m) hn hnext).mp ht).ne
          (H.1 b hcycle e he))

/-- The actual ordinary depth-zero address is exactly inverse
sampling of the stopped peeling mesh. -/
theorem retainedLabelAt_root_eq_sampled_stoppedMesh {m : BMap} [Finite m.Dart]
    {ℓ cutoff r : ℕ} (hℓ : 0 < ℓ) {rate : ℝ≥0} {t : ℝ≥0}
    (hr : ⌊rate * t⌋₊ = r) :
    retainedLabelAt ℓ cutoff r m [] =
      sampledPath rate (layerWatchHeight m EdgePeelingAlgorithm.pickLargest)
        (stoppedMeshValues ((cutoff + 1 : ℝ) / ℓ) ((cutoff : ℝ) / ℓ)
          (fun i => (layerAlgorithm.perimLargest m i : ℝ) / ℓ)) t := by
  let pick := @EdgePeelingAlgorithm.pickLargest m.Dart
  let P := layerAlgorithm.perimLargest m
  let S := layerAlgorithm.distSeq m pick
  let U := stoppedMeshValues ((cutoff + 1 : ℝ) / ℓ) ((cutoff : ℝ) / ℓ)
    (fun i => (P i : ℝ) / ℓ)
  let k := layerWatchStart m pick r
  have hpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hu : ∀ i, (S i).2 = none → U i = 0 := by
    intro i hi
    have hz : P i = 0 := by
      change ((S i).2.map List.length).getD 0 / 2 = 0
      rw [hi]
      simp
    simp [U, stoppedMeshValues, hz]
  obtain ⟨n, hn⟩ := exists_firstSettled m (P63.finite_hasFiniteApproximants m) r
  rw [retainedLabelAt_root_of_firstSettled hn, retainedRootAtPeel_eq_at_largest_layerWatchStart hn]
  change ((retainedRootAtPeel layerAlgorithm m cutoff (S k).1).map
    (fun cy => (cy.length : ℝ) / 2 / ℓ)).getD 0 =
      sampledPath rate (layerWatchHeight m pick) U t
  rw [sampledPath_layerWatchHeight (P63.finite_hasFiniteApproximants m) pick
    (fun _ _ => List.mem_of_find?_eq_some) U hu, hr]
  change _ = U k
  rw [retainedRootAtPeel_at_largest_index layerAlgorithm layerAlgorithm_exhaustive]
  let good := (∀ j ≤ k, cutoff < P j) ∧ (∀ j < k, (P j : ℝ) - P (j + 1) ≤ cutoff + 1)
  have he : good ↔
      (∀ j ≤ k, (cutoff : ℝ) / ℓ < (P j : ℝ) / ℓ) ∧
        ∀ j < k, (P j : ℝ) / ℓ - (P (j + 1) : ℝ) / ℓ ≤ (cutoff + 1 : ℝ) / ℓ := by
    simp only [← sub_div, div_lt_div_iff_of_pos_right hpos, div_le_div_iff_of_pos_right hpos, Nat.cast_lt]
    rfl
  change ((if good then (S k).2 else none).map (fun cy => (cy.length : ℝ) / 2 / ℓ)).getD 0 = U k
  unfold U stoppedMeshValues
  by_cases hg : good
  · rw [ite_eq_left hg, ite_eq_left (he.mp hg)]
    cases hs : S k with
    | mk j o =>
      cases o with
      | none =>
        have hz : P k = 0 := by
          change ((S k).2.map List.length).getD 0 / 2 = 0
          rw [hs]; simp
        exact (Nat.not_lt_zero cutoff (hz ▸ hg.1 k le_rfl)).elim
      | some cy =>
        have hcy := P66.distSeq_some_mem_holes layerAlgorithm m pick (fun h => List.mem_of_find?_eq_some h) k hs
        obtain ⟨p, hp⟩ := cutRootedMap_even_perimeter
          (frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m j)) hcy
        rw [cutRootedMap_perimeter] at hp
        have hpk : P k = cy.length / 2 := by
          change ((S k).2.map List.length).getD 0 / 2 = _
          rw [hs]
          rfl
        have hlen : cy.length = 2 * p := by omega
        simp only [Option.map_some, Option.getD_some, hpk, hlen, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
          Nat.cast_mul, Nat.cast_ofNat]
        ring
  · rw [ite_eq_right hg, ite_eq_right (fun hs => hg (he.mpr hs))]
    rfl

theorem tendsto_normalized_cutoff_thresholds {p : ℕ → ℕ}
    (hp : ∀ n, 0 < p n) (hpInf : Tendsto p atTop atTop) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n => (perimeterCutoff b (p n) : ℝ) / p n) atTop (𝓝 b) ∧
      Tendsto (fun n => ((perimeterCutoff b (p n) : ℝ) + 1) / p n) atTop (𝓝 b) := by
  have hpR : Tendsto (fun n => (p n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hpInf
  have hsmall : Tendsto (fun n => (1 : ℝ) / p n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hpR
  have h₁ (n : ℕ) : (perimeterCutoff b (p n) : ℝ) / p n ≤ b :=
    (div_le_iff₀ (Nat.cast_pos.mpr (hp n))).mpr (perimeterCutoff_le hb.le _)
  have h₂ (n : ℕ) : b ≤ ((perimeterCutoff b (p n) : ℝ) + 1) / p n :=
    (le_div_iff₀ (Nat.cast_pos.mpr (hp n))).mpr (Nat.lt_floor_add_one _).le
  have H (n : ℕ) :
      ((perimeterCutoff b (p n) : ℝ) + 1) / p n = (perimeterCutoff b (p n) : ℝ) / p n + 1 / p n :=
    add_div _ _ _
  have hlo : Tendsto (fun n => b - (1 : ℝ) / p n) atTop (𝓝 b) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := b)).sub hsmall
  have hhi : Tendsto (fun n => b + (1 : ℝ) / p n) atTop (𝓝 b) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := b)).add hsmall
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds ?_ h₁,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi h₂ ?_⟩
  · intro n
    linarith [h₂ n, H n]
  · intro n
    linarith [h₁ n, H n]

/-- At varying positive cutoffs the actual stopped root coupling
only needs the calibrated clock and the continuous endpoint bound. -/
theorem j1Tendsto_retainedLabelPathAt_root_of_coupled_largest_at_positive_cutoffs
    (θ : ℝ) {p : ℕ → ℕ} (hp : ∀ n, 0 < p n) (hpInf : Tendsto p atTop atTop)
    (m : ℕ → BMap) [∀ n, Finite (m n).Dart] (K : ℕ → ℕ)
    {a : ℕ → ℝ≥0} (ha : Tendsto a atTop atTop) (ha₀ : ∀ n, 0 < a n)
    {g : ℝ≥0 → ℝ} (hg : IsCadlag g) {ζ B : ℝ≥0∞} {clock : ℝ≥0 → ℝ≥0}
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g) (hstart : b < g 0) :
    Tendsto (fun n => (K n : ℝ) / p n) atTop (𝓝 b) →
    let c (n : ℕ) := ((p n : ℝ) ^ (θ - 1)).toNNReal
    let h (n : ℕ) := layerWatchHeight (m n) EdgePeelingAlgorithm.pickLargest
    let u (n i : ℕ) := (layerAlgorithm.perimLargest (m n) i : ℝ) / p n
    Tendsto c atTop atTop →
    J1Tendsto (fun n => meshPath (a n) (u n)) g →
    (∀ T ∈ beforeAbsorption ζ, TendstoUniformlyOn
      (fun n => meshPath (a n) (fun j => (h n j : ℝ≥0) / c n)) clock atTop (Iic T)) →
    ContinuousOn clock (beforeAbsorption ζ) → clock 0 = 0 →
    StrictMonoOn clock (beforeAbsorption ζ) → IsClockEndpoint ζ B clock →
    (B < ⊤ → SmallBeforeAbsorption ζ g) →
    J1Tendsto (fun n t => retainedLabelPathAt θ (K n) (p n) (m n) t [])
      (inverseClockPath ζ clock (fun t =>
        if (t : ℝ≥0∞) < watchRetainedStop b b g then g t else 0)) := by
  intro hv c h u hc hu hclock hcc hc₀ hcm hB hEnd
  have H0 : Tendsto (fun n => (1 : ℝ) / p n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1 |>.comp hpInf
  have hd : Tendsto (fun n => ((K n : ℝ) + 1) / p n) atTop (𝓝 b) := by
    simpa only [add_div, add_zero] using hv.add H0
  have hm (n : ℕ) : Monotone (h n) :=
    layerWatchHeight_monotone (P63.finite_hasFiniteApproximants (m n))
      EdgePeelingAlgorithm.pickLargest (fun _ _ => List.mem_of_find?_eq_some)
  have H (n : ℕ) (t : ℝ≥0) :
      retainedLabelPathAt θ (K n) (p n) (m n) t [] =
        sampledPath (c n) (h n) (stoppedMeshValues
          (((K n : ℝ) + 1) / p n) ((K n : ℝ) / p n) (u n)) t := by
    refine retainedLabelAt_root_eq_sampled_stoppedMesh (hp n) ?_
    change ⌊((c n * t : ℝ≥0) : ℝ)⌋₊ = _
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  simp_rw [H]
  exact j1Tendsto_sampledPath_stoppedMeshValues_of_positive_cutoff ha hc ha₀ hm hg hu hclock hcc hc₀ hcm hB
    hEnd hb hreg hstart (fun n => div_pos (by positivity) (Nat.cast_pos.mpr (hp n))) hd hv

/-- On a coupled ordinary peeling watch with the reciprocal-clock
and absorption estimates, the actual settled depth-zero path
converges to the inverse-clock sample of the stopped limit watch. -/
theorem j1Tendsto_retainedLabelPathAt_root_of_coupled_largest_at_cutoffs
    (θ : ℝ) {p : ℕ → ℕ} (hp : ∀ n, 0 < p n) (hpInf : Tendsto p atTop atTop)
    (m : ℕ → BMap) [∀ n, Finite (m n).Dart] (K : ℕ → ℕ)
    {a : ℕ → ℝ≥0} (ha : Tendsto a atTop atTop) (ha₀ : ∀ n, 0 < a n)
    {g : ℝ≥0 → ℝ} (hg : IsCadlag g) {ζ B : ℝ≥0∞} {clock : ℝ≥0 → ℝ≥0}
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g) (hstart : b < g 0) :
    Tendsto (fun n => (K n : ℝ) / p n) atTop (𝓝 b) →
    let c (n : ℕ) := ((p n : ℝ) ^ (θ - 1)).toNNReal
    let h (n : ℕ) := layerWatchHeight (m n) EdgePeelingAlgorithm.pickLargest
    let u (n i : ℕ) := (layerAlgorithm.perimLargest (m n) i : ℝ) / p n
    Tendsto c atTop atTop →
    J1Tendsto (fun n => meshPath (a n) (u n)) g →
    (∀ T ∈ beforeAbsorption ζ, TendstoUniformlyOn
      (fun n => meshPath (a n) (fun j => (h n j : ℝ≥0) / c n)) clock atTop (Iic T)) →
    ContinuousOn clock (beforeAbsorption ζ) → clock 0 = 0 →
    StrictMonoOn clock (beforeAbsorption ζ) → IsClockEndpoint ζ B clock →
    SmallAfterEntrance u → (B < ⊤ → SmallBeforeAbsorption ζ g) →
    J1Tendsto (fun n t => retainedLabelPathAt θ (K n) (p n) (m n) t [])
      (inverseClockPath ζ clock (fun t =>
        if (t : ℝ≥0∞) < watchRetainedStop b b g then g t else 0)) := by
  intro hv c h u hc hu hclock hcc hc₀ hcm hB _ hEnd
  exact j1Tendsto_retainedLabelPathAt_root_of_coupled_largest_at_positive_cutoffs
    θ hp hpInf m K ha ha₀ hg hb hreg hstart hv hc hu hclock hcc hc₀ hcm hB hEnd

/-- The fixed fractional cutoff is the special case used for the
initial ordinary map. -/
theorem j1Tendsto_retainedLabelPathAt_root_of_coupled_largest
    (θ : ℝ) {p : ℕ → ℕ} (hp : ∀ n, 0 < p n) (hpInf : Tendsto p atTop atTop)
    (m : ℕ → BMap) [∀ n, Finite (m n).Dart]
    {a : ℕ → ℝ≥0} (ha : Tendsto a atTop atTop) (ha₀ : ∀ n, 0 < a n)
    {g : ℝ≥0 → ℝ} (hg : IsCadlag g) {ζ B : ℝ≥0∞} {clock : ℝ≥0 → ℝ≥0}
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g) (hstart : b < g 0) :
    let c (n : ℕ) := ((p n : ℝ) ^ (θ - 1)).toNNReal
    let h (n : ℕ) := layerWatchHeight (m n) EdgePeelingAlgorithm.pickLargest
    let u (n i : ℕ) := (layerAlgorithm.perimLargest (m n) i : ℝ) / p n
    Tendsto c atTop atTop →
    J1Tendsto (fun n => meshPath (a n) (u n)) g →
    (∀ T ∈ beforeAbsorption ζ, TendstoUniformlyOn
      (fun n => meshPath (a n) (fun j => (h n j : ℝ≥0) / c n)) clock atTop (Iic T)) →
    ContinuousOn clock (beforeAbsorption ζ) → clock 0 = 0 →
    StrictMonoOn clock (beforeAbsorption ζ) → IsClockEndpoint ζ B clock →
    SmallAfterEntrance u → (B < ⊤ → SmallBeforeAbsorption ζ g) →
    J1Tendsto (fun n t => retainedLabelPathAt θ (perimeterCutoff b (p n)) (p n) (m n) t [])
      (inverseClockPath ζ clock (fun t =>
        if (t : ℝ≥0∞) < watchRetainedStop b b g then g t else 0)) := by
  intro c h u hc hu hclock hcc hc₀ hcm hB hsmall hEnd
  exact j1Tendsto_retainedLabelPathAt_root_of_coupled_largest_at_cutoffs θ hp hpInf m
    (fun n => perimeterCutoff b (p n)) ha ha₀ hg hb hreg hstart
    (tendsto_normalized_cutoff_thresholds hp hpInf hb).1 hc hu hclock hcc hc₀ hcm hB hsmall hEnd

/-- The inherited integer cutoff is expressed in the restarted
daughter's units by dividing the original fraction by its limiting
relative birth size. -/
theorem tendsto_inherited_cutoff_at_daughter_size {ℓ p : ℕ → ℕ}
    (hℓ : ∀ n, 0 < ℓ n) (hℓInf : Tendsto ℓ atTop atTop)
    {b x : ℝ} (hb : 0 < b) (hx : 0 < x)
    (hsize : Tendsto (fun n => (p n : ℝ) / ℓ n) atTop (𝓝 x)) :
    Tendsto (fun n => (perimeterCutoff b (ℓ n) : ℝ) / p n) atTop (𝓝 (b / x)) := by
  have H := (tendsto_normalized_cutoff_thresholds hℓ hℓInf hb).1.div hsize hx.ne'
  refine H.congr' ?_
  filter_upwards [hsize.eventually (Ioi_mem_nhds hx)] with n hn
  have hpn : (p n : ℝ) ≠ 0 := by
    intro he
    simp [he] at hn
  have hln : (ℓ n : ℝ) ≠ 0 := by exact_mod_cast (hℓ n).ne'
  change ((perimeterCutoff b (ℓ n) : ℝ) / ℓ n) / ((p n : ℝ) / ℓ n) =
    (perimeterCutoff b (ℓ n) : ℝ) / p n
  field_simp

/-- A large drop with a surviving continuation exposes both actual
retained children of the root at the matched ambient peel. -/
theorem exists_retained_root_split_sizes_of_largest_drop
    {m : BMap} [Finite m.Dart] {A : EdgePeelingAlgorithm}
    {cutoff i r j : ℕ} {cy : List m.Dart} {d : m.Dart}
    (hi : A.distSeq m EdgePeelingAlgorithm.pickLargest i = (r, some cy))
    (hr : r ≤ j) (hd : A.next m (A.explore m j) = some d) (hdc : d ∈ cy)
    (hfirst : ∀ t, r ≤ t → t < j → ∀ e ∈ cy, A.next m (A.explore m t) ≠ some e)
    (hroot : retainedRootAtPeel A m cutoff j = some cy)
    (hdrop : (cutoff : ℝ) + 1 < (A.perimLargest m i : ℝ) - A.perimLargest m (i + 1)) :
    ∃ j₀ j₁, RetainedSplitSlot A cutoff [] false m (j + 1) j₀ ∧
      RetainedSplitSlot A cutoff [] true m (j + 1) j₁ ∧ j₀ ≠ j₁ ∧
      (((A.explore m (j + 1)).holes[j₀]?).map fun c => c.length / 2) =
        some (A.perimLargest m (i + 1)) ∧
      (((A.explore m (j + 1)).holes[j₁]?).map fun c => c.length / 2) =
        some (A.perimLargest m i - A.perimLargest m (i + 1) - 1) := by
  have hc := P66.distSeq_some_mem_holes A m _ (fun h => List.mem_of_find?_eq_some h) i hi
  have hcj := P66.mem_holes_of_unpeeled A m hr hc hfirst
  obtain ⟨o, ho⟩ := P66.exists_orderedPeel hd hcj hdc
  have he := ho.perimLargest_succ hi hr hd hdc hfirst
  have hprev : A.perimLargest m i = cy.length / 2 := by
    simp [EdgePeelingAlgorithm.perimLargest, EdgePeelingAlgorithm.distHalfPerim, hi]
  have hF := frontier_of_reachable (perimeter_pos m) (explore_reachable A m j)
  cases o with
  | discovery k =>
    rw [he, P66.OrderedPeel.keepLargest, hprev, Nat.cast_add] at hdrop
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) cutoff]
  | gluing a b =>
    obtain ⟨hp, hl⟩ := ho
    obtain ⟨d', cy', hd', hc', hdc', hf, ha, hb⟩ := realizedLetter_peel_data hl
    have hd' := Option.some.inj (hd.symm.trans hd')
    subst d'
    have hcy := P66.frontier_hole_eq_of_common_dart hF hcj hc' hdc hdc'
    subst cy'
    have hD : (A.perimLargest m i : ℝ) - A.perimLargest m (i + 1) = ((min a b : ℕ) : ℝ) + 1 := by
      rw [he, P66.OrderedPeel.keepLargest, hprev, hp]
      have hsum : ((min a b : ℕ) : ℝ) + (max a b : ℕ) = (a : ℝ) + b := by exact_mod_cast min_add_max a b
      push_cast at hsum ⊢
      linarith
    have hmin : cutoff < min a b := by
      rw [hD, add_lt_add_iff_right, Nat.cast_lt] at hdrop
      exact hdrop
    have ha' : cutoff < (gluingFront d cy).length / 2 := by
      simp only [ite_true] at ha
      have hh := hmin.trans_le (min_le_left _ _)
      omega
    have hb' : cutoff < (gluingBack d cy).length / 2 := by
      simp only [ite_true] at hb
      have hh := hmin.trans_le (min_le_right _ _)
      omega
    have hs : peelHole (A.explore m j).faces d (after d cy) = [gluingFront d cy, gluingBack d cy] := by
      have h₀ : gluingFront d cy ≠ [] := fun h => by simp [h] at ha'
      have h₁ : gluingBack d cy ≠ [] := fun h => by simp [h] at hb'
      rw [peelHole_eq_gluingDaughters hf]
      simp [h₀, h₁]
    obtain ⟨j₀, j₁, hs₀, hs₁, hne, hsize₀, hsize₁⟩ :=
      exists_retainedSplitSlot_sizes_of_two_daughters hd hdc
        ((mem_retainedAddresses_root_iff A m cutoff j cy).mpr hroot) hs ha' hb'
    have hright : A.perimLargest m (i + 1) = max a b := by
      simpa only [P66.OrderedPeel.keepLargest] using he
    have hleft : A.perimLargest m i - A.perimLargest m (i + 1) - 1 = min a b := by
      rw [hright, hprev, hp]
      have hsum := min_add_max a b
      omega
    simp only [ite_true] at ha hb
    have ha₂ : (gluingFront d cy).length / 2 = a := by omega
    have hb₂ : (gluingBack d cy).length / 2 = b := by omega
    exact ⟨j₀, j₁, hs₀, hs₁, hne,
      by simpa only [hright, ha₂, hb₂] using hsize₀,
      by simpa only [hleft, ha₂, hb₂] using hsize₁⟩

/-- The first watched split with both sides above the cutoff has two retained slots. -/
theorem exists_retained_root_split_slots_of_largest_drop
    {m : BMap} [Finite m.Dart] {A : EdgePeelingAlgorithm}
    {cutoff i r j : ℕ} {cy : List m.Dart} {d : m.Dart}
    (hi : A.distSeq m EdgePeelingAlgorithm.pickLargest i = (r, some cy))
    (hr : r ≤ j) (hd : A.next m (A.explore m j) = some d) (hdc : d ∈ cy)
    (hfirst : ∀ t, r ≤ t → t < j → ∀ e ∈ cy, A.next m (A.explore m t) ≠ some e)
    (hroot : retainedRootAtPeel A m cutoff j = some cy)
    (hdrop : (cutoff : ℝ) + 1 < (A.perimLargest m i : ℝ) - A.perimLargest m (i + 1)) :
    ∃ j₀ j₁, RetainedSplitSlot A cutoff [] false m (j + 1) j₀ ∧
      RetainedSplitSlot A cutoff [] true m (j + 1) j₁ ∧ j₀ ≠ j₁ := by
  obtain ⟨j₀, j₁, h₀, h₁, hne, _, _⟩ :=
    exists_retained_root_split_sizes_of_largest_drop hi hr hd hdc hfirst hroot hdrop
  exact ⟨j₀, j₁, h₀, h₁, hne⟩

/-- Apply the first-split test on a coupled mesh to the actual retained
children of the ordinary map. -/
private theorem exists_retained_root_split_sizes_and_first_peel
    {m : BMap} [Finite m.Dart] {A : EdgePeelingAlgorithm} (hA : A.IsExhaustive)
    {cutoff ℓ : ℕ} (hℓ : 0 < ℓ) {a t : ℝ≥0} (ha : 0 < a)
    (hs : WatchRetainedSplit (((cutoff : ℝ) + 1) / ℓ) ((cutoff : ℝ) / ℓ)
      (meshPath a (fun i => (A.perimLargest m i : ℝ) / ℓ)) t)
    (hfirst : ∀ s < t, ¬ WatchRetainedSplit (((cutoff : ℝ) + 1) / ℓ) ((cutoff : ℝ) / ℓ)
      (meshPath a (fun i => (A.perimLargest m i : ℝ) / ℓ)) s) :
    let i := ⌈a * t⌉₊ - 1
    ∃ r j cy d, A.distSeq m EdgePeelingAlgorithm.pickLargest i = (r, some cy) ∧ r ≤ j ∧
      A.next m (A.explore m j) = some d ∧ d ∈ cy ∧
      (∀ k, r ≤ k → k < j → ∀ e ∈ cy, A.next m (A.explore m k) ≠ some e) ∧
      A.distSeq m EdgePeelingAlgorithm.pickLargest (i + 1) =
        (j + 1, EdgePeelingAlgorithm.pickLargest (peelHole (A.explore m j).faces d (after d cy))) ∧
      ∃ j₀ j₁, RetainedSplitSlot A cutoff [] false m (j + 1) j₀ ∧
        RetainedSplitSlot A cutoff [] true m (j + 1) j₁ ∧ j₀ ≠ j₁ ∧
        (((A.explore m (j + 1)).holes[j₀]?).map fun c => c.length / 2) =
          some (A.perimLargest m (i + 1)) ∧
        (((A.explore m (j + 1)).holes[j₁]?).map fun c => c.length / 2) =
          some (A.perimLargest m i - A.perimLargest m (i + 1) - 1) := by
  intro i
  have hℓ' : 0 < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  obtain ⟨H, H', hd⟩ := first_mesh_retainedSplit_prefix ha (by positivity) hs hfirst
  have hP (k : ℕ) (hk : k ≤ i) : cutoff < A.perimLargest m k :=
    Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hℓ').mp (H k (hk.trans (Nat.le_succ i))))
  have hP' (k : ℕ) (hk : k < i) : (A.perimLargest m k : ℝ) - A.perimLargest m (k + 1) ≤ cutoff + 1 := by
    have Hk := H' k hk
    rwa [← sub_div, div_le_div_iff_of_pos_right hℓ'] at Hk
  rw [← sub_div, div_lt_div_iff_of_pos_right hℓ'] at hd
  cases hS : A.distSeq m EdgePeelingAlgorithm.pickLargest i with
  | mk r cy =>
    cases cy with
    | none =>
      have hi : A.perimLargest m i = 0 := by
        simp [EdgePeelingAlgorithm.perimLargest, EdgePeelingAlgorithm.distHalfPerim, hS]
      exact (Nat.not_lt_zero cutoff (hi ▸ hP i le_rfl)).elim
    | some cy =>
      have hroot := retainedRootAtPeel_at_largest_index (m := m) A hA cutoff i
      dsimp only at hroot
      rw [ite_eq_left ⟨hP, hP'⟩, hS] at hroot
      have hmem := P66.distSeq_some_mem_holes A m _ (fun h => List.mem_of_find?_eq_some h) i hS
      have hex := P66.exists_peel_on_hole_of_finite A hA m hmem
      obtain ⟨hj, d, hdc, hnext⟩ := Nat.find_spec hex
      have hbefore (t : ℕ) (htr : r ≤ t) (htj : t < Nat.find hex) (e : m.Dart)
          (hmem : e ∈ cy) (hpeel : A.next m (A.explore m t) = some e) : False :=
        htj.not_ge (Nat.find_min' hex ⟨htr, e, hmem, hpeel⟩)
      have hr := retainedRootAtPeel_eq_of_no_own_peels hj hroot hbefore
      exact ⟨r, Nat.find hex, cy, d, rfl, hj, hnext, hdc, hbefore,
        distSeq_succ_of_first A m _ hS hj hnext hdc hbefore,
        exists_retained_root_split_sizes_of_largest_drop hS hj hnext hdc hbefore hr hd⟩

/-- The matched first mesh split gives both child slots and their sizes. -/
theorem exists_retained_root_split_sizes_of_first_mesh_split
    {m : BMap} [Finite m.Dart] {A : EdgePeelingAlgorithm} (hA : A.IsExhaustive)
    {cutoff ℓ : ℕ} (hℓ : 0 < ℓ) {a t : ℝ≥0} (ha : 0 < a)
    (hs : WatchRetainedSplit (((cutoff : ℝ) + 1) / ℓ) ((cutoff : ℝ) / ℓ)
      (meshPath a (fun i => (A.perimLargest m i : ℝ) / ℓ)) t)
    (hfirst : ∀ s < t, ¬ WatchRetainedSplit (((cutoff : ℝ) + 1) / ℓ) ((cutoff : ℝ) / ℓ)
      (meshPath a (fun i => (A.perimLargest m i : ℝ) / ℓ)) s) :
    let i := ⌈a * t⌉₊ - 1
    ∃ r j cy d, A.distSeq m EdgePeelingAlgorithm.pickLargest i = (r, some cy) ∧ r ≤ j ∧
      A.next m (A.explore m j) = some d ∧ d ∈ cy ∧
      A.distSeq m EdgePeelingAlgorithm.pickLargest (i + 1) =
        (j + 1, EdgePeelingAlgorithm.pickLargest (peelHole (A.explore m j).faces d (after d cy))) ∧
      ∃ j₀ j₁, RetainedSplitSlot A cutoff [] false m (j + 1) j₀ ∧
        RetainedSplitSlot A cutoff [] true m (j + 1) j₁ ∧ j₀ ≠ j₁ ∧
        (((A.explore m (j + 1)).holes[j₀]?).map fun c => c.length / 2) =
          some (A.perimLargest m (i + 1)) ∧
        (((A.explore m (j + 1)).holes[j₁]?).map fun c => c.length / 2) =
          some (A.perimLargest m i - A.perimLargest m (i + 1) - 1) := by
  intro i
  obtain ⟨r, j, cy, d, hS, hr, hnext, hdc, _, hsucc, hslots⟩ :=
    exists_retained_root_split_sizes_and_first_peel hA hℓ ha hs hfirst
  exact ⟨r, j, cy, d, hS, hr, hnext, hdc, hsucc, hslots⟩

/-- The matched first mesh split occurs at the first two retained slots. -/
theorem exists_retained_root_split_slots_of_first_mesh_split
    {m : BMap} [Finite m.Dart] {A : EdgePeelingAlgorithm} (hA : A.IsExhaustive)
    {cutoff ℓ : ℕ} (hℓ : 0 < ℓ) {a t : ℝ≥0} (ha : 0 < a)
    (hs : WatchRetainedSplit (((cutoff : ℝ) + 1) / ℓ) ((cutoff : ℝ) / ℓ)
      (meshPath a (fun i => (A.perimLargest m i : ℝ) / ℓ)) t)
    (hfirst : ∀ s < t, ¬ WatchRetainedSplit (((cutoff : ℝ) + 1) / ℓ) ((cutoff : ℝ) / ℓ)
      (meshPath a (fun i => (A.perimLargest m i : ℝ) / ℓ)) s) :
    let i := ⌈a * t⌉₊ - 1
    ∃ r j cy d, A.distSeq m EdgePeelingAlgorithm.pickLargest i = (r, some cy) ∧ r ≤ j ∧
      A.next m (A.explore m j) = some d ∧ d ∈ cy ∧
      A.distSeq m EdgePeelingAlgorithm.pickLargest (i + 1) =
        (j + 1, EdgePeelingAlgorithm.pickLargest (peelHole (A.explore m j).faces d (after d cy))) ∧
      ∃ j₀ j₁, RetainedSplitSlot A cutoff [] false m (j + 1) j₀ ∧
        RetainedSplitSlot A cutoff [] true m (j + 1) j₁ ∧ j₀ ≠ j₁ := by
  intro i
  obtain ⟨r, j, cy, d, hS, hr, hnext, hdc, hsucc, j₀, j₁, h₀, h₁, hne, _, _⟩ :=
    exists_retained_root_split_sizes_of_first_mesh_split hA hℓ ha hs hfirst
  exact ⟨r, j, cy, d, hS, hr, hnext, hdc, hsucc, j₀, j₁, h₀, h₁, hne⟩

/-- Read both half-perimeters of the matched first retained split in
the actual slots and obtain their joint limit with the activation level. -/
theorem tendsto_ordinary_first_retainedSplit_slots
    {m : ℕ → BMap} [∀ n, Finite (m n).Dart]
    {A : EdgePeelingAlgorithm} (hA : A.IsExhaustive)
    {ℓ cutoff : ℕ → ℕ} (hℓ : ∀ n, 0 < ℓ n) (hℓInf : Tendsto ℓ atTop atTop)
    {a c : ℕ → ℝ≥0} (ha : Tendsto a atTop atTop) (hc : Tendsto c atTop atTop)
    (ha₀ : ∀ n, 0 < a n)
    {h : ℕ → ℕ → ℕ} {g : Path} (hg : IsCadlag g)
    {align : ℕ → ℝ≥0 ≃o ℝ≥0}
    (halign : TendstoUniformly (fun n t => align n t) id atTop)
    {ζ : ℝ≥0∞} {clock : ℝ≥0 → ℝ≥0}
    (hclock : ∀ T ∈ beforeAbsorption ζ, TendstoUniformlyOn
      (fun n => meshPath (a n) (fun j => (h n j : ℝ≥0) / c n)) clock atTop (Iic T))
    (hcc : ContinuousOn clock (beforeAbsorption ζ))
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g)
    (hcutoff : Tendsto (fun n => (cutoff n : ℝ) / ℓ n) atTop (𝓝 b))
    {s : ℝ≥0} (hs : 0 < s) (hζ : s ∈ beforeAbsorption ζ)
    (hsplit : WatchRetainedSplit b b g s) (hfirst : ∀ t < s, ¬ WatchRetainedSplit b b g t) :
    let u n i := (A.perimLargest (m n) i : ℝ) / ℓ n
    let i n : ℕ := ⌈a n * align n s⌉₊ - 1
    (∀ T, TendstoUniformlyOn (fun n t => meshPath (a n) (u n) (align n t)) g atTop (Iic T)) →
    ∃ (j j₀ j₁ : ℕ → ℕ),
      (∀ᶠ n in atTop,
        RetainedSplitSlot A (cutoff n) [] false (m n) (j n + 1) (j₀ n) ∧
        RetainedSplitSlot A (cutoff n) [] true (m n) (j n + 1) (j₁ n) ∧
        j₀ n ≠ j₁ n) ∧
      Tendsto (fun n =>
        ((((A.explore (m n) (j n + 1)).holes[j₀ n]?).map
            (fun v => (v.length / 2 : ℕ) / (ℓ n : ℝ))).getD 0,
          (((A.explore (m n) (j n + 1)).holes[j₁ n]?).map
            (fun v => (v.length / 2 : ℕ) / (ℓ n : ℝ))).getD 0,
          activationLevel (c n) (h n) (i n + 1))) atTop (𝓝 (g s, drop g s, clock s)) := by
  classical
  intro u i hu
  have hcost : Tendsto (fun n => (1 : ℝ) / ℓ n) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hℓInf
  have hcutoff' : Tendsto (fun n => ((cutoff n : ℝ) + 1) / ℓ n) atTop (𝓝 b) := by
    simpa only [add_div, add_zero] using hcutoff.add hcost
  obtain ⟨hmatch, _⟩ :=
    tendsto_first_retainedSplit_drop_and_activation ha hc hg halign hu hclock hcc
      hb hreg hcutoff' hcutoff hs hζ hsplit hfirst
  have hK := tendsto_first_retainedSplit_masses_and_activation ha hc ha₀ hg halign hu
    hclock hcc hb hreg hcutoff' hcutoff hcost hs hζ hsplit hfirst
  let Valid (n j j₀ j₁ : ℕ) : Prop :=
      RetainedSplitSlot A (cutoff n) [] false (m n) (j + 1) j₀ ∧
      RetainedSplitSlot A (cutoff n) [] true (m n) (j + 1) j₁ ∧ j₀ ≠ j₁ ∧
      (((A.explore (m n) (j + 1)).holes[j₀]?).map fun v => v.length / 2) =
        some (A.perimLargest (m n) (i n + 1)) ∧
      (((A.explore (m n) (j + 1)).holes[j₁]?).map fun v => v.length / 2) =
        some (A.perimLargest (m n) (i n) - A.perimLargest (m n) (i n + 1) - 1)
  have hex : ∀ᶠ n in atTop, ∃ j j₀ j₁, Valid n j j₀ j₁ := by
    filter_upwards [hmatch] with n hn
    obtain ⟨_, j, _, _, _, _, _, _, _, j₀, j₁, h₀, h₁, hne, h₀p, h₁p⟩ :=
      exists_retained_root_split_sizes_of_first_mesh_split hA (hℓ n) (ha₀ n) hn.1 hn.2
    exact ⟨j, j₀, j₁, h₀, h₁, hne, h₀p, h₁p⟩
  have H (n : ℕ) : ∃ j j₀ j₁, (∃ j j₀ j₁, Valid n j j₀ j₁) → Valid n j j₀ j₁ := by
    by_cases h : ∃ j j₀ j₁, Valid n j j₀ j₁
    · obtain ⟨j, j₀, j₁, h⟩ := h
      exact ⟨j, j₀, j₁, fun _ => h⟩
    · exact ⟨0, 0, 0, fun hh => (h hh).elim⟩
  choose j j₀ j₁ H using H
  refine ⟨j, j₀, j₁, ?_, ?_⟩
  · filter_upwards [hex] with n hn
    obtain ⟨h₀, h₁, hne, _, _⟩ := H n hn
    exact ⟨h₀, h₁, hne⟩
  · apply hK.congr'
    filter_upwards [hex, hmatch, hcutoff'.eventually (Ioi_mem_nhds hb)] with n hn hm hb'
    have ht : 0 < align n s := by
      by_contra! hz
      have he := hm.1.1
      rw [le_antisymm hz (zero_le : 0 ≤ align n s), drop, leftLim_eq_of_isBot isBot_zero, sub_self] at he
      exact hb'.not_gt he
    have hpos : 0 < ⌈a n * align n s⌉₊ := Nat.ceil_pos.mpr (mul_pos (ha₀ n) ht)
    have hi : i n + 1 = ⌈a n * align n s⌉₊ := by dsimp [i]; omega
    obtain ⟨_, _, _, h₀p, h₁p⟩ := H n hn
    have h₀ := congrArg (Option.map (fun v : ℕ => (v : ℝ) / ℓ n)) h₀p
    have h₁ := congrArg (Option.map (fun v : ℕ => (v : ℝ) / ℓ n)) h₁p
    simp only [Option.map_map, Option.map_some, Function.comp_def] at h₀ h₁
    rw [← hi, h₀, h₁]
    simp only [Option.getD_some, Nat.add_sub_cancel, u]
    congr 2
    have hd := (first_mesh_retainedSplit_prefix (ha₀ n) hb' hm.1 hm.2).2.2
    change ((cutoff n : ℝ) + 1) / ℓ n < u n (i n) - u n (i n + 1) at hd
    have hℓ' : 0 < (ℓ n : ℝ) := Nat.cast_pos.mpr (hℓ n)
    dsimp only [u] at hd
    rw [← sub_div] at hd
    have H' := (div_lt_div_iff_of_pos_right hℓ').mp hd
    have hle : A.perimLargest (m n) (i n + 1) + 1 ≤ A.perimLargest (m n) (i n) := by
      exact_mod_cast (show (A.perimLargest (m n) (i n + 1) : ℝ) + 1 ≤
        A.perimLargest (m n) (i n) by linarith [Nat.cast_nonneg (α := ℝ) (cutoff n)])
    have hle₀ : A.perimLargest (m n) (i n + 1) ≤ A.perimLargest (m n) (i n) := by omega
    have hle₁ : 1 ≤ A.perimLargest (m n) (i n) - A.perimLargest (m n) (i n + 1) := by omega
    rw [Nat.cast_sub hle₁, Nat.cast_sub hle₀, Nat.cast_one, sub_div, sub_div]

/-- The two slots obtained from the first mesh split are born at the
watched peel itself. Its calibrated activation is the next settled
height after the ambient birth peel. -/
theorem exists_watchedPeel_retained_root_split_of_first_mesh
    {m : BMap} [Finite m.Dart] {cutoff ℓ : ℕ} (hℓ : 0 < ℓ) {a t : ℝ≥0} (ha : 0 < a)
    (hs : WatchRetainedSplit (((cutoff : ℝ) + 1) / ℓ) ((cutoff : ℝ) / ℓ)
      (meshPath a (fun i => (layerAlgorithm.perimLargest m i : ℝ) / ℓ)) t)
    (hfirst : ∀ s < t, ¬ WatchRetainedSplit (((cutoff : ℝ) + 1) / ℓ) ((cutoff : ℝ) / ℓ)
      (meshPath a (fun i => (layerAlgorithm.perimLargest m i : ℝ) / ℓ)) s) :
    let i := ⌈a * t⌉₊ - 1
    ∃ W : WatchedPeel layerAlgorithm m EdgePeelingAlgorithm.pickLargest i, ∃ j₀ j₁,
      RetainedSplitSlot layerAlgorithm cutoff [] false m (W.time + 1) j₀ ∧
      RetainedSplitSlot layerAlgorithm cutoff [] true m (W.time + 1) j₁ ∧ j₀ ≠ j₁ ∧
      (((layerAlgorithm.explore m (W.time + 1)).holes[j₀]?).map fun c => c.length / 2) =
        some (layerAlgorithm.perimLargest m (i + 1)) ∧
      (((layerAlgorithm.explore m (W.time + 1)).holes[j₁]?).map fun c => c.length / 2) =
        some (layerAlgorithm.perimLargest m i - layerAlgorithm.perimLargest m (i + 1) - 1) ∧
      ∀ rate, activationLevel rate (layerWatchHeight m EdgePeelingAlgorithm.pickLargest) (i + 1) =
        ((boundarySideHeight m W.dart + 1 : ℕ) : ℝ≥0) / rate := by
  intro i
  obtain ⟨r, j, cy, d, hS, hr, hnext, hdc, hbefore, hsucc, j₀, j₁, h₀, h₁, hne, hp₀, hp₁⟩ :=
    exists_retained_root_split_sizes_and_first_peel layerAlgorithm_exhaustive hℓ ha hs hfirst
  let V := peelHole (layerAlgorithm.explore m j).faces d (after d cy)
  have hpos : 0 < layerAlgorithm.perimLargest m (i + 1) := by
    have H := (first_mesh_retainedSplit_prefix ha (by positivity) hs hfirst).1 (i + 1) le_rfl
    by_contra! h
    have he := Nat.eq_zero_of_le_zero h
    simp only [he, Nat.cast_zero, zero_div] at H
    exact (not_lt_of_ge (by positivity : 0 ≤ (cutoff : ℝ) / ℓ)) H
  have hn : EdgePeelingAlgorithm.pickLargest V ≠ none := by
    intro he
    change layerAlgorithm.distSeq m EdgePeelingAlgorithm.pickLargest (i + 1) =
      (j + 1, EdgePeelingAlgorithm.pickLargest V) at hsucc
    rw [he] at hsucc
    simp [EdgePeelingAlgorithm.perimLargest, EdgePeelingAlgorithm.distHalfPerim, hsucc] at hpos
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hn
  let W : WatchedPeel layerAlgorithm m EdgePeelingAlgorithm.pickLargest i :=
    ⟨r, j, cy, d, v, hS, hr, hnext, hdc, hbefore, hv⟩
  refine ⟨W, j₀, j₁, h₀, h₁, hne, hp₀, hp₁, fun rate => ?_⟩
  rw [watchedPeel_height_eq (P63.finite_hasFiniteApproximants m)
    (pick := EdgePeelingAlgorithm.pickLargest)
    (fun _ _ h => List.mem_of_find?_eq_some h) W]
  simp [activationLevel]

/-- The watched root retains at least the first admissible integer
perimeter at every settled height before the matched split activates. -/
theorem retainedLabelAt_root_ge_before_first_mesh_split
    {m : BMap} [Finite m.Dart] {cutoff ℓ : ℕ} (hℓ : 0 < ℓ) {v t : ℝ≥0} (hv : 0 < v)
    (hs : WatchRetainedSplit (((cutoff : ℝ) + 1) / ℓ) ((cutoff : ℝ) / ℓ)
      (meshPath v (fun i => (layerAlgorithm.perimLargest m i : ℝ) / ℓ)) t)
    (hfirst : ∀ s < t, ¬ WatchRetainedSplit (((cutoff : ℝ) + 1) / ℓ) ((cutoff : ℝ) / ℓ)
      (meshPath v (fun i => (layerAlgorithm.perimLargest m i : ℝ) / ℓ)) s)
    (W : WatchedPeel layerAlgorithm m EdgePeelingAlgorithm.pickLargest (⌈v * t⌉₊ - 1))
    {h : ℕ} (hh : h ≤ boundarySideHeight m W.dart) :
    (((cutoff : ℝ) + 1) / ℓ) ≤ retainedLabelAt ℓ cutoff h m [] := by
  let pick := @EdgePeelingAlgorithm.pickLargest m.Dart
  let i := ⌈v * t⌉₊ - 1
  let k := layerWatchStart m pick h
  let u (j : ℕ) := (layerAlgorithm.perimLargest m j : ℝ) / ℓ
  let d := ((cutoff : ℝ) + 1) / ℓ
  let b := (cutoff : ℝ) / ℓ
  have hm := P63.finite_hasFiniteApproximants m
  have hpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hd : 0 < d := div_pos (by positivity) hpos
  have hprefix := first_mesh_retainedSplit_prefix hv hd hs hfirst
  have hlive : (layerAlgorithm.distSeq m pick i).2 ≠ none := by
    rw [W.start_eq]
    simp
  have hk : k ≤ i :=
    (layerWatchHeight_ge_iff_of_live hm pick (fun _ _ => List.mem_of_find?_eq_some) hlive h).mp
      ((watchedPeel_height_eq hm (fun _ _ => List.mem_of_find?_eq_some) W) ▸ hh)
  have he : retainedLabelAt ℓ cutoff h m [] = stoppedMeshValues d b u k := by
    have H := retainedLabelAt_root_eq_sampled_stoppedMesh (m := m) (cutoff := cutoff) (r := h)
      hℓ (rate := 1) (t := (h : ℝ≥0)) (by simp)
    rw [H, sampledPath_layerWatchHeight hm pick (fun _ _ => List.mem_of_find?_eq_some)]
    · simp only [one_mul, Nat.floor_natCast]
      rfl
    · intro j hj
      have hz : layerAlgorithm.perimLargest m j = 0 := by
        change ((layerAlgorithm.distSeq m pick j).2.map List.length).getD 0 / 2 = 0
        simp only [hj, Option.map_none, Option.getD_none, Nat.zero_div]
      have hb : 0 ≤ b := by dsimp [b]; positivity
      have hU : u j = 0 := by simp only [u, hz, Nat.cast_zero, zero_div]
      rw [stoppedMeshValues, ite_eq_right (fun H => (not_lt_of_ge hb) (hU ▸ H.1 j le_rfl))]
  rw [he, stoppedMeshValues, ite_eq_left
    ⟨fun j hj => hprefix.1 j ((hj.trans hk).trans (Nat.le_succ i)),
      fun j hj => hprefix.2.1 j (hj.trans_le hk)⟩]
  have H := (div_lt_div_iff_of_pos_right hpos).mp (hprefix.1 k (hk.trans (Nat.le_succ i)))
  have hK : cutoff < layerAlgorithm.perimLargest m k := Nat.cast_lt.mp H
  exact (div_le_div_iff_of_pos_right hpos).mpr (by exact_mod_cast hK)

end GrowthFragmentationMartingales.T68R
