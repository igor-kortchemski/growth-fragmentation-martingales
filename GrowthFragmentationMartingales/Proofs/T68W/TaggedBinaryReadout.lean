/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedDaughterBirthLaw
public import GrowthFragmentationMartingales.Proofs.T68R.RetainedLabels
public import GrowthFragmentationMartingales.Proofs.S42.TaggedJumpReadback

public section

open Filter MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.T68W

open T68 T68R P66

/-- At a retained split of the tagged hole, the tag appends the bit of
the actual daughter. The front daughter wins a tie. -/
theorem tagged_retained_split_bit {A : EdgePeelingAlgorithm} {m : BMap}
    {mark : List m.Dart → Prop} {n cutoff : ℕ}
    (T : FrontierMark A m mark (n+1)) {d : m.Dart}
    (hd : A.next m (A.explore m n) = some d) (hdmem : d ∈ T.hole n)
    {u : List Bool} (hu : (T.hole n,some u) ∈ retainedAddresses A m cutoff n)
    {b c : List m.Dart}
    (hbc : peelHole (A.explore m n).faces d (after d (T.hole n)) = [b,c])
    (hb : cutoff < b.length / 2) (hc : cutoff < c.length / 2) :
    let bit := if T.hole (n+1) = b then decide (b.length < c.length)
      else !decide (b.length < c.length)
    (T.hole (n+1),some (u ++ [bit])) ∈ retainedAddresses A m cutoff (n+1) := by
  dsimp only
  obtain ⟨major,minor,hmajor,hm,hs,hh⟩ :=
    retainedAddresses_split_children hd hdmem hu hbc hb hc
  have hc' := T.child_after_hit le_rfl hdmem hd
  rw [hbc] at hc'
  have hc'' : T.hole (n+1) = b ∨ T.hole (n+1) = c := by simpa using hc'
  by_cases h : b.length < c.length
  · have H : EdgePeelingAlgorithm.pickLargest [b,c] = some c := by
      simp [EdgePeelingAlgorithm.pickLargest, not_le_of_gt h, h.le]
    have he : c = major := Option.some.inj (H.symm.trans hmajor)
    have hne : c ≠ b := fun he => (ne_of_lt h) (congrArg List.length he.symm)
    have hs' : minor = b := by
      rcases hh with hh | hh
      · exact (hne (he.trans hh.1)).elim
      · exact hh.2
    rcases hc'' with hc'' | hc''
    · simpa only [hc'',ite_true,decide_eq_true h,hs'] using hs
    · simpa only [hc'',hne,ite_false,decide_eq_true h,Bool.not_true,← he] using hm
  · have H : EdgePeelingAlgorithm.pickLargest [b,c] = some b := by
      simp [EdgePeelingAlgorithm.pickLargest, Nat.le_of_not_gt h]
    have he : b = major := Option.some.inj (H.symm.trans hmajor)
    have hs' : minor = c := by
      rcases hh with hh | hh
      · exact hh.2
      · exact hh.2.trans (he.trans hh.1)
    by_cases hchild : T.hole (n+1) = b
    · simpa only [hchild,ite_true,decide_eq_false h,← he] using hm
    · rw [ite_eq_right hchild, hc''.resolve_left hchild]
      simpa only [decide_eq_false h,Bool.not_false,hs'] using hs

/-- The other daughter in a genuine tagged split is recovered from the
drop of the tagged mass, with a correction of one half-perimeter unit. -/
theorem tagged_split_side_length {A : EdgePeelingAlgorithm} {m : BMap}
    {mark : List m.Dart → Prop} {n : ℕ} (T : FrontierMark A m mark (n+1))
    {d : m.Dart} (hd : A.next m (A.explore m n) = some d) (hdmem : d ∈ T.hole n)
    {b c : List m.Dart}
    (hbc : peelHole (A.explore m n).faces d (after d (T.hole n)) = [b,c]) :
    let side := if T.hole (n+1) = b then c else b
    (T.hole (n+1)).length + side.length + 2 = (T.hole n).length := by
  dsimp only
  have hf : m.leftFace d ∈ (A.explore m n).faces := by
    by_contra hn
    simp [peelHole,hn] at hbc
  let arc := after d (T.hole n)
  have he : m.edge d ∈ arc := by
    by_contra hn
    have H : arc.takeWhile (fun x => decide (x ≠ m.edge d)) = arc :=
      List.takeWhile_eq_self_iff.mpr (fun x hx =>
        decide_eq_true (show x ≠ m.edge d from fun he => hn (he ▸ hx)))
    have hh : arc.takeWhile (fun x => decide (x ≠ m.edge d)) ++
        arc.dropWhile (fun x => decide (x ≠ m.edge d)) = arc := List.takeWhile_append_dropWhile
    rw [H] at hh
    have hnil : arc.dropWhile (fun x => decide (x ≠ m.edge d)) = [] := by
      have hh' := congrArg List.length hh
      simp only [List.length_append] at hh'
      exact List.length_eq_zero_iff.mp (by omega)
    simp only [peelHole,ite_eq_left hf,← show arc = after d (T.hole n) from rfl,hnil,
      List.drop_nil,List.filter_cons,ne_self_iff_false,decide_false,Bool.false_eq_true,
      ite_false,List.filter_nil,H] at hbc
    split at hbc <;> simp at hbc
  let front := arc.takeWhile (fun x => decide (x ≠ m.edge d))
  let back := (arc.dropWhile (fun x => decide (x ≠ m.edge d))).drop 1
  have hpart : arc = front ++ m.edge d :: back := split_arc_at he
  have hlen : (T.hole n).length = front.length + back.length + 2 := by
    have H := congrArg List.length (cons_after hdmem)
    have H' := congrArg List.length hpart
    simp only [List.length_cons,List.length_rotate] at H
    simp only [List.length_append,List.length_cons] at H'
    change arc.length + 1 = _ at H
    omega
  have hfilter : [front, back].filter (· ≠ []) = [b,c] := by
    simpa only [peelHole,ite_eq_left hf] using hbc
  have hpair : front = b ∧ back = c := by
    by_cases hfront : front = []
    · by_cases hback : back = [] <;> simp [hfront,hback] at hfilter
    · by_cases hback : back = []
      · simp [hfront,hback] at hfilter
      · simpa [hfront,hback] using hfilter
  rw [hpair.1,hpair.2] at hlen
  have hchild := T.child_after_hit le_rfl hdmem hd
  rw [hbc] at hchild
  have hchild' : T.hole (n+1) = b ∨ T.hole (n+1) = c := by simpa using hchild
  by_cases h : T.hole (n+1) = b
  · simpa only [h,ite_true] using hlen.symm
  · rw [ite_eq_right h,hchild'.resolve_left h, Nat.add_comm c.length b.length]
    exact hlen.symm

/-- At a settled layer the binary coordinate of an addressed marked
cycle reads exactly the mark's half-perimeter divided by the root scale. -/
theorem retainedLabelAt_eq_tagged_perimeter {m : BMap} {mark : List m.Dart → Prop}
    {n r cutoff ℓ : ℕ} (T : FrontierMark layerAlgorithm m mark n)
    (hn : FirstSettled m r n) {u : List Bool}
    (ha : (T.hole n,some u) ∈ retainedAddresses layerAlgorithm m cutoff n) :
    retainedLabelAt ℓ cutoff r m u = ((T.hole n).length : ℝ) / 2 / ℓ := by
  rw [retainedLabelAt_of_firstSettled hn]
  let H := retainedAddresses layerAlgorithm m cutoff n
  obtain ⟨i,hi,hei⟩ := List.getElem_of_mem ha
  have hi' : ∃ j : Fin H.length, H[j.val].2 = some u :=
    ⟨⟨i,hi⟩,congrArg Prod.snd hei⟩
  rw [dite_eq_left hi']
  have he := retainedAddresses_index_unique layerAlgorithm m cutoff n hi'.choose
    ⟨i,hi⟩ u hi'.choose_spec (congrArg Prod.snd hei)
  have hv := congrArg (fun k : Fin H.length => H[k.val].1) he
  rw [show H[hi'.choose.val].1 = T.hole n from hv.trans (congrArg Prod.fst hei)]

open N5 N6 N21 N28

/-- The mass visible on the spine at a genuine label is the continuing
mother's mass or, at a switch, the newborn daughter's mass. -/
theorem taggedPath_mass_at_spine_label {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} {n r j : ℕ}
    (hy : ∀ u, IsCadlag (y u)) (hy₀ : ∀ u, y u 0 = 0)
    (hfin : ∀ k, birthTime α x y ζ (leafAncestor ℓ k) ≠ ⊤)
    (hr : labelDaughter α x y ζ ℓ n r = some j) :
    let u := leafAncestor ℓ n
    let d := (negJumpTime (cell α x y ζ u) j).toNNReal
    (taggedPath α x y ζ ℓ (labelBirthTime α x y ζ ℓ n r).toNNReal).1 =
      if j = ℓ n then negJump (cell α x y ζ u) d else cell α x y ζ u d := by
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
  have hτ : negJumpTime f j = (d : ℝ≥0∞) := (ENNReal.coe_toNNReal hd₀).symm
  have hbirth : (labelBirthTime α x y ζ ℓ n r).toNNReal = b.toNNReal + d := by
    rw [labelBirthTime, hr]
    change (b + negJumpTime f j).toNNReal = _
    rw [ENNReal.toNNReal_add (hfin n) hd₀]
  dsimp only
  rw [hbirth]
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
        (by
          obtain ⟨s,hs⟩ := negJumpTime_ne_top_iff.mp (hcut (n + 1))
          rw [negJumpTime_of_rank hs]
          have hp : s ≠ 0 := by
            intro he₀
            have hh := hs.1
            rw [he₀,negJump_zero] at hh
            exact (lt_irrefl _ hh).elim
          exact_mod_cast hp)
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
    rw [ite_eq_left rfl]
    exact hchild
  · have hlt : negJumpTime f j < negJumpTime f (ℓ n) := by
      apply lt_of_le_of_ne hm
      exact fun he => hj (rank_eq_of_time_eq hd₀ he)
    have ht : ((b.toNNReal + d : ℝ≥0) : ℝ≥0∞) <
        birthTime α x y ζ (leafAncestor ℓ (n + 1)) := by
      rw [he, hτ']
      exact ENNReal.add_lt_add_left (hfin n) hlt
    rw [ite_eq_right hj, taggedPath_eq_of_birthInterval _ ht]
    · change cellAt α x y ζ u (b.toNNReal+d) = f d
      have hh : birthTime α x y ζ u ≤ ↑(b.toNNReal+d) := by
        change b ≤ _
        rw [he]
        exact le_self_add
      rw [cellAt,ite_eq_left hh,add_tsub_cancel_left]
    · rw [he]
      exact le_self_add

/-- The strict comparison of tagged mass and side mass detects exactly
whether the tagged leaf takes the newborn daughter at a spine label. -/
theorem tagged_spine_label_bit {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} {n r j : ℕ}
    (hy : ∀ u, IsCadlag (y u)) (hy₀ : ∀ u, y u 0 = 0)
    (hfin : ∀ k, birthTime α x y ζ (leafAncestor ℓ k) ≠ ⊤)
    (hr : labelDaughter α x y ζ ℓ n r = some j)
    (hstrict : let f := cell α x y ζ (leafAncestor ℓ n)
      let d := (negJumpTime f j).toNNReal
      negJump f d < f d) :
    let t := (labelBirthTime α x y ζ ℓ n r).toNNReal
    let g s := (taggedPath α x y ζ ℓ s).1
    g t ≠ drop g t ∧ decide (g t < drop g t) = decide (j = ℓ n) := by
  dsimp only
  let t := (labelBirthTime α x y ζ ℓ n r).toNNReal
  let g (s : ℝ≥0) := (taggedPath α x y ζ ℓ s).1
  let B (v s : ℝ) : Prop := v ≠ s ∧ decide (v < s) = decide (j = ℓ n)
  have he : labelJumpSize α x y ζ ℓ n r = negJump g t :=
    (N28.labelJumpSize_eq_negJump_taggedPath hy hy₀ hfin hr).symm
  have hh := hfin (n+1)
  rw [leafAncestor_succ,birthTime,ENNReal.add_ne_top] at hh
  have hpos : 0 < negJump g t := by
    rw [← he,labelJumpSize,hr]
    exact taggedJumpSize_pos_of_mem hh.2 (labelDaughter_some_spec hr).1
  have hdrop : drop g t = negJump g t := by
    unfold negJump at hpos ⊢
    split at hpos
    · rename_i h
      rw [ite_eq_left h]
      rfl
    · exact (lt_irrefl _ hpos).elim
  change B (g t) (drop g t)
  rw [hdrop,← he,labelJumpSize,hr]
  change B (taggedPath α x y ζ ℓ (labelBirthTime α x y ζ ℓ n r).toNNReal).1 _
  rw [taggedPath_mass_at_spine_label hy hy₀ hfin hr]
  let f := cell α x y ζ (leafAncestor ℓ n)
  by_cases hj : j = ℓ n
  · simp only [hj,ite_true,taggedJumpSize]
    have H := show negJump f (negJumpTime f (ℓ n)).toNNReal < f (negJumpTime f (ℓ n)).toNNReal from
      by simpa only [hj] using hstrict
    exact ⟨H.ne,(decide_eq_true H).trans (decide_eq_true hj).symm⟩
  · have hf : negJumpTime f j ≠ ⊤ := by
      have hh := hfin (n+1)
      rw [leafAncestor_succ,birthTime,ENNReal.add_ne_top] at hh
      exact ne_top_of_le_ne_top hh.2 (labelDaughter_some_spec hr).1
    obtain ⟨s,hs⟩ := negJumpTime_ne_top_iff.mp hf
    have H := negJumpSize_of_rank hs
    change negJumpSize f j = _ at H
    simp only [hj,ite_false,taggedJumpSize]
    rw [H]
    have htime := congrArg ENNReal.toNNReal (negJumpTime_of_rank hs)
    rw [ENNReal.toNNReal_coe] at htime
    change B (f (negJumpTime f j).toNNReal) (negJump f s)
    rw [htime]
    have H' : negJump f s < f s := htime ▸ hstrict
    exact ⟨H'.ne',(decide_eq_false H'.not_gt).trans (decide_eq_false hj).symm⟩

end GrowthFragmentationMartingales.T68W
