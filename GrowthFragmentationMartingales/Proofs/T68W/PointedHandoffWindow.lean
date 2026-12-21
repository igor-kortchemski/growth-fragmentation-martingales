/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.PointedHandoffGeometry
public import GrowthFragmentationMartingales.Proofs.T68W.MarkedContinuationWindow
public import GrowthFragmentationMartingales.Proofs.T68R.OrdinaryParentGeometry

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open PlanarMapsGrowthFragmentations.K4InverseSampling
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68W

open T68 T68R P66

private theorem perimPointed_nat_eq_of_trace {u : PMap} [Finite u.map.Dart] {N n : ℕ}
    (T : FrontierMark layerAlgorithm u.map (fun b => u.pt ∈ fillingVertices b) N) (hn : n ≤ N) :
    layerAlgorithm.perimPointed u (T.peels n) = (T.hole n).length / 2 := by
  have H := perimPointed_eq_of_tagged_trace (finite_hasFiniteApproximants u.map) T hn
  have he : 2 * layerAlgorithm.perimPointed u (T.peels n) = (T.hole n).length := by
    exact_mod_cast (show (2 : ℝ) * layerAlgorithm.perimPointed u (T.peels n) = (T.hole n).length by linarith)
  omega

/-- While the tag stays above the finer cutoff, its binary depth is
bounded by the number of large drops already observed on its own clock. -/
theorem exists_pointed_retainedAddress_length_le_large_drops
    {u : PMap} [Finite u.map.Dart] {N cutoff : ℕ}
    (T : FrontierMark layerAlgorithm u.map (fun b => u.pt ∈ fillingVertices b) N)
    (hkeep : ∀ s ≤ N, cutoff < (T.hole s).length / 2)
    (S : Finset ℕ)
    (hbig : ∀ i < T.peels N,
      layerAlgorithm.perimPointed u (i+1) + cutoff < layerAlgorithm.perimPointed u i → i ∈ S) :
    ∀ s ≤ N, ∃ a, (T.hole s, some a) ∈ retainedAddresses layerAlgorithm u.map cutoff s ∧
      a.length ≤ (S.filter fun i => i < T.peels s).card := by
  let m := u.map
  let A := layerAlgorithm
  have hcount : Monotone T.peels := monotone_nat_of_le_succ (fun i => by
    rw [FrontierMark.peels]
    exact Nat.le_add_right ..)
  intro s
  induction s with
  | zero =>
    intro hs
    have H := T.mem 0 hs
    change T.hole 0 ∈ [m.boundary] at H
    have he := List.mem_singleton.mp H
    refine ⟨[], ?_, Nat.zero_le _⟩
    change (T.hole 0, some []) ∈
      [(m.boundary, if cutoff < m.boundary.length / 2 then some [] else none)]
    rw [← he, ite_eq_left (hkeep 0 hs)]
    exact List.mem_singleton_self _
  | succ s ih =>
    intro hs
    have hs' := (Nat.le_succ s).trans hs
    obtain ⟨a, ha, hdepth⟩ := ih hs'
    have hmono : (S.filter fun i => i < T.peels s).card ≤
        (S.filter fun i => i < T.peels (s+1)).card :=
      Finset.card_le_card fun i hi => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.trans_le (hcount (Nat.le_succ s))⟩
    have hpersist (hf : ∀ d ∈ T.hole s, A.next m (A.explore m s) ≠ some d) :
        T.hole s = T.hole (s+1) :=
      T.unique _ hs _ (mem_holes_of_unpeeled A m (Nat.le_succ s) (T.mem s hs')
        (fun j hj hj' d hd => (show j = s by omega) ▸ hf d hd)) (T.marked s hs')
    cases he : A.next m (A.explore m s) with
    | none =>
      have hh := hpersist (fun d _ => by simp [he])
      refine ⟨a, ?_, hdepth.trans hmono⟩
      change (T.hole (s+1), some a) ∈ retainedAddresses A m cutoff (s+1)
      rw [retainedAddresses, he, ← hh]
      exact ha
    | some d =>
      have H (v : List Bool) (hv : (T.hole (s+1), some v) ∈
          if d ∈ T.hole s then
            labelCutoffDaughters cutoff (some a) (peelHole (A.explore m s).faces d (after d (T.hole s)))
          else [(T.hole s, some a)]) :
          (T.hole (s+1), some v) ∈ retainedAddresses A m cutoff (s+1) := by
        rw [retainedAddresses, he]
        exact List.mem_flatMap.mpr ⟨(T.hole s, some a), ha, hv⟩
      by_cases hd : d ∈ T.hole s
      · let C := peelHole (A.explore m s).faces d (after d (T.hole s))
        have hchild : T.hole (s+1) ∈ C := T.child_after_hit hs hd he
        have hlen : C.length ≤ 2 := peelHole_length_le_two _ _ _
        have Hadd (v : List Bool) (hv : (T.hole (s+1), some v) ∈ labelCutoffDaughters cutoff (some a) C) :
            (T.hole (s+1), some v) ∈ retainedAddresses A m cutoff (s+1) := H v (by rwa [ite_eq_left hd])
        cases hC : C with
        | nil => simp only [hC, List.not_mem_nil] at hchild
        | cons b R =>
          cases R with
          | nil =>
            have hh := List.mem_singleton.mp (hC ▸ hchild)
            have hkeep' : cutoff < b.length / 2 := hh ▸ hkeep _ hs
            exact ⟨a, Hadd a (by simp [hC, hh, labelCutoffDaughters, hkeep']),
              hdepth.trans hmono⟩
          | cons c R =>
            have hR : R = [] := by
              rw [hC, List.length_cons, List.length_cons] at hlen
              exact List.length_eq_zero_iff.mp (by omega)
            subst R
            have hbc : T.hole (s+1) = b ∨ T.hole (s+1) = c := by simpa [hC] using hchild
            by_cases htwo : cutoff < b.length / 2 ∧ cutoff < c.length / 2
            · let V : FrontierMark A m (fun b => u.pt ∈ fillingVertices b) (s+1) :=
                ⟨T.hole, fun i hi => T.frontier i (hi.trans hs), fun i hi => T.mem i (hi.trans hs),
                  fun i hi => T.marked i (hi.trans hs), fun i hi => T.unique i (hi.trans hs)⟩
              have hlabel := tagged_retained_split_bit V he hd ha hC htwo.1 htwo.2
              let bit := if T.hole (s+1) = b then decide (b.length < c.length)
                else !decide (b.length < c.length)
              refine ⟨a ++ [bit], hlabel, ?_⟩
              have hh := tagged_split_side_length V he hd hC
              let side := if T.hole (s+1) = b then c else b
              change (T.hole (s+1)).length + side.length + 2 = (T.hole s).length at hh
              have hside : cutoff < side.length / 2 := by
                by_cases h : T.hole (s+1) = b
                · simpa only [side, ite_eq_left h] using htwo.2
                · simpa only [side, ite_eq_right h] using htwo.1
              have hk : T.peels (s+1) = T.peels s + 1 := by
                rw [FrontierMark.peels, ite_eq_left ⟨d, hd, he⟩]
              have hS : T.peels s ∈ S := by
                have H := hcount hs
                rw [hk] at H
                apply hbig _ ((Nat.lt_succ_self _).trans_le H)
                rw [← hk, perimPointed_nat_eq_of_trace T hs, perimPointed_nat_eq_of_trace T hs']
                omega
              have hinc : insert (T.peels s) (S.filter fun i => i < T.peels s) ⊆
                  S.filter fun i => i < T.peels (s+1) := by
                intro i hi
                rcases Finset.mem_insert.mp hi with rfl | hi
                · exact Finset.mem_filter.mpr ⟨hS, by rw [hk]; exact Nat.lt_succ_self _⟩
                · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
                    (Finset.mem_filter.mp hi).2.trans_le (hcount (Nat.le_succ s))⟩
              have hcard := Finset.card_le_card hinc
              have hnot : T.peels s ∉ S.filter (fun i => i < T.peels s) :=
                fun h => (Nat.lt_irrefl _) (Finset.mem_filter.mp h).2
              rw [Finset.card_insert_of_notMem hnot] at hcard
              simpa only [List.length_append, List.length_singleton] using (Nat.add_le_add_right hdepth 1).trans hcard
            · refine ⟨a, Hadd a ?_, hdepth.trans hmono⟩
              rcases hbc with hh | hh
              · have hb := hh ▸ hkeep _ hs
                have hc : ¬ cutoff < c.length / 2 := fun h => htwo ⟨hb,h⟩
                simp [hC, hh, labelCutoffDaughters, hb, hc]
              · have hc := hh ▸ hkeep _ hs
                have hb : ¬ cutoff < b.length / 2 := fun h => htwo ⟨h,hc⟩
                simp [hC, hh, labelCutoffDaughters, hb, hc]
      · have hh := hpersist (fun e hmem he' => hd (Option.some.inj (he'.symm.trans he) ▸ hmem))
        exact ⟨a, H a (by rw [ite_eq_right hd, ← hh]; exact List.mem_singleton_self _),
          hdepth.trans hmono⟩

/-- Uniform alignment bounds the number of large mesh drops up to a
fixed horizon by the finitely many macroscopic jumps of the limit. -/
theorem exists_eventually_finite_mesh_drop_bound
    {a : ℕ → ℝ≥0} (ha : ∀ᶠ n in atTop, 0 < a n) {u : ℕ → ℕ → ℝ}
    {g : Path} (hg : IsCadlag g) {align : ℕ → ℝ≥0 ≃o ℝ≥0} {t : ℝ≥0}
    (hu : TendstoUniformlyOn (fun n s => meshPath (a n) (u n) (align n s)) g atTop (Iic t))
    {b : ℝ} (hb : 0 < b) :
    ∃ M : ℕ, ∀ᶠ n in atTop, ∃ S : Finset ℕ, S.card ≤ M ∧
      ∀ j < ⌊a n * align n t⌋₊, b < u n j - u n (j+1) → j ∈ S := by
  let J := {s : ℝ≥0 | s ≤ t ∧ b/2 < |drop g s|}
  have hJ : J.Finite := by
    simpa [J, BGW.Skorokhod.jumpSize, drop, abs_sub_comm] using
      BGW.Skorokhod.finite_setOf_jump_gt_cadlag hg (half_pos hb) t
  refine ⟨hJ.toFinset.card, ?_⟩
  filter_upwards [ha, Metric.tendstoUniformlyOn_iff.mp hu (b/4) (by positivity)] with n han hnear
  let f (s : ℝ≥0) : ℕ := ⌈a n * align n s⌉₊ - 1
  refine ⟨hJ.toFinset.image f, Finset.card_image_le, ?_⟩
  intro j hj hdrop
  let z : ℝ≥0 := ((j+1 : ℕ) : ℝ≥0) / a n
  let s := (align n).symm z
  have he : align n s = z := (align n).apply_symm_apply _
  have hz : 0 < z := div_pos (by positivity) han
  have hmul : a n * z = ((j+1 : ℕ) : ℝ≥0) := mul_div_cancel₀ _ han.ne'
  have hst : s ≤ t := (align n).le_iff_le.mp (by
    rw [he, div_le_iff₀ han, mul_comm (align n t)]
    exact (Nat.le_floor_iff zero_le).mp (Nat.succ_le_of_lt hj))
  have hsdrop : drop (meshPath (a n) (u n)) (align n s) = u n j - u n (j+1) := by
    rw [he, drop, leftLim_meshPath han hz, meshPath, hmul, Nat.ceil_natCast,
      Nat.floor_natCast, Nat.add_sub_cancel]
  have hdiff := K11RankedJumps.aligned_drop_dist_le
    (K4Clocks.isCadlag_natFloorPath (a n : ℝ) (a n).2 (u n)) hg (align n) hst
    (ε := b/4) (fun v hv => by rw [dist_comm]; exact (hnear v hv).le)
  change |drop (meshPath (a n) (u n)) (align n s) - drop g s| ≤ 2 * (b/4) at hdiff
  rw [hsdrop, abs_le] at hdiff
  have hlarge : b/2 < |drop g s| := (show b/2 < drop g s by linarith [hdiff.2]).trans_le (le_abs_self _)
  have hf : f s = j := by simp only [f, he, hmul, Nat.ceil_natCast, Nat.add_sub_cancel]
  exact Finset.mem_image.mpr ⟨s, hJ.mem_toFinset.mpr ⟨hst,hlarge⟩, hf⟩

/-- A uniform strict lower bound on the watched path through the cut
keeps every mesh observation through the aligned cut above the finer cutoff. -/
theorem eventually_mesh_keep_through_cut
    {a : ℕ → ℝ≥0} (ha : ∀ᶠ n in atTop, 0 < a n) {u : ℕ → ℕ → ℝ}
    {g : Path} {align : ℕ → ℝ≥0 ≃o ℝ≥0} {t : ℝ≥0}
    (hu : TendstoUniformlyOn (fun n s => meshPath (a n) (u n) (align n s)) g atTop (Iic t))
    {b η : ℝ} (hη : 0 < η) (hkeep : ∀ s ≤ t, b + η ≤ g s)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 b)) :
    ∀ᶠ n in atTop, ∀ i ≤ ⌊a n * align n t⌋₊, c n < u n i := by
  filter_upwards [ha, Metric.tendstoUniformlyOn_iff.mp hu (η/3) (by positivity),
    Metric.tendsto_nhds.mp hc (η/3) (by positivity)] with n han hn hcn
  apply (mesh_prefix_iff han).mp
  intro z hz
  let s := (align n).symm z
  have he : align n s = z := (align n).apply_symm_apply _
  have hst : s ≤ t := (align n).le_iff_le.mp (he.symm ▸ hz)
  have hdist := hn s hst
  rw [he, Real.dist_eq, abs_lt] at hdist
  rw [Real.dist_eq, abs_lt] at hcn
  linarith [hkeep s hst, hdist.2, hcn.1]

/-- A handoff at the original cutoff is a genuine two-child birth at a
finer cutoff if both pieces are above that finer cutoff. The window
test will be applied only to the ordinary slot. -/
theorem exists_retainedSplitSlot_of_root_handoff_at_finer_cutoff
    {u : PMap} [Finite u.map.Dart] {j cutoff fine slot : ℕ}
    (T : FrontierMark layerAlgorithm u.map (fun b => u.pt ∈ fillingVertices b) (j+1))
    {d : u.map.Dart} (hd : layerAlgorithm.next u.map (layerAlgorithm.explore u.map j) = some d)
    (hdmem : d ∈ T.hole j)
    (hroot : retainedRootAtPeel layerAlgorithm u.map cutoff j = some (T.hole j))
    {B : List u.map.Dart} (hslot : (layerAlgorithm.explore u.map (j+1)).holes[slot]? = some B)
    (hB : (B, some []) ∈ retainedAddresses layerAlgorithm u.map cutoff (j+1))
    (hfrozen : (T.hole (j+1), none) ∈ retainedAddresses layerAlgorithm u.map cutoff (j+1))
    (hbelow : fine ≤ cutoff) (hkeep : fine < (T.hole (j+1)).length / 2)
    {a : List Bool} (ha : (T.hole j, some a) ∈ retainedAddresses layerAlgorithm u.map fine j) :
    ∃ bit, RetainedSplitSlot layerAlgorithm fine a bit u.map (j+1) slot := by
  let m := u.map
  let A := layerAlgorithm
  let C := peelHole (A.explore m j).faces d (after d (T.hole j))
  have hroot' := (mem_retainedAddresses_root_iff A m cutoff (j+1) B).mp hB
  have hC : C.filter (fun b => decide (cutoff < b.length / 2)) = [B] := by
    rw [retainedRootAtPeel, hroot] at hroot'
    simp only [Option.bind] at hroot'
    rw [hd] at hroot'
    simp only [ite_eq_left hdmem] at hroot'
    change (match C.filter (fun b => decide (cutoff < b.length / 2)) with
      | [v] => some v
      | _ => none) = some B at hroot'
    cases hF : C.filter (fun b => decide (cutoff < b.length / 2)) with
    | nil => simp only [hF, reduceCtorEq] at hroot'
    | cons v L =>
      cases L with
      | nil =>
        rw [hF] at hroot'
        exact congrArg (fun z => [z]) (Option.some.inj hroot')
      | cons w L => simp only [hF, reduceCtorEq] at hroot'
  have hCB : B ∈ C ∧ cutoff < B.length / 2 := by
    have H : B ∈ C.filter (fun b => decide (cutoff < b.length / 2)) := by
      rw [hC]
      exact List.mem_singleton_self _
    obtain ⟨h,hh⟩ := List.mem_filter.mp H
    exact ⟨h, of_decide_eq_true hh⟩
  have hCT : T.hole (j+1) ∈ C := T.child_after_hit le_rfl hdmem hd
  have hne : B ≠ T.hole (j+1) := by
    intro he
    have h₁ := retainedSlotAddress_of_hole_mem hslot hB
    have h₂ := retainedSlotAddress_of_hole_mem hslot (show (B, none) ∈ retainedAddresses A m cutoff (j+1) from he.symm ▸ hfrozen)
    exact (Option.some_ne_none _) (h₁.symm.trans h₂)
  have hc : C = [B,T.hole (j+1)] ∨ C = [T.hole (j+1),B] := by
    have hlen : C.length ≤ 2 := peelHole_length_le_two _ _ _
    rcases h : C with _ | ⟨v, _ | ⟨w,L⟩⟩
    · simp [h] at hCB
    · have h₁ := List.mem_singleton.mp (h ▸ hCB.1)
      have h₂ := List.mem_singleton.mp (h ▸ hCT)
      exact (hne (h₁.trans h₂.symm)).elim
    · have hnil : L = [] := by
        rw [h, List.length_cons, List.length_cons] at hlen
        exact List.length_eq_zero_iff.mp (by omega)
      subst L
      have h₁ : B = v ∨ B = w := by simpa [h] using hCB.1
      have h₂ : T.hole (j+1) = v ∨ T.hole (j+1) = w := by simpa [h] using hCT
      rcases h₁ with rfl | rfl <;> rcases h₂ with he | he
      · exact (hne he.symm).elim
      · exact Or.inl (by rw [he])
      · exact Or.inr (by rw [he])
      · exact (hne he.symm).elim
  have hb : fine < B.length / 2 := hbelow.trans_lt hCB.2
  have hnew : ∃ bit, (B, some (a ++ [bit])) ∈ labelCutoffDaughters fine (some a) C := by
    rcases hc with h | h
    · exact ⟨decide (B.length < (T.hole (j+1)).length), by simp [h, labelCutoffDaughters, hb, hkeep]⟩
    · exact ⟨!decide ((T.hole (j+1)).length < B.length), by simp [h, labelCutoffDaughters, hb, hkeep]⟩
  obtain ⟨bit,hbit⟩ := hnew
  have haddr : (B, some (a ++ [bit])) ∈ retainedAddresses A m fine (j+1) := by
    rw [retainedAddresses, hd]
    exact List.mem_flatMap.mpr ⟨(T.hole j,some a), ha, by
      change (B, some (a ++ [bit])) ∈
        (if d ∈ T.hole j then labelCutoffDaughters fine (some a) C else [(T.hole j, some a)])
      rwa [ite_eq_left hdmem]⟩
  exact ⟨bit, ⟨j,rfl,T.hole j,ha⟩, retainedSlotAddress_of_hole_mem hslot haddr⟩

private theorem daughterHalfPerim_cast_of_slot {m : BMap} [Finite m.Dart] {n slot : ℕ}
    {B : List m.Dart} (hslot : (layerAlgorithm.explore m n).holes[slot]? = some B) :
    (daughterHalfPerim m n slot 0 : ℝ) = (B.length : ℝ) / 2 := by
  obtain ⟨k, hk⟩ := cutRootedMap_even_perimeter
    (frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m n))
    (List.mem_of_getElem? hslot)
  rw [cutRootedMap_perimeter] at hk
  have he : 2 * (B.length / 2) = B.length := by omega
  have he' : (2 : ℝ) * ((B.length / 2 : ℕ) : ℝ) = B.length := by exact_mod_cast he
  rw [daughterHalfPerim, daughterAt, hslot, Option.map_some, Option.getD_some]
  linarith

/-- On an aligned live handoff, the ordinary birth is a split slot
at the finer cutoff in a bounded set of binary addresses. -/
theorem eventually_pointed_handoff_birth_has_finer_split
    {m : ℕ → PMap} [∀ n, Finite (m n).map.Dart] {cutoff fine ℓ : ℕ → ℕ}
    {a : ℕ → ℝ≥0} (ha : ∀ᶠ n in atTop, 0 < a n) (hℓ : ∀ n, 0 < ℓ n)
    (hℓInf : Tendsto ℓ atTop atTop) {g : Path} (hg : IsCadlag g)
    {align : ℕ → ℝ≥0 ≃o ℝ≥0} {t : ℝ≥0} (ht : 0 < t)
    (hu : TendstoUniformlyOn
      (fun n s => meshPath (a n) (fun k => (layerAlgorithm.perimPointed (m n) k : ℝ) / ℓ n) (align n s))
      g atTop (Iic t))
    {b c : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g)
    (hcut : Tendsto (fun n => (cutoff n : ℝ) / ℓ n) atTop (𝓝 b))
    (hfreeze : watchFreezeTime b g = (t : ℝ≥0∞))
    (htag : 0 < g t) (hside : b < drop g t) (hfirst : ∀ s < t, drop g s ≤ b)
    (hc : 0 < c) (hctag : c < g t) (hcb : c < b)
    (hFine : Tendsto (fun n => (fine n : ℝ) / ℓ n) atTop (𝓝 c)) :
    ∃ D : ℕ, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∃ (j : ℕ)
      (T : FrontierMark layerAlgorithm (m n).map (fun d => (m n).pt ∈ fillingVertices d) (j+1))
      (d : (m n).map.Dart) (slot : ℕ) (B : List (m n).map.Dart) (v : cutoffAddresses D) (bit : Bool),
      layerAlgorithm.next (m n).map (layerAlgorithm.explore (m n).map j) = some d ∧ d ∈ T.hole j ∧
      T.peels j = ⌈a n * align n t⌉₊ - 1 ∧
      (∀ k ≤ j, retainedRootAtPeel layerAlgorithm (m n).map (cutoff n) k = some (T.hole k)) ∧
      ((layerAlgorithm.explore (m n).map (j+1)).holes[slot]? = some B) ∧
      (B, some []) ∈ retainedAddresses layerAlgorithm (m n).map (cutoff n) (j+1) ∧
      (T.hole (j+1), none) ∈ retainedAddresses layerAlgorithm (m n).map (cutoff n) (j+1) ∧
      RetainedSplitSlot layerAlgorithm (fine n) v.val bit (m n).map (j+1) slot ∧
      |(daughterHalfPerim (m n).map (j+1) slot 0 : ℝ) / ℓ n - drop g t| < ε := by
  let u (n k : ℕ) := (layerAlgorithm.perimPointed (m n) k : ℝ) / ℓ n
  obtain ⟨D, hD⟩ := exists_eventually_finite_mesh_drop_bound ha hg hu (half_pos hc)
  let η := min (b-c) (g t-c)
  have hη : 0 < η := lt_min (sub_pos.mpr hcb) (sub_pos.mpr hctag)
  have hpre (s : ℝ≥0) (hs : s ≤ t) : c + η ≤ g s := by
    rcases hs.lt_or_eq with h | he
    · have h' : b ≤ g s := le_of_lt (by
        by_contra! hsmall
        exact (ENNReal.coe_lt_coe.mpr h).not_ge (hfreeze.symm.trans_le (watchFreezeTime_le_of_le hsmall)))
      exact (show c + η ≤ b by dsimp [η]; linarith [min_le_left (b-c) (g t-c)]).trans h'
    · subst s
      dsimp [η]
      linarith [min_le_right (b-c) (g t-c)]
  have hkeep := eventually_mesh_keep_through_cut ha hu hη hpre hFine
  obtain ⟨hgrid, _⟩ := tendsto_tagged_mesh_jump_pair ha hg ht (hb.trans hside) hu
  refine ⟨D, fun ε hε => ?_⟩
  have hgeo := eventually_pointed_root_handoff_at_mesh ha hℓ hℓInf hg ht hu hb hreg hcut hfreeze htag hside hfirst hε
  filter_upwards [ha, hD, hkeep, hgrid, hgeo, hFine.eventually_const_lt (half_lt_self hc),
    hFine.eventually_lt hcut hcb] with n han ⟨S,hS,hbig⟩ hkeep hgrid hgeo hFine' hlt
  obtain ⟨j,T,d,slot,B,hnext,hdmem,hidx,hroot,hslot,hB,hfrozen,hmass⟩ := hgeo
  have hl : 0 < (ℓ n : ℝ) := Nat.cast_pos.mpr (hℓ n)
  have hn : fine n ≤ cutoff n := by
    have H := (div_lt_div_iff_of_pos_right hl).mp hlt
    exact (Nat.cast_lt.mp H).le
  have hcount : Monotone T.peels := monotone_nat_of_le_succ (fun i => by
    rw [FrontierMark.peels]
    exact Nat.le_add_right ..)
  have hend : T.peels (j+1) = ⌊a n * align n t⌋₊ := by
    rw [FrontierMark.peels, ite_eq_left ⟨d,hdmem,hnext⟩, hidx, hgrid]
    exact Nat.sub_add_cancel (Nat.ceil_pos.mpr (mul_pos han (zero_le.trans_lt ((align n).strictMono ht))))
  have hkeep' (k : ℕ) (hk : k ≤ j+1) : fine n < (T.hole k).length / 2 := by
    have H := hkeep _ (hend ▸ hcount hk)
    change (fine n : ℝ) / ℓ n < (layerAlgorithm.perimPointed (m n) (T.peels k) : ℝ) / ℓ n at H
    exact (perimPointed_nat_eq_of_trace T hk) ▸ Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hl).mp H)
  have hS' (i : ℕ) (hi : i < T.peels (j+1))
      (hbig' : layerAlgorithm.perimPointed (m n) (i+1) + fine n < layerAlgorithm.perimPointed (m n) i) :
      i ∈ S := by
    apply hbig i (hend ▸ hi)
    have H : (layerAlgorithm.perimPointed (m n) (i+1) : ℝ) + fine n <
        layerAlgorithm.perimPointed (m n) i := by exact_mod_cast hbig'
    have hF : c/2 < (fine n : ℝ) / ℓ n := hFine'
    change c/2 < u n i - u n (i+1)
    dsimp only [u]
    rw [lt_div_iff₀ hl] at hF
    rw [← sub_div, lt_div_iff₀ hl]
    linarith
  obtain ⟨v,hv,hvlen⟩ :=
    exists_pointed_retainedAddress_length_le_large_drops T hkeep' S hS' j (Nat.le_succ j)
  obtain ⟨bit,hbit⟩ := exists_retainedSplitSlot_of_root_handoff_at_finer_cutoff T hnext hdmem
    (hroot j le_rfl) hslot hB hfrozen hn (hkeep' _ le_rfl) hv
  have hvD : v ∈ cutoffAddresses D :=
    (mem_cutoffAddresses_iff D).mpr (hvlen.trans (Finset.card_filter_le .. |>.trans hS))
  rw [← daughterHalfPerim_cast_of_slot hslot] at hmass
  exact ⟨j,T,d,slot,B,⟨v,hvD⟩,bit,hnext,hdmem,hidx,hroot,hslot,hB,hfrozen,hbit,hmass⟩

/-- The window estimates at a finer cutoff give a good ordinary
continuation window at the first marked handoff of the original cutoff. -/
theorem eventually_pointed_handoff_birth_has_good_window
    {m : ℕ → PMap} [∀ n, Finite (m n).map.Dart] {cutoff fine ℓ : ℕ → ℕ}
    {a : ℕ → ℝ≥0} (ha : ∀ᶠ n in atTop, 0 < a n) (hℓ : ∀ n, 0 < ℓ n)
    (hℓInf : Tendsto ℓ atTop atTop) {g : Path} (hg : IsCadlag g)
    {align : ℕ → ℝ≥0 ≃o ℝ≥0} {t : ℝ≥0} (ht : 0 < t)
    (hu : TendstoUniformlyOn
      (fun n s => meshPath (a n) (fun k => (layerAlgorithm.perimPointed (m n) k : ℝ) / ℓ n) (align n s))
      g atTop (Iic t))
    {b c : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g)
    (hcut : Tendsto (fun n => (cutoff n : ℝ) / ℓ n) atTop (𝓝 b))
    (hfreeze : watchFreezeTime b g = (t : ℝ≥0∞))
    (htag : 0 < g t) (hside : b < drop g t) (hfirst : ∀ s < t, drop g s ≤ b)
    (hc : 0 < c) (hctag : c < g t) (hcb : c < b)
    (hFine : Tendsto (fun n => (fine n : ℝ) / ℓ n) atTop (𝓝 c))
    (hwin : ∀ (k : ℕ) (v : List Bool) (bit : Bool), ∀ᶠ n in atTop, ∀ j slot,
      RetainedSplitSlot layerAlgorithm (fine n) v bit (m n).map (j+1) slot →
      ((k : ℝ)+1)⁻¹ * ℓ n ≤ daughterHalfPerim (m n).map (j+1) slot 0 →
      (daughterHalfPerim (m n).map (j+1) slot 0 : ℝ) ≤ ((k : ℝ)+1) * ℓ n →
      ¬ DaughterWindowBad (m n).map (j+1) slot (((k : ℝ)+1)⁻¹ * ℓ n)) :
    ∀ ε > (0 : ℝ), ∃ δ ∈ Ioo (0 : ℝ) ε, ∀ᶠ n in atTop, ∃ (j : ℕ)
      (T : FrontierMark layerAlgorithm (m n).map (fun d => (m n).pt ∈ fillingVertices d) (j+1))
      (d : (m n).map.Dart) (slot : ℕ) (B : List (m n).map.Dart),
      layerAlgorithm.next (m n).map (layerAlgorithm.explore (m n).map j) = some d ∧ d ∈ T.hole j ∧
      T.peels j = ⌈a n * align n t⌉₊ - 1 ∧
      (∀ k ≤ j, retainedRootAtPeel layerAlgorithm (m n).map (cutoff n) k = some (T.hole k)) ∧
      ((layerAlgorithm.explore (m n).map (j+1)).holes[slot]? = some B) ∧
      (B, some []) ∈ retainedAddresses layerAlgorithm (m n).map (cutoff n) (j+1) ∧
      (T.hole (j+1), none) ∈ retainedAddresses layerAlgorithm (m n).map (cutoff n) (j+1) ∧
      |(daughterHalfPerim (m n).map (j+1) slot 0 : ℝ) / ℓ n - drop g t| < ε ∧
      δ * ℓ n ≤ (cutoff n : ℝ)+1 ∧
      (cutoff n : ℝ) + δ * ℓ n ≤ daughterHalfPerim (m n).map (j+1) slot 0 ∧
      ¬ DaughterWindowBad (m n).map (j+1) slot (δ * ℓ n) := by
  intro ε hε
  obtain ⟨D,hD⟩ := eventually_pointed_handoff_birth_has_finer_split ha hℓ hℓInf hg ht hu hb hreg hcut
    hfreeze htag hside hfirst hc hctag hcb hFine
  obtain ⟨k,hδ,hδε,hδb,hsize⟩ := exists_windowScale_for_two_masses hb hε
    (x := fun _ => drop g t) (fun _ => hside)
  let δ : ℝ := ((k : ℝ)+1)⁻¹
  obtain ⟨e,he,hgap⟩ := exists_between (hsize false).1
  let η := min ε (min (drop g t - e) (((k : ℝ)+1)-drop g t))
  have hη : 0 < η := lt_min hε (lt_min (sub_pos.mpr hgap) (sub_pos.mpr (hsize false).2))
  have hW : ∀ᶠ n in atTop, ∀ (v : cutoffAddresses D) (bit : Bool), ∀ j slot,
      RetainedSplitSlot layerAlgorithm (fine n) v.val bit (m n).map (j+1) slot →
      δ * ℓ n ≤ daughterHalfPerim (m n).map (j+1) slot 0 →
      (daughterHalfPerim (m n).map (j+1) slot 0 : ℝ) ≤ ((k : ℝ)+1) * ℓ n →
      ¬ DaughterWindowBad (m n).map (j+1) slot (δ * ℓ n) :=
    eventually_all.mpr fun v => eventually_all.mpr fun bit => hwin k v.val bit
  refine ⟨δ, ⟨hδ,hδε⟩, ?_⟩
  have he' : b < e - δ := by change b + δ < e at he; linarith
  filter_upwards [hD η hη, hW, hcut.eventually_const_lt hδb, hcut.eventually_lt_const he'] with n hn hw hδn hen
  obtain ⟨j,T,d,slot,B,v,bit,hnext,hdmem,hidx,hroot,hslot,hB,hfrozen,hbit,hmass⟩ := hn
  let p := daughterHalfPerim (m n).map (j+1) slot 0
  have hl : 0 < (ℓ n : ℝ) := Nat.cast_pos.mpr (hℓ n)
  have hlo : e < (p : ℝ) / ℓ n := by
    have H := (abs_lt.mp (hmass.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).1
    change -(drop g t - e) < (p : ℝ) / ℓ n - drop g t at H
    linarith
  have hhi : (p : ℝ) / ℓ n < (k : ℝ)+1 := by
    have H := (abs_lt.mp (hmass.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).2
    change (p : ℝ) / ℓ n - drop g t < ((k : ℝ)+1)-drop g t at H
    linarith
  have hδn' : δ * ℓ n < (cutoff n : ℝ) := (lt_div_iff₀ hl).mp hδn
  have hen' : (cutoff n : ℝ) + δ * ℓ n ≤ p := by
    have H := (div_lt_iff₀ hl).mp hen
    have H' := (lt_div_iff₀ hl).mp hlo
    nlinarith
  have hsmall : δ * ℓ n ≤ (p : ℝ) :=
    (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) (cutoff n))).trans hen'
  exact ⟨j,T,d,slot,B,hnext,hdmem,hidx,hroot,hslot,hB,hfrozen,hmass.trans_le (min_le_left _ _),
    by linarith, hen', hw v bit j slot hbit hsmall ((div_lt_iff₀ hl).mp hhi).le⟩

/-- A common subsequence of a pointed coupling has the window
estimates for all reciprocal cutoffs and all addresses. -/
theorem exists_subseq_pointed_good_windows_at_reciprocal_cutoffs
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {p : ℕ → ℕ} (hInf : Tendsto p atTop atTop)
    {W : Type*} [MeasurableSpace W] {μ : Measure W}
    {X : ℕ → W → PMap} (hX : ∀ n, MeasurePreserving (X n) μ (pointedBoltzmannLaw q (p n))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ w ∂μ, ∀ (f k : ℕ) (v : List Bool) (bit : Bool),
      ∀ᶠ n in atTop, ∀ j slot,
      RetainedSplitSlot layerAlgorithm (perimeterCutoff (((f : ℝ)+1)⁻¹) (p (φ n))) v bit
        (X (φ n) w).map (j+1) slot →
      ((k : ℝ)+1)⁻¹ * p (φ n) ≤ daughterHalfPerim (X (φ n) w).map (j+1) slot 0 →
      (daughterHalfPerim (X (φ n) w).map (j+1) slot 0 : ℝ) ≤ ((k : ℝ)+1) * p (φ n) →
      ¬ DaughterWindowBad (X (φ n) w).map (j+1) slot (((k : ℝ)+1)⁻¹ * p (φ n)) := by
  let δ (v : ℕ × ℕ) : ℝ := ((v.2 : ℝ)+1)⁻¹
  let M (v : ℕ × ℕ) : ℝ := (v.2 : ℝ)+1
  let K (v : ℕ × ℕ) (n : ℕ) := perimeterCutoff (((v.1 : ℝ)+1)⁻¹) (p n)
  have hδ (v : ℕ × ℕ) : 0 < δ v := by dsimp [δ]; positivity
  have hM (v : ℕ × ℕ) : 0 < M v := by dsimp [M]; positivity
  obtain ⟨φ,hφ,h⟩ :=
    exists_subseq_pointed_retainedSplit_good_windows_family hq hθ hInf hX K δ M δ hδ hM hδ
  exact ⟨φ,hφ,h.mono fun _ hw f k v bit => hw (f,k) v bit⟩

end GrowthFragmentationMartingales.T68W
