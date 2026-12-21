/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.CutFrontierReplay
public import GrowthFragmentationMartingales.Proofs.T68R.GlobalBirth

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68R

open T68

private theorem cut_exploredHeight_shift_le_iff {m : BMap} [Finite m.Dart] {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes) [Finite (H.filling hc).Dart]
    {r j k h : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    {b : List (H.filling hc).Dart} (hb : b ∈ (layerAlgorithm.explore (H.filling hc) j).holes)
    (hb' : b.map (H.incl hc) ∈ (layerAlgorithm.explore m k).holes)
    {a : (H.filling hc).Dart} (ha : a ∈ b) :
    (↑(r + h) : WithTop ℕ) ≤ exploredHeight (layerAlgorithm.explore m k) (m.edge (H.incl hc a)) ↔
      (h : WithTop ℕ) ≤ exploredHeight (layerAlgorithm.explore (H.filling hc) j) ((H.filling hc).edge a) := by
  let u := H.filling hc
  have Fu := valid_of_edgeReachable (perimeter_pos u) (explore_reachable layerAlgorithm u j)
  rw [cut_exploredHeight_shift_of_mem H hc hh hb hb' ha,
    exploredHeight_eq (layerAlgorithm_exploredPath u j _ (Fu.right_side b hb a ha))]
  have H' (x : ℕ) : ((r : WithTop ℕ) + ↑x) = ↑(r + x) := by exact_mod_cast rfl
  rw [H']
  exact WithTop.coe_le_coe.trans (Nat.add_le_add_iff_left.trans WithTop.coe_le_coe.symm)

/-- An ambient first settled frontier at or after the cut corresponds
to the filling's own first settled frontier at the shifted height. -/
theorem firstSettled_cutReplayIndex {m : BMap} [Finite m.Dart] {start cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) [Finite (H.filling hc).Dart]
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    {k h : ℕ} (hk : FirstSettled m (r + h) (start + k)) :
    FirstSettled (H.filling hc) h (cutReplayIndex H hc k) := by
  let u := H.filling hc
  let f := H.incl hc
  let A := layerAlgorithm
  let J := cutReplayIndex H hc
  have hmem {v : ℕ} {b : List u.Dart} (hb : b ∈ (A.explore u (J v)).holes) :
      b.map f ∈ (A.explore m (start + v)).holes := by
    obtain ⟨l, s, hs⟩ := cutReplayIndex_holes H hc ha hh v
    rw [hs]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hb))
  obtain ⟨j, hj⟩ := exists_firstSettled u (finite_hasFiniteApproximants u) h
  have bound (v : ℕ) (hv : v ≤ k) : J v ≤ j := by
    induction v with
    | zero => exact Nat.zero_le j
    | succ v ih =>
      have hle := ih (Nat.le_of_succ_le hv)
      change cutReplayIndex H hc (v + 1) ≤ j
      rw [cutReplayIndex]
      cases hd : layerAlgorithm.next m (layerAlgorithm.explore m (start + v)) with
      | none => exact hle
      | some d =>
        change (if d ∈ ((A.explore u (J v)).holes.map (List.map f)).flatten then J v + 1 else J v) ≤ j
        by_cases hin : d ∈ ((A.explore u (J v)).holes.map (List.map f)).flatten
        · rw [ite_eq_left hin]
          by_contra hn
          have hej : J v = j := by omega
          obtain ⟨b, hb, hd'⟩ := List.mem_flatten.mp hin
          obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd'
          have hlocal := hj.1 b' (hej ▸ hb') x hx
          rw [← hej] at hlocal
          have hhigh := (cut_exploredHeight_shift_le_iff H hc hh hb' (hmem hb') hx).mpr hlocal
          exact hk.2 (start + v) (by omega) (fun b hb y hy =>
            hhigh.trans (layerAlgorithm_min hd b hb y hy))
        · rw [ite_eq_right hin]
          exact hle
  have hs : LayerSettled h (A.explore u (J k)) := fun b hb x hx =>
    (cut_exploredHeight_shift_le_iff H hc hh hb (hmem hb) hx).mp
      (hk.1 (b.map f) (hmem hb) (f x) (List.mem_map_of_mem hx))
  have he : J k = j := (bound k le_rfl).antisymm (le_of_not_gt fun hjk => hj.2 _ hjk hs)
  change FirstSettled u h (J k)
  rwa [he]

/-- At a settled frontier a present address is read at the length of
its unique cycle. -/
theorem retainedLabelAt_of_mem {m : BMap} {r n ℓ cutoff : ℕ}
    (h : FirstSettled m r n) {c : List m.Dart} {a : List Bool}
    (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff n) :
    retainedLabelAt ℓ cutoff r m a = (c.length : ℝ) / 2 / ℓ := by
  rw [retainedLabelAt_of_firstSettled h]
  let L := retainedAddresses layerAlgorithm m cutoff n
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha
  have hi' : L[i.val] = (c, some a) := by simpa only [List.get_eq_getElem] using hi
  have hex : ∃ q : Fin L.length, L[q.val].2 = some a := ⟨i, congrArg Prod.snd hi'⟩
  rw [dite_eq_left hex]
  have he := retainedAddresses_index_unique layerAlgorithm m cutoff n i hex.choose a
    (congrArg Prod.snd hi') hex.choose_spec
  have hc := (congrArg (fun q : Fin L.length => L[q.val]) he).symm.trans hi'
  rw [hc]

theorem retainedLabelAt_of_not_mem {m : BMap} {r n ℓ cutoff : ℕ}
    (h : FirstSettled m r n) {a : List Bool}
    (ha : ¬ ∃ c, (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff n) :
    retainedLabelAt ℓ cutoff r m a = 0 := by
  rw [retainedLabelAt_of_firstSettled h, dite_eq_right]
  rintro ⟨i, hi⟩
  exact ha ⟨_, by rw [← hi, Prod.mk.eta]; exact List.getElem_mem i.isLt⟩

/-- Every retained descendant coordinate after the cut is exactly the
intrinsic coordinate of the filling, at the same normalization and
the shifted height. -/
theorem retainedLabelAt_eq_cut {m : BMap} [Finite m.Dart] {start cutoff ℓ : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) [Finite (H.filling hc).Dart]
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    {k h : ℕ} (hk : FirstSettled m (r + h) (start + k)) (v : List Bool) :
    retainedLabelAt ℓ cutoff (r + h) m (a ++ v) =
      retainedLabelAt ℓ cutoff h (H.filling hc) v := by
  let u := H.filling hc
  let j := cutReplayIndex H hc k
  have hfirst := firstSettled_cutReplayIndex H hc ha hh hk
  have H' := cut_retainedBranchFrontier_eq H hc ha hh k
  by_cases hv : ∃ b, (b, some v) ∈ retainedAddresses layerAlgorithm u cutoff j
  · obtain ⟨b, hb⟩ := hv
    have HB : (b, some v) ∈ retainedBranchFrontier layerAlgorithm u cutoff [] j :=
      List.mem_filter.mpr ⟨hb, decide_eq_true ⟨v, rfl, List.nil_prefix⟩⟩
    have HM : (b.map (H.incl hc), some (a ++ v)) ∈
        retainedBranchFrontier layerAlgorithm m cutoff a (start + k) :=
      H'.symm ▸ List.mem_map_of_mem HB
    rw [retainedLabelAt_of_mem hk (List.mem_filter.mp HM).1,
      retainedLabelAt_of_mem hfirst hb, List.length_map]
  · rw [retainedLabelAt_of_not_mem hfirst hv, retainedLabelAt_of_not_mem hk]
    rintro ⟨b, hb⟩
    have HB : (b, some (a ++ v)) ∈ retainedBranchFrontier layerAlgorithm m cutoff a (start + k) :=
      List.mem_filter.mpr ⟨hb, decide_eq_true ⟨_, rfl, List.prefix_append ..⟩⟩
    rw [H'] at HB
    obtain ⟨⟨d, o⟩, hd, he⟩ := List.mem_map.mp HB
    have ho := congrArg Prod.snd he
    cases o with
    | none => contradiction
    | some w =>
      have hw : w = v := by simpa only [List.append_right_inj] using Option.some.inj ho
      exact hv ⟨d, hw ▸ (List.mem_filter.mp hd).1⟩

/-- The complete post-cut height readout is intrinsic to the filling
once all ambient first-settled times at the shifted heights lie after
the cut. -/
theorem retainedHeightReadout_eq_cut {m : BMap} [Finite m.Dart] {start cutoff ℓ : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) [Finite (H.filling hc).Dart]
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (hbefore : ∀ n < start, ¬ LayerSettled r (layerAlgorithm.explore m n)) :
    (fun h v => retainedLabelAt ℓ cutoff (r + h) m (a ++ v)) =
      (fun h v => retainedLabelAt ℓ cutoff h (H.filling hc) v) := by
  funext h v
  obtain ⟨n, hn⟩ := exists_firstSettled m (finite_hasFiniteApproximants m) (r + h)
  have hle : start ≤ n := by
    by_contra! hlt
    exact hbefore n hlt (fun b hb d hd =>
      (WithTop.coe_le_coe.mpr (Nat.le_add_right r h)).trans (hn.1 b hb d hd))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact retainedLabelAt_eq_cut H hc ha hh hn v

theorem retainedHeightReadout_eq_of_finiteIso {m u : BMap} [Finite m.Dart] (hi : m.Iso u)
    (ℓ cutoff r : ℕ) (v : List Bool) :
    retainedLabelAt ℓ cutoff r m v = retainedLabelAt ℓ cutoff r u v := by
  obtain ⟨n, hn⟩ := exists_firstSettled m (finite_hasFiniteApproximants m) r
  exact retainedLabelAt_eq_of_same hn (explore_same_of_finiteIso layerAlgorithm hi n) ℓ cutoff v

end GrowthFragmentationMartingales.T68R
