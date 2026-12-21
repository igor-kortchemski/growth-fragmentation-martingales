/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.CutTurn
public import GrowthFragmentationMartingales.Proofs.T68R.RetainedBranchReplay

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68R

open T68

private theorem clockwiseRises_map_of_lt {D E : Type*} (h : D → WithTop ℕ) (g : E → WithTop ℕ)
    (f : D → E) (first : D) (l : List D)
    (hf : ∀ a ∈ first :: l, ∀ b ∈ first :: l, g (f a) < g (f b) ↔ h a < h b) :
    clockwiseRises g (f first) (l.map f) = (clockwiseRises h first l).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, clockwiseRises, clockwiseRises, List.map_append]
    have hs : first :: l ⊆ first :: a :: l := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
    rw [ih (fun b hb c hc => hf b (hs hb) c (hs hc))]
    have hh : (l.map f).headD (f first) = f (l.headD first) := by cases l <;> rfl
    have hm : l.headD first ∈ first :: l := by cases l <;> simp
    rw [hh]
    simp only [hf a (by simp) _ (hs hm)]
    split <;> rfl

private theorem layerCandidates_map_of_lt {D E : Type*} (h : D → WithTop ℕ) (g : E → WithTop ℕ)
    (f : D → E) (l : List (List D))
    (hf : ∀ a ∈ l.flatten, ∀ b ∈ l.flatten, g (f a) < g (f b) ↔ h a < h b) :
    layerCandidates g (l.map (List.map f)) = (layerCandidates h l).map f := by
  unfold layerCandidates riseCandidates
  rw [List.map_append, ← List.map_flatten]
  congr 1
  rw [List.flatMap_map, List.map_flatMap]
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  rintro (_ | ⟨a, b⟩) hc
  · rfl
  · simp only [List.map_cons, boundaryRises]
    apply clockwiseRises_map_of_lt h g f a (a :: b)
    intro x hx y hy
    exact hf _ (List.mem_flatten.mpr ⟨_, hc, (List.mem_cons.mp hx).elim
      (fun he => he ▸ List.mem_cons_self ..) id⟩)
      _ (List.mem_flatten.mpr ⟨_, hc, (List.mem_cons.mp hy).elim
      (fun he => he ▸ List.mem_cons_self ..) id⟩)

private theorem firstMin_map_of_le {D E : Type*} (h : D → WithTop ℕ) (g : E → WithTop ℕ)
    (f : D → E) (l : List D)
    (hf : ∀ a ∈ l, ∀ b ∈ l, g (f a) ≤ g (f b) ↔ h a ≤ h b) :
    firstMin g (l.map f) = (firstMin h l).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, firstMin, firstMin, ih (fun b hb c hc => hf b (by simp [hb]) c (by simp [hc]))]
    cases hd : firstMin h l with
    | none => rfl
    | some b =>
      have hh := firstMin_spec h l
      rw [hd] at hh
      simp only [Option.map_some, hf a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hh.1)]
      split <;> rfl

private theorem layerCandidates_filter_middle {D : Type*} (h : D → WithTop ℕ)
    (l mid r : List (List D)) (hl : List.Disjoint l.flatten mid.flatten)
    (hr : List.Disjoint r.flatten mid.flatten) :
    (layerCandidates h (l ++ mid ++ r)).filter (fun a => decide (a ∈ mid.flatten)) =
      layerCandidates h mid := by
  let keep (a : D) := decide (a ∈ mid.flatten)
  have hc (z : List (List D)) (hd : List.Disjoint z.flatten mid.flatten) :
      ∀ a ∈ layerCandidates h z, keep a = false := by
    intro a ha
    exact decide_eq_false (List.disjoint_left.mp hd ((mem_layerCandidates ..).mp ha))
  have hm : ∀ a ∈ layerCandidates h mid, keep a = true :=
    fun a ha => decide_eq_true ((mem_layerCandidates ..).mp ha)
  have hf (z : List (List D)) (hd : List.Disjoint z.flatten mid.flatten) :
      (riseCandidates h z).filter keep = [] ∧ z.flatten.filter keep = [] := by
    constructor <;> apply List.filter_eq_nil_iff.mpr
    · exact fun a ha => by rw [hc z hd a (List.mem_append_left _ ha)]; decide
    · exact fun a ha => by rw [hc z hd a (List.mem_append_right _ ha)]; decide
  have hmid : (riseCandidates h mid).filter keep = riseCandidates h mid ∧
      mid.flatten.filter keep = mid.flatten := by
    constructor <;> apply List.filter_eq_self.mpr
    · exact fun a ha => hm a (List.mem_append_left _ ha)
    · exact fun a ha => hm a (List.mem_append_right _ ha)
  change (layerCandidates h (l ++ mid ++ r)).filter keep = _
  simp [layerCandidates, riseCandidates, List.filter_append, (hf l hl).2, (hf r hr).2,
    hmid.2, show (l.flatMap (boundaryRises h)).filter keep = [] from (hf l hl).1,
    show (r.flatMap (boundaryRises h)).filter keep = [] from (hf r hr).1,
    show (mid.flatMap (boundaryRises h)).filter keep = mid.flatMap (boundaryRises h) from hmid.1]

/-- The ambient explored height of a filling frontier side is its
intrinsic explored height plus the height of the cut. -/
theorem cut_exploredHeight_shift_of_mem {m : BMap} [Finite m.Dart] {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes) [Finite (H.filling hc).Dart]
    {r j k : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    {b : List (H.filling hc).Dart} (hb : b ∈ (layerAlgorithm.explore (H.filling hc) j).holes)
    (hb' : b.map (H.incl hc) ∈ (layerAlgorithm.explore m k).holes)
    {a : (H.filling hc).Dart} (ha : a ∈ b) :
    exploredHeight (layerAlgorithm.explore m k) (m.edge (H.incl hc a)) =
      (r : WithTop ℕ) + exploredHeight (layerAlgorithm.explore (H.filling hc) j) ((H.filling hc).edge a) := by
  let u := H.filling hc
  let f := H.incl hc
  have Fu := valid_of_edgeReachable (perimeter_pos u) (explore_reachable layerAlgorithm u j)
  have Fm := valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m k)
  rw [exploredHeight_eq (layerAlgorithm_exploredPath m k _
      (Fm.right_side (b.map f) hb' (f a) (List.mem_map_of_mem ha))),
    exploredHeight_eq (layerAlgorithm_exploredPath u j _ (Fu.right_side b hb a ha)),
    ← H.incl_edge hc a, cut_height_shift H hc hh]
  exact_mod_cast rfl

/-- At a uniform cut, whenever the next ambient peel belongs to the
cut's ordered subfrontier, it is the image of the next filling peel.
The comparison includes all the filling holes and preserves tie order. -/
theorem cut_layer_next_of_subfrontier {m : BMap} [Finite m.Dart] {e : WithHoles m.toRootedMap}
    (H : CutGeometry e) {c : List m.Dart} (hc : c ∈ e.holes) [Finite (H.filling hc).Dart]
    {r j k : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    {l s : List (List m.Dart)}
    (hs : (layerAlgorithm.explore m k).holes =
      l ++ (layerAlgorithm.explore (H.filling hc) j).holes.map (List.map (H.incl hc)) ++ s)
    {d : m.Dart} (hd : layerAlgorithm.next m (layerAlgorithm.explore m k) = some d)
    (hmid : d ∈ ((layerAlgorithm.explore (H.filling hc) j).holes.map (List.map (H.incl hc))).flatten) :
    (layerAlgorithm.next (H.filling hc) (layerAlgorithm.explore (H.filling hc) j)).map (H.incl hc) =
      some d := by
  let u := H.filling hc
  let f := H.incl hc
  let L := (layerAlgorithm.explore u j).holes
  let M := L.map (List.map f)
  let g (a : m.Dart) := exploredHeight (layerAlgorithm.explore m k) (m.edge a)
  let h (a : u.Dart) := exploredHeight (layerAlgorithm.explore u j) (u.edge a)
  have hnd := (frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m k)).nodup
  have hn : (l.flatten ++ M.flatten ++ s.flatten).Nodup := by
    simpa only [hs, List.flatten_append] using hnd
  have hl := (List.nodup_append'.mp (List.nodup_append'.mp hn).1).2.2
  have hr : List.Disjoint s.flatten M.flatten :=
    fun _ ha hb => (List.nodup_append'.mp hn).2.2 (List.mem_append_right _ hb) ha
  have hf (a : u.Dart) (ha : a ∈ L.flatten) :
      ∃ n : ℕ, h a = n ∧ g (f a) = ↑(r + n) := by
    obtain ⟨b, hb, ha⟩ := List.mem_flatten.mp ha
    have hb' : b.map f ∈ (layerAlgorithm.explore m k).holes := by
      rw [hs]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hb))
    have Fu := valid_of_edgeReachable (perimeter_pos u) (explore_reachable layerAlgorithm u j)
    have hx := exploredHeight_eq (layerAlgorithm_exploredPath u j _ (Fu.right_side b hb a ha))
    refine ⟨_, hx, ?_⟩
    exact (cut_exploredHeight_shift_of_mem H hc hh hb hb' ha).trans
      (congrArg ((r : WithTop ℕ) + ·) hx)
  have hlt : ∀ a ∈ L.flatten, ∀ b ∈ L.flatten, g (f a) < g (f b) ↔ h a < h b := by
    intro a ha b hb
    obtain ⟨x, hx, hx'⟩ := hf a ha
    obtain ⟨y, hy, hy'⟩ := hf b hb
    rw [hx, hy, hx', hy']
    exact WithTop.coe_lt_coe.trans (Nat.add_lt_add_iff_left.trans WithTop.coe_lt_coe.symm)
  have hle : ∀ a ∈ layerCandidates h L, ∀ b ∈ layerCandidates h L,
      g (f a) ≤ g (f b) ↔ h a ≤ h b := by
    intro a ha b hb
    simpa only [not_lt] using not_congr (hlt b ((mem_layerCandidates ..).mp hb) a ((mem_layerCandidates ..).mp ha))
  have hd' : firstMin g (layerCandidates g (l ++ M ++ s)) = some d := by
    simpa only [layerAlgorithm_next_eq_firstMin, hs] using hd
  have hd'' := firstMin_filter_of_selected g (fun a => decide (a ∈ M.flatten)) hd' (decide_eq_true hmid)
  rw [layerCandidates_filter_middle g l M s hl hr] at hd''
  change firstMin g (layerCandidates g (L.map (List.map f))) = some d at hd''
  rw [layerCandidates_map_of_lt h g f L hlt,
    firstMin_map_of_le h g f _ hle] at hd''
  simpa only [layerAlgorithm_next_eq_firstMin] using hd''

/-- Lift the filling's frontier darts and binary addresses into the
ambient map after the selected address has entered the cut. -/
@[expose] def cutLiftLabels {D E : Type*} (f : D → E) (a : List Bool)
    (u : List D × Option (List Bool)) : List E × Option (List Bool) :=
  (u.1.map f, u.2.map (a ++ ·))

private theorem labelCutoffDaughters_cutLift {m u : BMap} (f : u.Dart → m.Dart)
    (a : List Bool) (cutoff : ℕ) (v : Option (List Bool)) (l : List (List u.Dart)) :
    labelCutoffDaughters cutoff (v.map (a ++ ·)) (l.map (List.map f)) =
      (labelCutoffDaughters cutoff v l).map (cutLiftLabels f a) := by
  cases l with
  | nil => rfl
  | cons b l =>
    cases l with
    | nil =>
      by_cases h : cutoff < b.length / 2 <;> simp [labelCutoffDaughters, cutLiftLabels, h]
    | cons c l =>
      cases l with
      | nil =>
        by_cases hb : cutoff < b.length / 2 <;> by_cases hc : cutoff < c.length / 2 <;>
          cases v <;> simp [labelCutoffDaughters, cutLiftLabels, hb, hc, List.append_assoc]
      | cons d l =>
        simp only [labelCutoffDaughters, List.map_cons, List.length_map, List.map_map,
          cutLiftLabels, Function.comp_def]
        have hmap (z : List u.Dart) :
            Option.map (a ++ ·) (if cutoff < z.length / 2 then v else none) =
              (if cutoff < z.length / 2 then Option.map (a ++ ·) v else none) := by
          split <;> rfl
        simp only [hmap]

/-- Number of filling peels elapsed after a specified number of ambient
peels. Outside peels leave this index unchanged. -/
@[expose] noncomputable def cutReplayIndex {m : BMap} {start : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let j := cutReplayIndex H hc k
    match layerAlgorithm.next m (layerAlgorithm.explore m (start + k)) with
    | none => j
    | some d => if d ∈ ((layerAlgorithm.explore (H.filling hc) j).holes.map
        (List.map (H.incl hc))).flatten then j + 1 else j

private theorem retainedPeelUpdate_cutLift {m : BMap} [Finite m.Dart] {start j k cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) [Finite (H.filling hc).Dart]
    (a : List Bool) (v : List (H.filling hc).Dart × Option (List Bool))
    (hv : v ∈ retainedAddresses layerAlgorithm (H.filling hc) cutoff j)
    (hv' : v.1.map (H.incl hc) ∈ (layerAlgorithm.explore m k).holes)
    (d : (H.filling hc).Dart) :
    retainedPeelUpdate layerAlgorithm m cutoff k (H.incl hc d) (cutLiftLabels (H.incl hc) a v) =
      (retainedPeelUpdate layerAlgorithm (H.filling hc) cutoff j d v).map
        (cutLiftLabels (H.incl hc) a) := by
  have hb : v.1 ∈ (layerAlgorithm.explore (H.filling hc) j).holes := by
    rw [← retainedAddresses_map_fst layerAlgorithm _ cutoff j]
    exact List.mem_map_of_mem hv
  have hd : H.incl hc d ∈ v.1.map (H.incl hc) ↔ d ∈ v.1 := by
    rw [List.mem_map]
    exact ⟨fun ⟨x, hx, he⟩ => H.incl_injective hc he ▸ hx, fun hx => ⟨_, hx, rfl⟩⟩
  by_cases h : d ∈ v.1
  · have H' := cut_peelHole_image H hc (finite_hasFiniteApproximants m)
      (finite_hasFiniteApproximants (H.filling hc)) hb hv' h
    simp only [retainedPeelUpdate, cutLiftLabels, ite_eq_left h, ite_eq_left (hd.mpr h), H']
    exact labelCutoffDaughters_cutLift (H.incl hc) a cutoff v.2 _
  · simp only [retainedPeelUpdate, show (cutLiftLabels (H.incl hc) a v).1 = v.1.map (H.incl hc) from rfl,
      ite_eq_right h, ite_eq_right (hd.not.mpr h), List.map_cons, List.map_nil]

private theorem incomparable_cut_update {m : BMap} {cutoff n : ℕ} {d : m.Dart} {a : List Bool}
    {v z : List m.Dart × Option (List Bool)}
    (hv : IncomparableAddresses v.2 (some a))
    (hz : z ∈ retainedPeelUpdate layerAlgorithm m cutoff n d v) :
    IncomparableAddresses z.2 (some a) := by
  intro b t hb ht
  have he := Option.some.inj ht
  subst t
  obtain ⟨p, hp, hpb⟩ := prefix_of_retainedPeelUpdate hz hb
  obtain ⟨hla, hra⟩ := hv _ _ hp rfl
  refine ⟨fun h => hla (hpb.trans h), fun h => ?_⟩
  rcases List.prefix_or_prefix_of_prefix hpb h with H | H
  · exact hla H
  · exact hra H

/-- The entire labelled continuation frontier is a contiguous block in
the ambient labelled frontier. Its order, including frozen holes, is
preserved after every peel. -/
theorem cut_retainedAddresses_block {m : BMap} [Finite m.Dart] {start cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) [Finite (H.filling hc).Dart]
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (k : ℕ) :
    ∃ l s, retainedAddresses layerAlgorithm m cutoff (start + k) =
      l ++ (retainedAddresses layerAlgorithm (H.filling hc) cutoff (cutReplayIndex H hc k)).map
        (cutLiftLabels (H.incl hc) a) ++ s ∧
      ∀ v ∈ l ++ s, IncomparableAddresses v.2 (some a) := by
  let u := H.filling hc
  let f := H.incl hc
  let F := cutLiftLabels f a
  let A := layerAlgorithm
  induction k with
  | zero =>
    obtain ⟨l, s, hs⟩ := List.append_of_mem ha
    have hcut := cutoff_lt_of_mem_retainedAddresses A m cutoff start ha
    have hu : cutoff < (H.filling hc).boundary.length / 2 := by
      rwa [← cut_boundary_image H hc, List.length_map] at hcut
    refine ⟨l, s, by simpa [cutReplayIndex, retainedAddresses, hu, F, cutLiftLabels,
      cut_boundary_image H hc] using hs, ?_⟩
    have H := retainedAddresses_incomparable A m cutoff start
    rw [hs, List.pairwise_append, List.pairwise_cons] at H
    intro v hv b t hb ht
    rcases List.mem_append.mp hv with hv | hv
    · exact H.2.2 _ hv _ (List.mem_cons_self ..) _ _ hb ht
    · exact ⟨(H.2.1.1 _ hv _ _ ht hb).2, (H.2.1.1 _ hv _ _ ht hb).1⟩
  | succ k ih =>
    obtain ⟨l, s, hs, hout⟩ := ih
    let j := cutReplayIndex H hc k
    let M := (A.explore u j).holes.map (List.map f)
    have hholes : (A.explore m (start + k)).holes = l.map Prod.fst ++ M ++ s.map Prod.fst := by
      rw [← retainedAddresses_map_fst A m cutoff (start + k), hs, List.map_append, List.map_append,
        List.map_map]
      change _ ++ _ ++ _ = l.map Prod.fst ++ (A.explore u j).holes.map (List.map f) ++ s.map Prod.fst
      rw [← retainedAddresses_map_fst A u cutoff j, List.map_map]
      rfl
    rw [← Nat.add_assoc]
    cases hd : layerAlgorithm.next m (layerAlgorithm.explore m (start + k)) with
    | none =>
      exact ⟨l, s, by simpa only [retainedAddresses, cutReplayIndex, hd] using hs, hout⟩
    | some d =>
      let update := retainedPeelUpdate A m cutoff (start + k) d
      have hnext : retainedAddresses A m cutoff (start + k + 1) =
          (l.flatMap update) ++
          ((retainedAddresses A u cutoff j).map F).flatMap update ++ (s.flatMap update) := by
        rw [retainedAddresses, hd]
        change (retainedAddresses A m cutoff (start + k)).flatMap update = _
        rw [hs, List.flatMap_append, List.flatMap_append]
      have hout' : ∀ v ∈ l.flatMap update ++ s.flatMap update, IncomparableAddresses v.2 (some a) := by
        intro v hv
        rw [← List.flatMap_append] at hv
        obtain ⟨z, hz, hv⟩ := List.mem_flatMap.mp hv
        exact incomparable_cut_update (hout z hz) hv
      refine ⟨l.flatMap update, s.flatMap update, ?_, hout'⟩
      change retainedAddresses A m cutoff (start + k + 1) = _
      rw [hnext]
      by_cases hin : d ∈ M.flatten
      · have ht := cut_layer_next_of_subfrontier H hc hh hholes hd hin
        obtain ⟨x, hx, hxd⟩ := Option.map_eq_some_iff.mp ht
        have hindex : cutReplayIndex H hc (k + 1) = j + 1 := by
          rw [cutReplayIndex, hd]
          exact ite_eq_left hin
        rw [hindex, retainedAddresses, hx]
        congr 2
        rw [List.flatMap_map, List.map_flatMap]
        simp only [List.flatMap_def]
        apply congrArg List.flatten
        apply List.map_congr_left
        intro v hv
        have hz : v.1.map f ∈ (A.explore m (start + k)).holes := by
          rw [hholes]
          exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
            (show v.1 ∈ (A.explore u j).holes by
              rw [← retainedAddresses_map_fst A u cutoff j]
              exact List.mem_map_of_mem hv)))
        subst d
        exact retainedPeelUpdate_cutLift H hc a v hv hz x
      · have hindex : cutReplayIndex H hc (k + 1) = j := by
          rw [cutReplayIndex, hd]
          exact ite_eq_right hin
        rw [hindex]
        congr 2
        refine (List.flatMap_congr (g := fun v => [v]) ?_).trans (List.flatMap_singleton' _)
        intro v hv
        have hnv : d ∉ v.1 := by
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
          intro h
          apply hin
          exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem
            (show z.1 ∈ (A.explore u j).holes by
              rw [← retainedAddresses_map_fst A u cutoff j]
              exact List.mem_map_of_mem hz), h⟩
        simp only [update, retainedPeelUpdate, ite_eq_right hnv]

/-- Filtering the ambient frontier to live descendants of the selected
address gives exactly the lifted live frontier of the cut filling. -/
theorem cut_retainedBranchFrontier_eq {m : BMap} [Finite m.Dart] {start cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) [Finite (H.filling hc).Dart]
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (k : ℕ) :
    retainedBranchFrontier layerAlgorithm m cutoff a (start + k) =
      (retainedBranchFrontier layerAlgorithm (H.filling hc) cutoff [] (cutReplayIndex H hc k)).map
        (cutLiftLabels (H.incl hc) a) := by
  obtain ⟨l, s, h, hdis⟩ := cut_retainedAddresses_block H hc ha hh k
  have aux (v : List m.Dart × Option (List Bool)) (hv : v ∈ l ++ s) : ¬ belowAddress a v.2 := by
    rintro ⟨w, hw, hpre⟩
    exact (hdis v hv w a hw rfl).2 hpre
  have hl : l.filter (fun v => decide (belowAddress a v.2)) = [] :=
    List.filter_eq_nil_iff.mpr fun v hv h => aux v (List.mem_append_left _ hv) (of_decide_eq_true h)
  have hs : s.filter (fun v => decide (belowAddress a v.2)) = [] :=
    List.filter_eq_nil_iff.mpr fun v hv h => aux v (List.mem_append_right _ hv) (of_decide_eq_true h)
  rw [retainedBranchFrontier, h, List.filter_append, List.filter_append, hl, hs, List.nil_append,
    List.append_nil, List.filter_map, retainedBranchFrontier]
  congr 2
  funext v
  cases h : v.2 with
  | none => simp [cutLiftLabels, belowAddress, h]
  | some w => simp [cutLiftLabels, belowAddress, h, List.prefix_append]

theorem cutReplayIndex_holes {m : BMap} [Finite m.Dart] {start cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) [Finite (H.filling hc).Dart]
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r) (k : ℕ) :
    ∃ l s, (layerAlgorithm.explore m (start + k)).holes =
      l ++ (layerAlgorithm.explore (H.filling hc) (cutReplayIndex H hc k)).holes.map
        (List.map (H.incl hc)) ++ s := by
  obtain ⟨l, s, h, _⟩ := cut_retainedAddresses_block H hc ha hh k
  refine ⟨l.map Prod.fst, s.map Prod.fst, ?_⟩
  rw [← retainedAddresses_map_fst layerAlgorithm m cutoff (start + k), h,
    ← retainedAddresses_map_fst layerAlgorithm (H.filling hc) cutoff (cutReplayIndex H hc k)]
  simp only [List.map_append, List.map_map]
  rfl

/-- Presence of a descendant at an ambient peel epoch is equivalent to
presence of its relative address in the filling. The statement also
records the corresponding perimeter. -/
theorem cut_retainedAddresses_length_mem_iff {m : BMap} [Finite m.Dart] {start cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) [Finite (H.filling hc).Dart]
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (k : ℕ) (v : List Bool) (p : ℕ) :
    (∃ b : List m.Dart, (b, some (a ++ v)) ∈ retainedAddresses layerAlgorithm m cutoff (start + k) ∧
        b.length = p) ↔
      ∃ b : List (H.filling hc).Dart, (b, some v) ∈
        retainedAddresses layerAlgorithm (H.filling hc) cutoff (cutReplayIndex H hc k) ∧ b.length = p := by
  have H' := cut_retainedBranchFrontier_eq H hc ha hh k
  constructor
  · rintro ⟨b, hb, hp⟩
    have HB : (b, some (a ++ v)) ∈ retainedBranchFrontier layerAlgorithm m cutoff a (start + k) :=
      List.mem_filter.mpr ⟨hb, decide_eq_true ⟨_, rfl, List.prefix_append ..⟩⟩
    rw [H'] at HB
    obtain ⟨⟨d, o⟩, hd, he⟩ := List.mem_map.mp HB
    have ho := congrArg Prod.snd he
    have hlen : d.length = b.length := by simpa [cutLiftLabels] using congrArg (List.length ∘ Prod.fst) he
    cases o with
    | none => contradiction
    | some w =>
      have hw : w = v := by simpa only [List.append_right_inj] using Option.some.inj ho
      exact ⟨d, hw ▸ (List.mem_filter.mp hd).1, hlen.trans hp⟩
  · rintro ⟨b, hb, hp⟩
    have HB : (b, some v) ∈ retainedBranchFrontier layerAlgorithm (H.filling hc) cutoff [] (cutReplayIndex H hc k) :=
      List.mem_filter.mpr ⟨hb, decide_eq_true ⟨v, rfl, List.nil_prefix⟩⟩
    have HM : (b.map (H.incl hc), some (a ++ v)) ∈
        retainedBranchFrontier layerAlgorithm m cutoff a (start + k) :=
      H'.symm ▸ List.mem_map_of_mem HB
    exact ⟨_, (List.mem_filter.mp HM).1, by simpa only [List.length_map] using hp⟩

/-- At each ambient step the filling either waits, or peels exactly the
preimage dart with its intrinsic height shifted by the cut height. -/
theorem cutReplayIndex_step {m : BMap} [Finite m.Dart] {start cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) [Finite (H.filling hc).Dart]
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (k : ℕ) :
    let j := cutReplayIndex H hc k
    cutReplayIndex H hc (k + 1) = j ∨
      (cutReplayIndex H hc (k + 1) = j + 1 ∧
        ∃ d : (H.filling hc).Dart,
          layerAlgorithm.next (H.filling hc) (layerAlgorithm.explore (H.filling hc) j) = some d ∧
          layerAlgorithm.next m (layerAlgorithm.explore m (start + k)) = some (H.incl hc d) ∧
          faceHeight m.toRootedMap (m.leftFace (m.edge (H.incl hc d))) =
            r + faceHeight (H.filling hc).toRootedMap ((H.filling hc).leftFace ((H.filling hc).edge d))) := by
  intro j
  cases hd : layerAlgorithm.next m (layerAlgorithm.explore m (start + k)) with
  | none => exact Or.inl (by rw [cutReplayIndex, hd])
  | some d =>
    by_cases h : d ∈ ((layerAlgorithm.explore (H.filling hc) j).holes.map (List.map (H.incl hc))).flatten
    · obtain ⟨l, s, hs⟩ := cutReplayIndex_holes H hc ha hh k
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp
        (cut_layer_next_of_subfrontier H hc hh hs hd h)
      refine Or.inr ⟨by rw [cutReplayIndex, hd]; exact ite_eq_left h, e, he, rfl, ?_⟩
      rw [← H.incl_edge hc e, cut_height_shift H hc hh]
    · exact Or.inl (by rw [cutReplayIndex, hd]; exact ite_eq_right h)

end GrowthFragmentationMartingales.T68R
