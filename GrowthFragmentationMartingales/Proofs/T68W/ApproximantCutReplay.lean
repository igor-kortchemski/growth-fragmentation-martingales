/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.CutBirthReadout
public import GrowthFragmentationMartingales.Proofs.T68.MarkedCut

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68W

open T68 T68R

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
private theorem cut_exploredHeight_shift_of_mem_of_approximants {m : BMap} {start : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) (hm : HasFiniteApproximants m)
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
  rw [exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m hm k _
      (Fm.right_side (b.map f) hb' (f a) (List.mem_map_of_mem ha))),
    exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants u (cut_hasFiniteApproximants hm _ _ hc H) j _ (Fu.right_side b hb a ha)),
    ← H.incl_edge hc a, cut_height_shift H hc hh]
  exact_mod_cast rfl

/-- At a uniform cut, whenever the next ambient peel belongs to the
cut's ordered subfrontier, it is the image of the next filling peel.
The comparison includes all the filling holes and preserves tie order. -/
private theorem cut_layer_next_of_subfrontier_of_approximants {m : BMap} {start : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) (hm : HasFiniteApproximants m)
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
  obtain ⟨v, hv, f', hf'⟩ := exists_finite_explore_same layerAlgorithm m hm k
  let : Finite v.Dart := hv
  have hnd := (frontier_of_same hf'
    (frontier_of_reachable (perimeter_pos v) (explore_reachable layerAlgorithm v k))
    (valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m k))
    (frontier_chain_of_reachable (explore_reachable layerAlgorithm v k))).nodup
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
    have hx := exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants u (cut_hasFiniteApproximants hm _ _ hc H) j _ (Fu.right_side b hb a ha))
    refine ⟨_, hx, ?_⟩
    exact (cut_exploredHeight_shift_of_mem_of_approximants H hc hm hh hb hb' ha).trans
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

private theorem retainedPeelUpdate_cutLift {m : BMap} {start j k cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) (hm : HasFiniteApproximants m)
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
  · have H' := cut_peelHole_image H hc hm
      (cut_hasFiniteApproximants hm _ _ hc H) hb hv' h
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
private theorem cut_retainedAddresses_block_of_approximants {m : BMap} {start cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) (hm : HasFiniteApproximants m)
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
      · have ht := cut_layer_next_of_subfrontier_of_approximants H hc hm hh hholes hd hin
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
        exact retainedPeelUpdate_cutLift H hc hm a v hv hz x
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
private theorem cut_retainedBranchFrontier_eq_of_approximants {m : BMap} {start cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) (hm : HasFiniteApproximants m)
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (k : ℕ) :
    retainedBranchFrontier layerAlgorithm m cutoff a (start + k) =
      (retainedBranchFrontier layerAlgorithm (H.filling hc) cutoff [] (cutReplayIndex H hc k)).map
        (cutLiftLabels (H.incl hc) a) := by
  obtain ⟨l, s, h, hdis⟩ := cut_retainedAddresses_block_of_approximants H hc hm ha hh k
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

private theorem cutReplayIndex_holes_of_approximants {m : BMap} {start cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) (hm : HasFiniteApproximants m)
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r) (k : ℕ) :
    ∃ l s, (layerAlgorithm.explore m (start + k)).holes =
      l ++ (layerAlgorithm.explore (H.filling hc) (cutReplayIndex H hc k)).holes.map
        (List.map (H.incl hc)) ++ s := by
  obtain ⟨l, s, h, _⟩ := cut_retainedAddresses_block_of_approximants H hc hm ha hh k
  refine ⟨l.map Prod.fst, s.map Prod.fst, ?_⟩
  rw [← retainedAddresses_map_fst layerAlgorithm m cutoff (start + k), h,
    ← retainedAddresses_map_fst layerAlgorithm (H.filling hc) cutoff (cutReplayIndex H hc k)]
  simp only [List.map_append, List.map_map]
  rfl

/-- Presence of a descendant at an ambient peel epoch is equivalent to
presence of its relative address in the filling. The statement also
records the corresponding perimeter. -/
private theorem cut_retainedAddresses_length_mem_iff_of_approximants {m : BMap} {start cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) (hm : HasFiniteApproximants m)
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (k : ℕ) (v : List Bool) (p : ℕ) :
    (∃ b : List m.Dart, (b, some (a ++ v)) ∈ retainedAddresses layerAlgorithm m cutoff (start + k) ∧
        b.length = p) ↔
      ∃ b : List (H.filling hc).Dart, (b, some v) ∈
        retainedAddresses layerAlgorithm (H.filling hc) cutoff (cutReplayIndex H hc k) ∧ b.length = p := by
  have H' := cut_retainedBranchFrontier_eq_of_approximants H hc hm ha hh k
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
private theorem cutReplayIndex_step_of_approximants {m : BMap} {start cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) (hm : HasFiniteApproximants m)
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
    · obtain ⟨l, s, hs⟩ := cutReplayIndex_holes_of_approximants H hc hm ha hh k
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp
        (cut_layer_next_of_subfrontier_of_approximants H hc hm hh hs hd h)
      refine Or.inr ⟨by rw [cutReplayIndex, hd]; exact ite_eq_left h, e, he, rfl, ?_⟩
      rw [← H.incl_edge hc e, cut_height_shift H hc hh]
    · exact Or.inl (by rw [cutReplayIndex, hd]; exact ite_eq_right h)

private theorem cut_exploredHeight_shift_le_iff {m : BMap} {start : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) (hm : HasFiniteApproximants m)
    {r j k h : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    {b : List (H.filling hc).Dart} (hb : b ∈ (layerAlgorithm.explore (H.filling hc) j).holes)
    (hb' : b.map (H.incl hc) ∈ (layerAlgorithm.explore m k).holes)
    {a : (H.filling hc).Dart} (ha : a ∈ b) :
    (↑(r + h) : WithTop ℕ) ≤ exploredHeight (layerAlgorithm.explore m k) (m.edge (H.incl hc a)) ↔
      (h : WithTop ℕ) ≤ exploredHeight (layerAlgorithm.explore (H.filling hc) j) ((H.filling hc).edge a) := by
  let u := H.filling hc
  have Fu := valid_of_edgeReachable (perimeter_pos u) (explore_reachable layerAlgorithm u j)
  rw [cut_exploredHeight_shift_of_mem_of_approximants H hc hm hh hb hb' ha,
    exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants u (cut_hasFiniteApproximants hm _ _ hc H) j _ (Fu.right_side b hb a ha))]
  have H' (x : ℕ) : ((r : WithTop ℕ) + ↑x) = ↑(r + x) := by exact_mod_cast rfl
  rw [H']
  exact WithTop.coe_le_coe.trans (Nat.add_le_add_iff_left.trans WithTop.coe_le_coe.symm)

/-- An ambient first settled frontier at or after the cut corresponds
to the filling's own first settled frontier at the shifted height. -/
private theorem firstSettled_cutReplayIndex_of_approximants {m : BMap} {start cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) (hm : HasFiniteApproximants m)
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
    obtain ⟨l, s, hs⟩ := cutReplayIndex_holes_of_approximants H hc hm ha hh v
    rw [hs]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hb))
  obtain ⟨j, hj⟩ := exists_firstSettled u (cut_hasFiniteApproximants hm _ _ hc H) h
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
          have hhigh := (cut_exploredHeight_shift_le_iff H hc hm hh hb' (hmem hb') hx).mpr hlocal
          exact hk.2 (start + v) (by omega) (fun b hb y hy =>
            hhigh.trans (layerAlgorithm_min hd b hb y hy))
        · rw [ite_eq_right hin]
          exact hle
  have hs : LayerSettled h (A.explore u (J k)) := fun b hb x hx =>
    (cut_exploredHeight_shift_le_iff H hc hm hh hb (hmem hb) hx).mp
      (hk.1 (b.map f) (hmem hb) (f x) (List.mem_map_of_mem hx))
  have he : J k = j := (bound k le_rfl).antisymm (le_of_not_gt fun hjk => hj.2 _ hjk hs)
  change FirstSettled u h (J k)
  rwa [he]

/-- Every retained descendant coordinate after the cut is exactly the
intrinsic coordinate of the filling, at the same normalization and
the shifted height. -/
private theorem retainedLabelAt_eq_cut_of_approximants {m : BMap} {start cutoff ℓ : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) (hm : HasFiniteApproximants m)
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    {k h : ℕ} (hk : FirstSettled m (r + h) (start + k)) (v : List Bool) :
    retainedLabelAt ℓ cutoff (r + h) m (a ++ v) =
      retainedLabelAt ℓ cutoff h (H.filling hc) v := by
  let u := H.filling hc
  let j := cutReplayIndex H hc k
  have hfirst := firstSettled_cutReplayIndex_of_approximants H hc hm ha hh hk
  have H' := cut_retainedBranchFrontier_eq_of_approximants H hc hm ha hh k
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
private theorem retainedHeightReadout_eq_cut_of_approximants {m : BMap} {start cutoff ℓ : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) (hm : HasFiniteApproximants m)
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (hbefore : ∀ n < start, ¬ LayerSettled r (layerAlgorithm.explore m n)) :
    (fun h v => retainedLabelAt ℓ cutoff (r + h) m (a ++ v)) =
      (fun h v => retainedLabelAt ℓ cutoff h (H.filling hc) v) := by
  funext h v
  obtain ⟨n, hn⟩ := exists_firstSettled m hm (r + h)
  have hle : start ≤ n := by
    by_contra! hlt
    exact hbefore n hlt (fun b hb d hd =>
      (WithTop.coe_le_coe.mpr (Nat.le_add_right r h)).trans (hn.1 b hb d hd))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact retainedLabelAt_eq_cut_of_approximants H hc hm ha hh hn v

/-- Every actual peel of the filling is replayed by an ambient peel. -/
private theorem exists_cutReplayIndex_peel_of_approximants {m : BMap} {start cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) (hm : HasFiniteApproximants m)
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (hbefore : ∀ n < start, ¬ LayerSettled r (layerAlgorithm.explore m n))
    {j : ℕ} {d : (H.filling hc).Dart}
    (hd : layerAlgorithm.next (H.filling hc) (layerAlgorithm.explore (H.filling hc) j) = some d) :
    ∃ k, cutReplayIndex H hc k = j ∧ cutReplayIndex H hc (k + 1) = j + 1 ∧
      layerAlgorithm.next m (layerAlgorithm.explore m (start + k)) = some (H.incl hc d) ∧
      boundarySideHeight m (H.incl hc d) = r + boundarySideHeight (H.filling hc) d := by
  let u := H.filling hc
  let A := layerAlgorithm
  let J := cutReplayIndex H hc
  let h := boundarySideHeight u d + 1
  obtain ⟨n, hn⟩ := exists_firstSettled m hm (r + h)
  have hle : start ≤ n := by
    by_contra! hlt
    exact hbefore n hlt (fun b hb x hx =>
      (WithTop.coe_le_coe.mpr (Nat.le_add_right r h)).trans (hn.1 b hb x hx))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  have HJ := firstSettled_cutReplayIndex_of_approximants H hc hm ha hh hn
  have hlt : j < J k := by
    by_contra! hh'
    have hsettled := layerSettled_mono_time (cut_hasFiniteApproximants hm _ _ hc H) hh' HJ.1
    obtain ⟨b, hb, hdb⟩ := A.mem_hole u _ d hd
    have V := valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u j)
    have hlow := hsettled b hb d hdb
    rw [exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants u (cut_hasFiniteApproximants hm _ _ hc H) j _ (V.right_side b hb d hdb))] at hlow
    exact (Nat.not_succ_le_self (boundarySideHeight u d)) (WithTop.coe_le_coe.mp hlow)
  let hex : ∃ v, j < J v := ⟨k, hlt⟩
  let v := Nat.find hex
  have hv : j < J v := Nat.find_spec hex
  have hv0 : v ≠ 0 := by
    intro hzero
    rw [hzero] at hv
    exact Nat.not_lt_zero _ hv
  obtain ⟨w, hw⟩ := Nat.exists_eq_succ_of_ne_zero hv0
  have hwle : J w ≤ j := le_of_not_gt (Nat.find_min hex (show w < Nat.find hex by omega))
  rw [hw] at hv
  rcases cutReplayIndex_step_of_approximants H hc hm ha hh w with he | ⟨he, d', hd', hdm, hheight⟩
  · change J (w + 1) = J w at he
    change j < J (w + 1) at hv
    omega
  · change J (w + 1) = J w + 1 at he
    change j < J (w + 1) at hv
    have hj : J w = j := by omega
    have hd'' : A.next u (A.explore u (J w)) = some d := by rw [hj]; exact hd
    have hdd : d' = d := Option.some.inj (hd'.symm.trans hd'')
    subst d'
    exact ⟨w, hj, he.trans (congrArg (· + 1) hj), hdm, hheight⟩

private theorem not_child_present_with_parent {m : BMap} {cutoff n : ℕ} {a : List Bool} {bit : Bool}
    {b c : List m.Dart}
    (hb : (b, some a) ∈ retainedAddresses layerAlgorithm m cutoff n)
    (hc : (c, some (a ++ [bit])) ∈ retainedAddresses layerAlgorithm m cutoff n) : False := by
  let L := retainedAddresses layerAlgorithm m cutoff n
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hb
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hc
  have hi' : L[i.val] = (b, some a) := by simpa only [List.get_eq_getElem] using hi
  have hj' : L[j.val] = (c, some (a ++ [bit])) := by simpa only [List.get_eq_getElem] using hj
  have H := List.pairwise_iff_getElem.mp (retainedAddresses_incomparable layerAlgorithm m cutoff n)
  rcases lt_trichotomy i.val j.val with h | h | h
  · have HH := H i j i.isLt j.isLt h
    rw [hi', hj'] at HH
    exact (HH _ _ rfl rfl).1 (List.prefix_append ..)
  · have he : i = j := Fin.ext h
    subst j
    rw [hi'] at hj'
    have hv := congrArg (fun x : List m.Dart × Option (List Bool) => x.2.map List.length) hj'
    simp only [Option.map_some, Option.some.injEq, List.length_append, List.length_singleton] at hv
    omega
  · have HH := H j i j.isLt i.isLt h
    rw [hi', hj'] at HH
    exact (HH _ _ rfl rfl).2 (List.prefix_append ..)

/-- The ambient birth marks after a uniform cut agree with the
filling's birth marks after translating addresses and heights. -/
private theorem retainedBirthMark_iff_cut_of_approximants {m : BMap} {start cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) (hm : HasFiniteApproximants m)
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (hbefore : ∀ n < start, ¬ LayerSettled r (layerAlgorithm.explore m n))
    (v : List Bool) (bit : Bool) (height size : ℕ) :
    RetainedBirthMark m cutoff start (a ++ v) bit (r + height) size ↔
      RetainedBirthMark (H.filling hc) cutoff 0 v bit height size := by
  let u := H.filling hc
  let J := cutReplayIndex H hc
  constructor
  · rintro ⟨n, hn, d, hd, hheight, ⟨b, hb⟩, b', hb', hp⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hparent := (cut_retainedAddresses_length_mem_iff_of_approximants H hc hm ha hh k v b.length).mp ⟨b, hb, rfl⟩
    have hchild := (cut_retainedAddresses_length_mem_iff_of_approximants H hc hm ha hh (k + 1) (v ++ [bit]) size).mp
      ⟨b', by simpa only [← Nat.add_assoc, ← List.append_assoc] using hb', hp⟩
    obtain ⟨x, hx, _⟩ := hparent
    obtain ⟨y, hy, hlen⟩ := hchild
    rcases cutReplayIndex_step_of_approximants H hc hm ha hh k with he | ⟨he, e, hf, hm, hshift⟩
    · exact (not_child_present_with_parent hx (he ▸ hy)).elim
    · have hde : d = H.incl hc e := Option.some.inj (hd.symm.trans hm)
      subst d
      have hh' : boundarySideHeight u e = height := Nat.add_left_cancel (hshift.symm.trans hheight)
      exact ⟨J k, Nat.zero_le _, e, hf, hh', ⟨x, hx⟩, y, he ▸ hy, hlen⟩
  · rintro ⟨j, _, d, hd, hheight, ⟨b, hb⟩, b', hb', hp⟩
    obtain ⟨k, hk, hk', hnext, hshift⟩ := exists_cutReplayIndex_peel_of_approximants H hc hm ha hh hbefore hd
    obtain ⟨x, hx, _⟩ := (cut_retainedAddresses_length_mem_iff_of_approximants H hc hm ha hh k v b.length).mpr
      ⟨b, hk.symm ▸ hb, rfl⟩
    obtain ⟨y, hy, hlen⟩ := (cut_retainedAddresses_length_mem_iff_of_approximants H hc hm ha hh (k + 1) (v ++ [bit]) size).mpr
      ⟨b', hk'.symm ▸ hb', hp⟩
    exact ⟨start + k, Nat.le_add_right .., _, hnext, hshift.trans (congrArg (r + ·) hheight),
      ⟨x, hx⟩, y, by simpa only [← Nat.add_assoc, ← List.append_assoc] using hy, hlen⟩

/-- The uniform cut determines the entire retained observation, including
births at successive restarts, for maps with finite approximants. -/
theorem retainedMarkedReadout_eq_cut_of_approximants {m : BMap} {start cutoff ℓ : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) (hm : HasFiniteApproximants m)
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (hbefore : ∀ n < start, ¬ LayerSettled r (layerAlgorithm.explore m n)) :
    retainedMarkedReadout ℓ cutoff start r a m = retainedMarkedReadout ℓ cutoff 0 0 [] (H.filling hc) := by
  apply Prod.ext
  · simpa only [retainedMarkedReadout, Nat.zero_add, List.nil_append] using
      (retainedHeightReadout_eq_cut_of_approximants (ℓ := ℓ) H hc hm ha hh hbefore)
  · funext v bit h p
    have H' := retainedBirthMark_iff_cut_of_approximants H hc hm ha hh hbefore v bit h p
    simp only [retainedMarkedReadout, Nat.zero_add, List.nil_append]
    by_cases hB : RetainedBirthMark m cutoff start (a ++ v) bit (r + h) p
    · simp [hB, H'.mp hB]
    · simp [hB, H'.not.mp hB]

private theorem replay_mark_geometry {m : BMap} {start cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) (hm : HasFiniteApproximants m)
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (k : ℕ) {b : List (H.filling hc).Dart}
    (hb : b ∈ (layerAlgorithm.explore (H.filling hc) (cutReplayIndex H hc k)).holes) :
    CutGeometry (layerAlgorithm.explore (H.filling hc) (cutReplayIndex H hc k)) ∧
      CutGeometry (layerAlgorithm.explore m (start+k)) ∧
      b.map (H.incl hc) ∈ (layerAlgorithm.explore m (start+k)).holes := by
  let v := H.filling hc
  have huv := cut_hasFiniteApproximants hm _ _ hc H
  obtain ⟨ref, hfin, hs⟩ := exists_finite_explore_same layerAlgorithm v huv (cutReplayIndex H hc k)
  let : Finite ref.Dart := hfin
  obtain ⟨ref', hfin', hs'⟩ := exists_finite_explore_same layerAlgorithm m hm (start+k)
  let : Finite ref'.Dart := hfin'
  refine ⟨explore_cutGeometry layerAlgorithm _ hs huv, explore_cutGeometry layerAlgorithm _ hs' hm, ?_⟩
  obtain ⟨l,s,he⟩ := cutReplayIndex_holes_of_approximants H hc hm ha hh k
  rw [he]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hb))

/-- The infinite tag agrees on every replayed descendant frontier. -/
theorem infinite_mark_iff_of_cutReplay {m : BMap} {start cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) (hm : HasFiniteApproximants m)
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (k : ℕ) {b : List (H.filling hc).Dart}
    (hb : b ∈ (layerAlgorithm.explore (H.filling hc) (cutReplayIndex H hc k)).holes) :
    (m.inside (b.map (H.incl hc))).Infinite ↔ ((H.filling hc).inside b).Infinite := by
  obtain ⟨G, F, hb'⟩ := replay_mark_geometry H hc hm ha hh k hb
  have hmono := explore_faces_mono layerAlgorithm m (Nat.le_add_right start k)
  exact cut_infinite_mark_iff H hc G F hmono hb hb'

/-- The pointed tag agrees on every replayed descendant frontier. -/
theorem pointed_mark_iff_of_cutReplay {m : BMap} {start cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) (hm : HasFiniteApproximants m)
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (x : (H.filling hc).Dart)
    (k : ℕ) {b : List (H.filling hc).Dart}
    (hb : b ∈ (layerAlgorithm.explore (H.filling hc) (cutReplayIndex H hc k)).holes) :
    m.origin (H.incl hc x) ∈ fillingVertices (b.map (H.incl hc)) ↔ (H.filling hc).origin x ∈ fillingVertices b := by
  obtain ⟨G, F, hb'⟩ := replay_mark_geometry H hc hm ha hh k hb
  have hmono := explore_faces_mono layerAlgorithm m (Nat.le_add_right start k)
  exact cut_pointed_mark_iff H hc G F hmono hb hb' x

private theorem cut_taggedAddress_iff {m : BMap} {start cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) (hm : HasFiniteApproximants m)
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (k : ℕ) (v : List Bool)
    (mark : List m.Dart → Prop) (mark' : List (H.filling hc).Dart → Prop)
    (hmark : ∀ d ∈ (layerAlgorithm.explore (H.filling hc) (cutReplayIndex H hc k)).holes,
      mark (d.map (H.incl hc)) ↔ mark' d) :
    (∃ d, (d, some (a ++ v)) ∈ retainedAddresses layerAlgorithm m cutoff (start+k) ∧ mark d) ↔
      ∃ d, (d, some v) ∈ retainedAddresses layerAlgorithm (H.filling hc) cutoff (cutReplayIndex H hc k) ∧
        mark' d := by
  let u := H.filling hc
  let j := cutReplayIndex H hc k
  let f := H.incl hc
  have hh' := cut_retainedBranchFrontier_eq_of_approximants H hc hm ha hh k
  have hin {d : List u.Dart} (hd : (d, some v) ∈ retainedAddresses layerAlgorithm u cutoff j) :
      d ∈ (layerAlgorithm.explore u j).holes := by
    rw [← retainedAddresses_map_fst layerAlgorithm u cutoff j]
    exact List.mem_map_of_mem hd
  constructor
  · rintro ⟨d,hd,hmarked⟩
    have HB : (d, some (a ++ v)) ∈ retainedBranchFrontier layerAlgorithm m cutoff a (start+k) :=
      List.mem_filter.mpr ⟨hd, decide_eq_true ⟨_, rfl, List.prefix_append ..⟩⟩
    rw [hh'] at HB
    obtain ⟨⟨b,o⟩,hb,he⟩ := List.mem_map.mp HB
    have h₁ : b.map f = d := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    cases o with
    | none => contradiction
    | some v' =>
      have hv : v' = v := by
        simpa only [cutLiftLabels, Option.map_some, Option.some.injEq, List.append_right_inj] using h₂
      subst v'
      have hret := (List.mem_filter.mp hb).1
      exact ⟨b,hret,(hmark b (hin hret)).mp (h₁.symm ▸ hmarked)⟩
  · rintro ⟨b,hb,hmarked⟩
    have HB : (b, some v) ∈ retainedBranchFrontier layerAlgorithm u cutoff [] j :=
      List.mem_filter.mpr ⟨hb, decide_eq_true ⟨v, rfl, List.nil_prefix⟩⟩
    have HC : (b.map f, some (a ++ v)) ∈ retainedBranchFrontier layerAlgorithm m cutoff a (start+k) :=
      hh'.symm ▸ List.mem_map_of_mem HB
    exact ⟨b.map f, (List.mem_filter.mp HC).1, (hmark b (hin hb)).mpr hmarked⟩

/-- The infinite tagged address is replayed with the selected address
as a prefix, at every subsequent frontier. -/
theorem infinite_taggedAddress_iff_of_cutReplay {m : BMap} {start cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) (hm : HasFiniteApproximants m)
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (k : ℕ) (v : List Bool) :
    (∃ d, (d, some (a ++ v)) ∈ retainedAddresses layerAlgorithm m cutoff (start+k) ∧
      (m.inside d).Infinite) ↔
      ∃ d, (d, some v) ∈ retainedAddresses layerAlgorithm (H.filling hc) cutoff (cutReplayIndex H hc k) ∧
        ((H.filling hc).inside d).Infinite :=
  cut_taggedAddress_iff H hc hm ha hh k v (fun d => (m.inside d).Infinite)
    (fun d => ((H.filling hc).inside d).Infinite) (fun _ hd => infinite_mark_iff_of_cutReplay H hc hm ha hh k hd)

/-- The pointed tagged address is replayed with the selected address
as a prefix, at every subsequent frontier. -/
theorem pointed_taggedAddress_iff_of_cutReplay {m : BMap} {start cutoff : ℕ}
    (H : CutGeometry (layerAlgorithm.explore m start)) {c : List m.Dart}
    (hc : c ∈ (layerAlgorithm.explore m start).holes) (hm : HasFiniteApproximants m)
    {a : List Bool} (ha : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start)
    {r : ℕ} (hh : ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge a)) = r)
    (x : (H.filling hc).Dart)
    (k : ℕ) (v : List Bool) :
    (∃ d, (d, some (a ++ v)) ∈ retainedAddresses layerAlgorithm m cutoff (start+k) ∧
      m.origin (H.incl hc x) ∈ fillingVertices d) ↔
      ∃ d, (d, some v) ∈ retainedAddresses layerAlgorithm (H.filling hc) cutoff (cutReplayIndex H hc k) ∧
        (H.filling hc).origin x ∈ fillingVertices d :=
  cut_taggedAddress_iff H hc hm ha hh k v (fun d => m.origin (H.incl hc x) ∈ fillingVertices d)
    (fun d => (H.filling hc).origin x ∈ fillingVertices d) (fun _ hd => pointed_mark_iff_of_cutReplay H hc hm ha hh x k hd)

end GrowthFragmentationMartingales.T68W
