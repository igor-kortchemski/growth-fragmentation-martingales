/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedAddressPrefix

public section

open PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68 T68R P66

private theorem distHalfPerim_eq_of_trace {A : EdgePeelingAlgorithm} {m : BMap}
    (hm : HasFiniteApproximants m) {mark : List m.Dart → Prop} {N n : ℕ} (T : FrontierMark A m mark N) (hn : n ≤ N) :
    (A.distHalfPerim m (fun l => l.find? (fun b => decide (mark b))) (T.peels n) : ℝ) =
      ((T.hole n).length : ℝ) / 2 := by
  obtain ⟨_,_,hd,_⟩ := T.distSeq_at hn
  rw [EdgePeelingAlgorithm.distHalfPerim,hd]
  have hlen : 2 * ((T.hole n).length / 2) = (T.hole n).length := by
    obtain ⟨v,hv,f,hf⟩ := exists_finite_explore_same A m hm n
    let : Finite v.Dart := hv
    obtain ⟨k,hk⟩ := (explore_cutGeometry A n ⟨f,hf⟩ hm).even _ (T.mem n hn)
    omega
  change (((T.hole n).length / 2 : ℕ) : ℝ) = _
  have H : (2 : ℝ) * (((T.hole n).length / 2 : ℕ) : ℝ) = ((T.hole n).length : ℝ) := by
    exact_mod_cast hlen
  linarith

/-- At each live frontier the infinite tagged trace records the corresponding
own-peel perimeter of the infinite watch. -/
theorem perimInf_eq_of_tagged_trace {A : EdgePeelingAlgorithm} {m : BMap} {N n : ℕ}
    (hm : HasFiniteApproximants m) (T : FrontierMark A m (fun b => (m.inside b).Infinite) N) (hn : n ≤ N) :
    (A.perimInf m (T.peels n) : ℝ) = ((T.hole n).length : ℝ) / 2 :=
  distHalfPerim_eq_of_trace hm T hn

/-- At each live frontier the pointed tagged trace records the corresponding
own-peel perimeter of the pointed watch. -/
theorem perimPointed_eq_of_tagged_trace {A : EdgePeelingAlgorithm} {m : PMap} {N n : ℕ}
    (hm : HasFiniteApproximants m.map) (T : FrontierMark A m.map (fun b => m.pt ∈ fillingVertices b) N) (hn : n ≤ N) :
    (A.perimPointed m (T.peels n) : ℝ) = ((T.hole n).length : ℝ) / 2 :=
  distHalfPerim_eq_of_trace hm T hn

/-- At a settled layer the addressed infinite cycle reads the normalized
own-peel perimeter used by the infinite tagged prefix law. -/
theorem retainedLabelAt_eq_perimInf_of_tagged_trace {m : BMap} {n r cutoff ℓ : ℕ}
    (hm : HasFiniteApproximants m) (T : FrontierMark layerAlgorithm m (fun b => (m.inside b).Infinite) n)
    (hn : FirstSettled m r n) {u : List Bool}
    (ha : (T.hole n,some u) ∈ retainedAddresses layerAlgorithm m cutoff n) :
    retainedLabelAt ℓ cutoff r m u = (layerAlgorithm.perimInf m (T.peels n) : ℝ) / ℓ := by
  rw [retainedLabelAt_eq_tagged_perimeter T hn ha,perimInf_eq_of_tagged_trace hm T le_rfl]

/-- At a settled layer the addressed pointed cycle reads the normalized
own-peel perimeter used by the pointed tagged prefix law. -/
theorem retainedLabelAt_eq_perimPointed_of_tagged_trace {m : PMap} {n r cutoff ℓ : ℕ}
    (hm : HasFiniteApproximants m.map) (T : FrontierMark layerAlgorithm m.map (fun b => m.pt ∈ fillingVertices b) n)
    (hn : FirstSettled m.map r n) {u : List Bool}
    (ha : (T.hole n,some u) ∈ retainedAddresses layerAlgorithm m.map cutoff n) :
    retainedLabelAt ℓ cutoff r m.map u = (layerAlgorithm.perimPointed m (T.peels n) : ℝ) / ℓ := by
  rw [retainedLabelAt_eq_tagged_perimeter T hn ha,perimPointed_eq_of_tagged_trace hm T le_rfl]

/-- A live tagged peel with a large enough drop and a retained
post-peel mass is a genuine split with two retained daughters. -/
theorem tagged_peel_retained_split_of_drop {A : EdgePeelingAlgorithm} {m : BMap}
    (hm : HasFiniteApproximants m) {mark : List m.Dart → Prop} {n cutoff : ℕ}
    (T : FrontierMark A m mark (n+1)) {d : m.Dart}
    (hd : A.next m (A.explore m n) = some d) (hdmem : d ∈ T.hole n)
    (hpost : cutoff < (T.hole (n+1)).length / 2)
    (hdrop : (T.hole (n+1)).length + 2 * cutoff + 3 < (T.hole n).length) :
    ∃ b c, peelHole (A.explore m n).faces d (after d (T.hole n)) = [b,c] ∧
      cutoff < b.length / 2 ∧ cutoff < c.length / 2 := by
  let e := A.explore m n
  let cy := T.hole n
  have hc : cy ∈ e.holes := T.mem n (Nat.le_succ n)
  have hchild := T.child_after_hit le_rfl hdmem hd
  have hwhole := congrArg List.length (cons_after hdmem)
  simp only [List.length_cons,List.length_rotate] at hwhole
  change (after d cy).length + 1 = cy.length at hwhole
  change (T.hole (n+1)).length + 2 * cutoff + 3 < cy.length at hdrop
  have hf : m.leftFace d ∈ e.faces := by
    by_contra hn
    rw [peelHole,ite_eq_right hn,List.mem_singleton] at hchild
    have H := congrArg List.length hchild
    simp only [List.length_append,List.length_map,List.length_range] at H
    change (T.hole (n+1)).length = Function.minimalPeriod m.face d - 1 + (after d cy).length at H
    obtain ⟨i,hi,_⟩ := exists_face_pow (m := m) (d := d) rfl
    obtain ⟨j,hj⟩ := m.even_degree d
    omega
  have hOpp : m.edge d ∈ after d cy := by
    obtain ⟨v,hv,f,hiso⟩ := exists_finite_explore_same A m hm n
    let : Finite v.Dart := hv
    have H := explored_disjoint_inside A n ⟨f,hiso⟩ hm hc
    have hb : m.edge d ∈ cy := by
      by_contra hn
      exact Set.disjoint_left.mp H hf ⟨d,hdmem,hn,.refl⟩
    have hrotate : List.Perm (d :: after d cy) cy := by
      rw [cons_after hdmem]
      exact List.rotate_perm _ _
    exact (List.mem_cons.mp (hrotate.mem_iff.mpr hb)).resolve_left (m.edge_ne _)
  let b := gluingFront d cy
  let c := gluingBack d cy
  have hsplit : after d cy = b ++ m.edge d :: c := split_arc_at hOpp
  have hlen := congrArg List.length hsplit
  simp only [List.length_append,List.length_cons] at hlen
  have he : peelHole e.faces d (after d cy) = [b,c].filter (· ≠ []) :=
    peelHole_eq_gluingDaughters hf
  rw [he] at hchild
  have hm' := (List.mem_filter.mp hchild).1
  have hor : T.hole (n+1) = b ∨ T.hole (n+1) = c := by simpa using hm'
  have hpre : b.length + c.length + 2 = cy.length := by omega
  have hb : cutoff < b.length / 2 := by
    rcases hor with hh | hh
    · exact hh ▸ hpost
    · rw [hh] at hdrop
      omega
  have hc' : cutoff < c.length / 2 := by
    rcases hor with hh | hh
    · rw [hh] at hdrop
      omega
    · exact hh ▸ hpost
  have hbn : b ≠ [] := by
    intro he'
    simp [he'] at hb
  have hcn : c ≠ [] := by
    intro he'
    simp [he'] at hc'
  exact ⟨b,c,by simpa [hbn,hcn] using he,hb,hc'⟩

private theorem filter_tagged_children {D : Type*} (cutoff : ℕ)
    (C : List (List D)) (b : List D) (hlen : C.length ≤ 2) (hb : b ∈ C)
    (hlarge : cutoff < b.length / 2)
    (hside : ∀ x y, C = [x, y] → (if b = x then y else x).length ≤ 2 * cutoff + 1) :
    C.filter (fun v => decide (cutoff < v.length / 2)) = [b] := by
  rcases C with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
  · simp at hb
  · obtain rfl := List.mem_singleton.mp hb
    simp [hlarge]
  · have hs := hside x y rfl
    by_cases h : b = x
    · have hsmall : ¬ cutoff < y.length / 2 := by rw [ite_eq_left h] at hs; omega
      simp [← h, hlarge, hsmall]
    · have he : b = y := by simpa [h] using hb
      have hsmall : ¬ cutoff < x.length / 2 := by rw [ite_eq_right h] at hs; omega
      simp [← he, hlarge, hsmall]
  · simp at hlen

/-- A marked boundary that stays above the cutoff and loses at most
the cutoff plus the glued edge remains the only retained daughter. -/
theorem retainedRootAtPeel_succ_of_small_tagged_drop {A : EdgePeelingAlgorithm} {m : BMap}
    {mark : List m.Dart → Prop} {N n cutoff : ℕ} (T : FrontierMark A m mark N)
    (hn : n + 1 ≤ N) (hroot : retainedRootAtPeel A m cutoff n = some (T.hole n))
    (hpost : cutoff < (T.hole (n + 1)).length / 2)
    (hdrop : (T.hole n).length ≤ (T.hole (n + 1)).length + 2 * cutoff + 3) :
    retainedRootAtPeel A m cutoff (n + 1) = some (T.hole (n + 1)) := by
  have hn' := (Nat.le_succ n).trans hn
  have hpersist (h : ∀ d ∈ T.hole n, A.next m (A.explore m n) ≠ some d) :
      T.hole n = T.hole (n + 1) :=
    T.unique _ hn _ (mem_holes_of_unpeeled A m (Nat.le_succ n) (T.mem n hn')
      (fun j hj hj' d hd => (show j = n by omega) ▸ h d hd)) (T.marked n hn')
  rw [retainedRootAtPeel, hroot]
  cases hd : A.next m (A.explore m n) with
  | none =>
    simp only [Option.bind, hd]
    exact congrArg some (hpersist (fun d _ => by simp [hd]))
  | some d =>
    by_cases hmem : d ∈ T.hole n
    · simp only [Option.bind, hd, ite_eq_left hmem]
      let C := peelHole (A.explore m n).faces d (after d (T.hole n))
      have hlen : C.length ≤ 2 := by
        unfold C peelHole
        split
        · exact (List.length_filter_le ..).trans (by simp)
        · simp
      have hchild : T.hole (n + 1) ∈ C := T.child_after_hit hn hmem hd
      have hfilter : C.filter (fun b => decide (cutoff < b.length / 2)) = [T.hole (n + 1)] := by
        apply filter_tagged_children cutoff C _ hlen hchild hpost
        intro b c hC
        let U : FrontierMark A m mark (n + 1) :=
          ⟨T.hole, fun s hs => T.frontier s (hs.trans hn), fun s hs => T.mem s (hs.trans hn),
            fun s hs => T.marked s (hs.trans hn), fun s hs => T.unique s (hs.trans hn)⟩
        have hs := tagged_split_side_length U hd hmem hC
        change (T.hole (n + 1)).length + (if T.hole (n + 1) = b then c else b).length + 2 =
          (T.hole n).length at hs
        omega
      change (match C.filter (fun b => decide (cutoff < b.length / 2)) with
        | [b] => some b
        | _ => none) = some (T.hole (n + 1))
      rw [hfilter]
    · have he := hpersist fun d' hd' h => hmem (Option.some.inj (h.symm.trans hd) ▸ hd')
      simp only [Option.bind, hd, ite_eq_right hmem]
      exact congrArg some he

/-- Until the exit test or a retained split, the root address follows
the tagged frontier. This statement keeps the actual ambient peel
indices, including the intervals between hits of the tag. -/
theorem retainedRootAtPeel_eq_tagged_prefix {A : EdgePeelingAlgorithm} {m : BMap}
    {mark : List m.Dart → Prop} {N cutoff : ℕ} (T : FrontierMark A m mark N)
    (hstart : cutoff < m.boundary.length / 2)
    (hprefix : ∀ n < N, cutoff < (T.hole (n + 1)).length / 2 ∧
      (T.hole n).length ≤ (T.hole (n + 1)).length + 2 * cutoff + 3) :
    ∀ n ≤ N, retainedRootAtPeel A m cutoff n = some (T.hole n) := by
  intro n hn
  induction n with
  | zero =>
    have h₀ : T.hole 0 = m.boundary := by
      have hm := T.mem 0 (Nat.zero_le N)
      change T.hole 0 ∈ [m.boundary] at hm
      exact List.mem_singleton.mp hm
    simp only [retainedRootAtPeel, hstart, ite_true, h₀]
  | succ n ih =>
    obtain ⟨hpost, hdrop⟩ := hprefix n hn
    exact retainedRootAtPeel_succ_of_small_tagged_drop T hn (ih ((Nat.le_succ n).trans hn)) hpost hdrop

/-- The watched prefix tests imply the actual root address is still
occupied by the point at the stated ambient step. -/
theorem retainedRootAtPeel_eq_pointed_of_mesh_prefix {A : EdgePeelingAlgorithm}
    {u : PMap} {n N cutoff : ℕ} (hu : HasFiniteApproximants u.map)
    (T : FrontierMark A u.map (fun b => u.pt ∈ fillingVertices b) N) (hn : n ≤ N)
    (hkeep : ∀ i ≤ T.peels n, cutoff < A.perimPointed u i)
    (hdrop : ∀ i < T.peels n, A.perimPointed u i ≤ A.perimPointed u (i + 1) + cutoff + 1) :
    retainedRootAtPeel A u.map cutoff n = some (T.hole n) := by
  let U : FrontierMark A u.map (fun b => u.pt ∈ fillingVertices b) n :=
    ⟨T.hole, fun s hs => T.frontier s (hs.trans hn), fun s hs => T.mem s (hs.trans hn),
      fun s hs => T.marked s (hs.trans hn), fun s hs => T.unique s (hs.trans hn)⟩
  have hpeels (s : ℕ) : U.peels s = T.peels s := by
    induction s with
    | zero => rfl
    | succ s ih => rw [FrontierMark.peels, FrontierMark.peels, ih]
  have hcount : Monotone U.peels := monotone_nat_of_le_succ (fun j => by
    rw [FrontierMark.peels]
    exact Nat.le_add_right ..)
  have hlen (s : ℕ) (hs : s ≤ n) : 2 * A.perimPointed u (U.peels s) = (U.hole s).length := by
    have H := perimPointed_eq_of_tagged_trace hu U hs
    exact_mod_cast (show (2 : ℝ) * A.perimPointed u (U.peels s) = (U.hole s).length by linarith)
  have hn₀ : U.hole 0 = u.map.boundary := by
    have H := U.mem 0 (Nat.zero_le n)
    change U.hole 0 ∈ [u.map.boundary] at H
    exact List.mem_singleton.mp H
  have hstart : cutoff < u.map.boundary.length / 2 := by
    have h := hkeep (T.peels 0) (by rw [← hpeels 0, ← hpeels n]; exact hcount (Nat.zero_le n))
    rw [← hpeels 0] at h
    rw [← hn₀, ← hlen 0 (Nat.zero_le n)]
    omega
  have hprefix (j : ℕ) (hj : j < n) :
      cutoff < (U.hole (j + 1)).length / 2 ∧
        (U.hole j).length ≤ (U.hole (j + 1)).length + 2 * cutoff + 3 := by
    rw [← hlen j hj.le, ← hlen (j + 1) hj]
    have hcount' : U.peels (j + 1) ≤ U.peels n := hcount hj
    have h : cutoff < A.perimPointed u (U.peels (j + 1)) := by
      rw [hpeels]
      apply hkeep
      simpa only [hpeels] using hcount'
    refine ⟨by omega, ?_⟩
    by_cases hhit : ∃ d ∈ U.hole j, A.next u.map (A.explore u.map j) = some d
    · have he : U.peels (j + 1) = U.peels j + 1 := by rw [FrontierMark.peels, ite_eq_left hhit]
      have hnext : U.peels j + 1 ≤ U.peels n := he ▸ hcount'
      have hd : A.perimPointed u (U.peels j) ≤ A.perimPointed u (U.peels j + 1) + cutoff + 1 := by
        rw [hpeels j]
        apply hdrop
        simpa only [hpeels] using (lt_of_lt_of_le (Nat.lt_succ_self _) hnext)
      rw [he]
      omega
    · have he : U.peels (j + 1) = U.peels j := by rw [FrontierMark.peels, ite_eq_right hhit, Nat.add_zero]
      rw [he]
      omega
  exact retainedRootAtPeel_eq_tagged_prefix U hstart hprefix n le_rfl

/-- The actual root observation agrees with the pointed perimeter
at settled layers before either watched threshold is crossed. -/
theorem retainedLabelAt_root_eq_pointed_of_mesh_prefix {u : PMap} {n r cutoff ℓ : ℕ}
    (hu : HasFiniteApproximants u.map)
    (T : FrontierMark layerAlgorithm u.map (fun b => u.pt ∈ fillingVertices b) n)
    (hn : FirstSettled u.map r n)
    (hkeep : ∀ i ≤ T.peels n, cutoff < layerAlgorithm.perimPointed u i)
    (hdrop : ∀ i < T.peels n, layerAlgorithm.perimPointed u i ≤
      layerAlgorithm.perimPointed u (i + 1) + cutoff + 1) :
    retainedLabelAt ℓ cutoff r u.map [] = (layerAlgorithm.perimPointed u (T.peels n) : ℝ) / ℓ := by
  rw [retainedLabelAt_root_of_firstSettled hn,
    retainedRootAtPeel_eq_pointed_of_mesh_prefix hu T le_rfl hkeep hdrop]
  simp only [Option.map_some, Option.getD_some, perimPointed_eq_of_tagged_trace hu T le_rfl]

/-- Every infinite own-peel index is realized by a hit with the same mark
on both sides of the global peel. -/
theorem exists_infinite_tagged_trace_at_peel {A : EdgePeelingAlgorithm} (hA : A.IsExhaustive)
    {m : BMap} {ℓ : ℕ} (hm : InfiniteWatchGood A ℓ m) (k : ℕ) :
    ∃ (j : ℕ) (T : FrontierMark A m (fun b => (m.inside b).Infinite) (j+1)) (d : m.Dart),
      T.peels j = k ∧ T.peels (j+1) = k+1 ∧ d ∈ T.hole j ∧
      A.next m (A.explore m j) = some d := by
  obtain ⟨j,hj,d,hd,hnext⟩ := infiniteWatch_attains A hA hm k
  let T := infiniteFrontierMark A hm.approx hm.frontier (j+1)
  let V := infiniteFrontierMark A hm.approx hm.frontier j
  have H (s : ℕ) : T.peels s = V.peels s := by
    induction s with
    | zero => rfl
    | succ s ih =>
      have he' : T.hole s = V.hole s := rfl
      rw [FrontierMark.peels,FrontierMark.peels,he',ih]
  have he : T.peels j = k := (H j).trans hj
  have hd' : d ∈ T.hole j := hd
  refine ⟨j,T,d,he,?_,hd',hnext⟩
  rw [FrontierMark.peels,ite_eq_left ⟨d,hd',hnext⟩,he]

/-- Every pointed own-peel index with a live successor is realized by a
hit with the same mark on both sides of the global peel. -/
theorem exists_pointed_tagged_trace_at_peel {A : EdgePeelingAlgorithm} (hA : A.IsExhaustive)
    (m : PMap) [Finite m.map.Dart] {k : ℕ} (hk : 0 < A.perimPointed m (k+1)) :
    ∃ (j : ℕ) (T : FrontierMark A m.map (fun b => m.pt ∈ fillingVertices b) (j+1)) (d : m.map.Dart),
      T.peels j = k ∧ T.peels (j+1) = k+1 ∧ d ∈ T.hole j ∧
      A.next m.map (A.explore m.map j) = some d := by
  have hp : 0 < A.perimPointed m k := by
    refine Nat.pos_of_ne_zero fun he => hk.ne' (perimPointed_zero_of_le m (Nat.le_succ k) he)
  obtain ⟨j,r,c,d,hc,hm,hs,hr,hnext,hd,hfirst⟩ := exists_pointedWatch hA m hp
  let pick := EdgePeelingAlgorithm.pickPointed m.map.toRootedMap m.pt
  have hs' := distSeq_succ_of_first A m.map pick hs hr hnext hd hfirst
  cases hchoice : pick (peelHole (A.explore m.map j).faces d (after d c)) with
  | none =>
    change 0 < ((A.distSeq m.map pick (k+1)).2.map List.length).getD 0 / 2 at hk
    simp only [hs',hchoice,Option.map_none,Option.getD_none,Nat.zero_div,lt_self_iff_false] at hk
  | some b =>
    have hb := List.mem_of_find?_eq_some hchoice
    have hbm : b ∈ (A.explore m.map (j+1)).holes := by
      rw [EdgePeelingAlgorithm.explore,hnext]
      exact List.mem_flatMap.mpr ⟨c,hc,by simpa only [ite_eq_left hd] using hb⟩
    have hs'' : A.distSeq m.map pick (k+1) = (j+1,some b) := hs'.trans (by rw [hchoice])
    have hmark := point_mem_of_distSeq_some hA m (k+1) hs''
    let T := pointedFrontierMark A m hbm hmark
    have hcy := (T.unique j (Nat.le_succ j) c hc hm).symm
    have hd' : d ∈ T.hole j := hcy.symm ▸ hd
    obtain ⟨s,hst,hseq,hfst⟩ := T.distSeq_at (Nat.le_succ j)
    have ht : PointedWatchAt A (T.peels j) j m :=
      ⟨s,T.hole j,d,T.mem j (Nat.le_succ j),T.marked j (Nat.le_succ j),hseq,hst,hnext,hd',hfst⟩
    have he : T.peels j = k := pointedWatchAt_index_eq hA ht
      ⟨r,c,d,hc,hm,hs,hr,hnext,hd,hfirst⟩
    refine ⟨j,T,d,he,?_,hd',hnext⟩
    rw [FrontierMark.peels,ite_eq_left ⟨d,hd',hnext⟩,he]

end GrowthFragmentationMartingales.T68W
