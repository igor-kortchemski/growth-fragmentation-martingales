/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.FrontierWalk

@[expose] public section

open Function Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.P63

variable {m : BMap} {e : WithHoles m.toRootedMap}

private theorem mem_flat {d : m.Dart} {l : List (List m.Dart)} {c : List m.Dart}
    (hc : c ∈ l) (hd : d ∈ c) : d ∈ l.flatten :=
  List.mem_flatten.mpr ⟨c, hc, hd⟩

private theorem face_steps (e : WithHoles m.toRootedMap) {a b : m.Dart}
    (hb : m.leftFace b = m.leftFace a) :
    Relation.ReflTransGen (GluedStep e) a b := by
  obtain ⟨n, hn, rfl⟩ := exists_face_pow hb
  clear hb hn
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.tail (Or.inl rfl)

/-- The initial boundary and the root face satisfy the frontier invariant. -/
theorem frontier_start (m : BMap) (hp : 0 < m.perimeter) :
    Frontier (WithHoles.start m.toRootedMap) := by
  refine ⟨Valid.start hp, by simpa [WithHoles.start] using boundary_nodup hp, ?_, ?_⟩
  · intro c hc
    obtain rfl : c = m.boundary := List.mem_singleton.mp hc
    exact boundary_closed _ hp
  · intro d hd
    exact face_steps _ (Set.mem_singleton_iff.mp hd)

private theorem flatMap_unchanged (d : m.Dart) (l : List (List m.Dart))
    (h : d ∉ l.flatten) :
    l.flatMap (fun c => if d ∈ c then peelHole e.faces d (after d c) else [c]) = l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have h' : d ∉ c ∧ d ∉ l.flatten := by
      simpa only [List.flatten_cons, List.mem_append, not_or] using h
    simp only [List.flatMap_cons, ite_eq_right h'.1, ih h'.2, List.singleton_append]

private theorem replacement_facts [Finite m.Dart] (h : Frontier e) {c : List m.Dart} {d : m.Dart}
    (hc : c ∈ e.holes) (hd : d ∈ c) :
    let q := peelHole e.faces d (after d c)
    q.flatten.Nodup ∧
      (∀ a ∈ q.flatten, a ∈ c ∨ (d ∉ e.sides ∧ m.leftFace (m.edge a) = m.leftFace d)) ∧
      d ∉ q.flatten ∧ m.edge d ∉ q.flatten ∧
      ∀ p ∈ q, ∃ v, PeelingD2.Walk v p v := by
  have hn := (List.nodup_flatten.mp h.nodup).1 _ hc
  have hperm : List.Perm (d :: after d c) c := by rw [cons_after hd]; exact List.rotate_perm _ _
  have hn' := hperm.nodup_iff.mpr hn
  have htail {a : m.Dart} (ha : a ∈ after d c) : a ∈ c :=
    hperm.mem_iff.mp (List.mem_cons_of_mem _ ha)
  by_cases he : d ∈ e.sides
  · have hec := h.opposite_mem hc hd he
    have het : m.edge d ∈ after d c :=
      (List.mem_cons.mp (hperm.mem_iff.mpr hec)).resolve_left (m.edge_ne d)
    let p : m.Dart → Bool := fun x => decide (x ≠ m.edge d)
    let l := (after d c).takeWhile p
    let r := ((after d c).dropWhile p).drop 1
    have hparts : after d c = l ++ m.edge d :: r := split_arc_at het
    have hout : peelHole e.faces d (after d c) = [l, r].filter (· ≠ []) := by
      unfold peelHole
      exact ite_eq_left he
    have hflat : ([l, r].filter (· ≠ [])).flatten = l ++ r := by
      by_cases hl : l = [] <;> by_cases hr : r = [] <;> simp [hl, hr]
    have hsub : (l ++ r).Sublist (after d c) := by
      rw [hparts]
      exact (List.sublist_cons_self _ _).append_left _
    have hnd := List.nodup_cons.mp hn'
    have hpair : m.edge d ∉ l ++ r := by
      have hh := hnd.2
      rw [hparts, List.nodup_append'] at hh
      have hl : m.edge d ∉ l :=
        fun hm => List.disjoint_left.mp hh.2.2 hm (List.mem_cons_self)
      have hr := (List.nodup_cons.mp hh.2.1).1
      simpa only [List.mem_append, not_or] using And.intro hl hr
    simp only [hout, hflat]
    refine ⟨hnd.2.sublist hsub, fun a ha => Or.inl (htail (hsub.subset ha)),
      fun ha => hnd.1 (hsub.subset ha), hpair, ?_⟩
    exact fun a ha => split_closed hd hec (h.closed c hc) a (List.mem_filter.mp ha).1
  · let n := minimalPeriod m.face d - 1
    let l := faceArc m.toRootedMap d n
    obtain ⟨k, hk, _⟩ := exists_face_pow (m := m) (d := d) rfl
    have hn₀ : n < minimalPeriod m.face d := by dsimp [n]; omega
    have hout : peelHole e.faces d (after d c) = [l ++ after d c] := by
      have he' : m.leftFace d ∉ e.faces := he
      simp only [peelHole, ite_eq_right he', l, n, faceArc]
    have hdis : l.Disjoint (after d c) := by
      apply List.disjoint_left.mpr
      intro a ha hb
      have hs := h.valid.right_side c hc a (htail hb)
      change m.leftFace (m.edge a) ∈ e.faces at hs
      rw [faceArc_leftFace ha] at hs
      exact he hs
    have hpair := faceArc_avoids_pair (h.valid.right_side c hc d hd) he n hn₀
    have hedge : m.edge d ∉ after d c := by
      intro hh
      have hs := h.valid.right_side c hc _ (htail hh)
      change m.leftFace (m.edge (m.edge d)) ∈ e.faces at hs
      rw [m.edge_edge] at hs
      exact he hs
    simp only [hout, List.flatten_cons, List.flatten_nil, List.append_nil]
    refine ⟨List.nodup_append'.mpr ⟨faceArc_nodup d hn₀, (List.nodup_cons.mp hn').2, hdis⟩,
      ?_, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact Or.inr ⟨he, faceArc_leftFace ha⟩
      · exact Or.inl (htail ha)
    · exact (fun hm => (List.mem_append.mp hm).elim hpair.1 (List.nodup_cons.mp hn').1)
    · exact (fun hm => (List.mem_append.mp hm).elim hpair.2 hedge)
    · intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact discover_walk hd (h.closed c hc)

/-- The only new frontier darts are opposites of darts of the face just discovered. -/
theorem Frontier.peel_frontier_support [Finite m.Dart] (h : Frontier e) {d a : m.Dart}
    (ha : a ∈ (edgePeel e d).holes.flatten) :
    a ∈ e.holes.flatten ∨ (d ∉ e.sides ∧ m.leftFace (m.edge a) = m.leftFace d) := by
  obtain ⟨q, hq, haq⟩ := List.mem_flatten.mp ha
  obtain ⟨c, hc, hq⟩ := List.mem_flatMap.mp hq
  by_cases hd : d ∈ c
  · rw [ite_eq_left hd] at hq
    exact ((replacement_facts h hc hd).2.1 _ (mem_flat hq haq)).imp_left (mem_flat hc)
  · rw [ite_eq_right hd, List.mem_singleton] at hq
    exact Or.inl (mem_flat hc (hq ▸ haq))

/-- Once an edge is glued, peeling never cuts it again. -/
theorem Frontier.isGlued_peel [Finite m.Dart] (h : Frontier e) (d : m.Dart) :
    IsGlued e ≤ IsGlued (edgePeel e d) := by
  rintro b ⟨hb, hb₁, hb₂⟩
  have ha : m.edge b ∈ e.sides := h.valid.edge_mem_of_no_hole hb
    (fun c hc hm => hb₂ (mem_flat hc hm))
  have hkeep {x : m.Dart} (hx : x ∉ e.holes.flatten) (hx' : m.edge x ∈ e.sides) :
      x ∉ (edgePeel e d).holes.flatten := by
    intro hu
    rcases h.peel_frontier_support hu with hu | ⟨hn, hu⟩
    · exact hx hu
    · exact hn (show m.leftFace d ∈ e.faces by rw [← hu]; exact hx')
  exact ⟨Or.inr hb, hkeep hb₁ ha, hkeep hb₂ (by simpa only [m.edge_edge])⟩

private theorem gluedStep_peel [Finite m.Dart] (h : Frontier e) (d : m.Dart) :
    GluedStep e ≤ GluedStep (edgePeel e d) := by
  intro b a hab
  exact hab.imp_right (fun ⟨he, hgl⟩ => ⟨he, h.isGlued_peel d b hgl⟩)

private theorem peel_facts [Finite m.Dart] (h : Frontier e) {d : m.Dart}
    (hd : ∃ c ∈ e.holes, d ∈ c) :
    Frontier (edgePeel e d) ∧ IsGlued (edgePeel e d) (m.edge d) := by
  obtain ⟨c, hc, hdc⟩ := hd
  obtain ⟨p, r, hr⟩ := List.append_of_mem hc
  let q := peelHole e.faces d (after d c)
  obtain ⟨hq, hsupport, hdq, heq, hclosed⟩ := replacement_facts h hc hdc
  have hnd : (p.flatten ++ c ++ r.flatten).Nodup := by
    simpa only [hr, List.flatten_append, List.flatten_cons, List.append_assoc] using h.nodup
  have hn₁ := List.nodup_append'.mp hnd
  have hn₂ := List.nodup_append'.mp hn₁.1
  have hpc {a : m.Dart} (ha : a ∈ c) : a ∉ p.flatten :=
    fun hp => List.disjoint_left.mp hn₂.2.2 hp ha
  have hrc {a : m.Dart} (ha : a ∈ c) : a ∉ r.flatten :=
    fun hh => List.disjoint_left.mp hn₁.2.2 (List.mem_append_right _ ha) hh
  have hpr : p.flatten.Disjoint r.flatten :=
    fun _ ha hb => hn₁.2.2 (List.mem_append_left _ ha) hb
  have hrepl : (edgePeel e d).holes = p ++ q ++ r := by
    change e.holes.flatMap _ = _
    rw [hr, List.flatMap_append, List.flatMap_cons,
      flatMap_unchanged d _ (hpc hdc), flatMap_unchanged d _ (hrc hdc), ite_eq_left hdc,
      List.append_assoc]
  have hflat : (edgePeel e d).holes.flatten = p.flatten ++ q.flatten ++ r.flatten := by
    rw [hrepl, List.flatten_append, List.flatten_append]
  have hold {a : m.Dart} (ha : a ∈ e.sides) : a ∈ (edgePeel e d).sides := Or.inr ha
  have hconnect {a : m.Dart} (ha : a ∈ e.sides) :
      Relation.ReflTransGen (GluedStep (edgePeel e d)) (m.edge m.root) a :=
    Relation.ReflTransGen.mono (gluedStep_peel h d) _ _ (h.connected _ ha)
  have hflat' : e.holes.flatten = p.flatten ++ c ++ r.flatten := by
    simp only [hr, List.flatten_append, List.flatten_cons, List.append_assoc]
  have hpair {b : m.Dart} (hb : b ∈ c) (hb' : b ∉ q.flatten) :
      b ∉ (edgePeel e d).holes.flatten := by
    rw [hflat, List.mem_append, List.mem_append, not_or, not_or]
    exact ⟨⟨hpc hb, hb'⟩, hrc hb⟩
  have hedge : m.edge d ∉ (edgePeel e d).holes.flatten := by
    by_cases hs : d ∈ e.sides
    · exact hpair (h.opposite_mem hc hdc hs) heq
    · have hnot : m.edge d ∉ e.holes.flatten := by
        intro hm
        obtain ⟨k, hk, ha⟩ := List.mem_flatten.mp hm
        have hi := h.valid.right_side k hk _ ha
        change m.leftFace (m.edge (m.edge d)) ∈ e.faces at hi
        rw [m.edge_edge] at hi
        exact hs hi
      rw [hflat', List.mem_append, List.mem_append, not_or, not_or] at hnot
      rw [hflat, List.mem_append, List.mem_append, not_or, not_or]
      exact ⟨⟨hnot.1.1, heq⟩, hnot.2⟩
  have hdold := h.valid.right_side c hc d hdc
  have hgl : IsGlued (edgePeel e d) (m.edge d) :=
    ⟨hold hdold, hedge, by simpa only [m.edge_edge] using hpair hdc hdq⟩
  refine ⟨⟨valid_edgePeel h.valid ⟨c, hc, hdc⟩, ?_, ?_, ?_⟩, hgl⟩
  · have hqout {a : m.Dart} (ha : a ∈ q.flatten) :
        a ∉ p.flatten ∧ a ∉ r.flatten := by
      rcases hsupport _ ha with ha | ⟨hn, he⟩
      · exact ⟨hpc ha, hrc ha⟩
      · have hx (a : m.Dart) (ha : a ∈ e.holes.flatten) : m.edge a ∈ e.sides := by
          obtain ⟨b, hb, hab⟩ := List.mem_flatten.mp ha
          exact h.valid.right_side _ hb _ hab
        have ho : a ∉ e.holes.flatten := fun ha => hn (show m.leftFace d ∈ e.faces by
          rw [← he]
          exact hx _ ha)
        rw [hflat', List.mem_append, List.mem_append, not_or, not_or] at ho
        exact ⟨ho.1.1, ho.2⟩
    rw [hflat, List.nodup_append']
    refine ⟨List.nodup_append'.mpr ⟨hn₂.1, hq, ?_⟩, hn₁.2.1, ?_⟩
    · exact fun _ hp hq => (hqout hq).1 hp
    · intro a ha hb
      rcases List.mem_append.mp ha with ha | ha
      · exact hpr ha hb
      · exact (hqout ha).2 hb
  · intro b hb
    rw [hrepl, List.mem_append, List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · exact h.closed b (by rw [hr]; exact List.mem_append_left _ hb)
    · exact hclosed b hb
    · exact h.closed b (by rw [hr]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hb))
  · intro a ha
    rcases Set.mem_insert_iff.mp ha with he | ho
    · exact ((hconnect hdold).tail (Or.inr ⟨(m.edge_edge d).symm, hgl⟩)).trans
        (face_steps _ he)
    · exact hconnect ho

/-- Peeling preserves the ordered, dart-disjoint, closed frontier. -/
theorem Frontier.peel [Finite m.Dart] (h : Frontier e) {d : m.Dart}
    (hd : ∃ c ∈ e.holes, d ∈ c) : Frontier (edgePeel e d) :=
  (peel_facts h hd).1

/-- The selected edge is glued as soon as it is peeled. -/
theorem Frontier.peeled_glued [Finite m.Dart] (h : Frontier e) {d : m.Dart}
    (hd : ∃ c ∈ e.holes, d ∈ c) : IsGlued (edgePeel e d) (m.edge d) :=
  (peel_facts h hd).2

/-- All finite reachable exploration states satisfy the ordered frontier invariant. -/
theorem frontier_of_reachable [Finite m.Dart] (hp : 0 < m.perimeter)
    (he : EdgeReachable e) : Frontier e := by
  induction he with
  | start => exact frontier_start _ hp
  | peel _ _ _ hd ih => exact ih.peel hd

/-- An explored map's root and glued edges determine its isomorphism on
explored darts. -/
theorem Frontier.isIso_eqOn (h : Frontier e) {m' : RootedMap} {e' : WithHoles m'}
    {f g : m.Dart → m'.Dart} (hf : IsIso f e e') (hg : IsIso g e e') :
    Set.EqOn f g e.sides := by
  apply isIso_eqOn_of_connected h.valid _ hf hg
  intro d hd
  refine Relation.ReflTransGen.mono ?_ _ _ (h.connected d hd)
  intro a b hab
  rcases hab with hab | ⟨rfl, _, _, hb⟩
  · exact Or.inl hab
  · exact Or.inr ⟨rfl, fun c hc hm => hb (mem_flat hc hm)⟩

/-- Edges glued at an earlier exploration state are still glued at a later state. -/
theorem explore_isGlued_mono [Finite m.Dart] (hp : 0 < m.perimeter)
    (A : EdgePeelingAlgorithm) {n k : ℕ} (hnk : n ≤ k) :
    IsGlued (A.explore m n) ≤ IsGlued (A.explore m k) := by
  induction k, hnk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine le_trans ih ?_
    have h := frontier_of_reachable hp (explore_reachable A m k)
    rw [EdgePeelingAlgorithm.explore]
    split
    · exact h.isGlued_peel _
    · exact le_rfl

/-- The interiors of the indexed holes in a finite reachable exploration
state are pairwise disjoint. -/
theorem Frontier.pairwise_inside [Finite m.Dart] (h : Frontier e) :
    Pairwise (Function.onFun Disjoint (fun i : Fin e.holes.length => m.inside e.holes[i])) := by
  intro i j hij
  have hp := List.pairwise_iff_getElem.mp h.holes_disjoint
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h.inside_disjoint (List.getElem_mem i.isLt) (List.getElem_mem j.isLt)
      (hp i.val j.val i.isLt j.isLt hlt)
  · exact (h.inside_disjoint (List.getElem_mem j.isLt) (List.getElem_mem i.isLt)
      (hp j.val i.val j.isLt i.isLt hgt)).symm

end GrowthFragmentationMartingales.P63
