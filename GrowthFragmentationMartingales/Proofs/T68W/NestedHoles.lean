/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.LocalRewrite

public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68W

variable {m : BMap}

private theorem split_arc_subset {l : List m.Dart} {a b : m.Dart} :
    b ∈ [l.takeWhile (fun x => decide (x ≠ a)), (l.dropWhile (fun x => decide (x ≠ a))).drop 1].flatten → b ∈ l := by
  classical
  let p : m.Dart → Bool := fun x => decide (x ≠ a)
  change b ∈ [l.takeWhile p, (l.dropWhile p).drop 1].flatten → b ∈ l
  have h := List.takeWhile_append_dropWhile (p := p) (l := l)
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append]
  intro hb
  rw [← h, List.mem_append]
  exact hb.imp_right List.mem_of_mem_drop

private theorem leftFace_pow (d : m.Dart) (n : ℕ) :
    m.leftFace ((m.face ^ n) d) = m.leftFace d :=
  Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _)).symm

/-- Darts belonging to a hole, including both orientations of each edge
on the boundary. -/
@[expose] def holeRegion (c : List m.Dart) (a : m.Dart) : Prop :=
  a ∈ c ∨ m.edge a ∈ c ∨ m.leftFace a ∈ m.inside c

theorem holeRegion_edge {c : List m.Dart} {d : m.Dart}
    (hd : holeRegion c d) : holeRegion c (m.edge d) := by
  rcases hd with hd | hd | hi
  · exact Or.inr (Or.inl (by rwa [m.edge_edge]))
  · exact Or.inl hd
  · by_cases hh : d ∈ c
    · exact Or.inr (Or.inl (by rwa [m.edge_edge]))
    · by_cases hh' : m.edge d ∈ c
      · exact Or.inl hh'
      · exact Or.inr (Or.inr (by
          obtain ⟨a,ha,ha',hp⟩ := hi
          exact ⟨a,ha,ha',hp.tail ⟨d,rfl,rfl,hh,hh'⟩⟩))

private theorem child_boundary_cases {e : WithHoles m.toRootedMap}
    {c b : List m.Dart} {d a : m.Dart} (hd : d ∈ c)
    (hb : b ∈ peelHole e.faces d (after d c)) (ha : a ∈ b) :
    a ∈ c ∨ (m.leftFace d ∉ e.faces ∧ m.leftFace (m.edge a) = m.leftFace d) := by
  have hold {v : m.Dart} (hv : v ∈ after d c) : v ∈ c := by
    have H := List.mem_cons_of_mem d hv
    rwa [cons_after hd,List.mem_rotate] at H
  unfold peelHole at hb
  split at hb
  · exact Or.inl (hold (split_arc_subset (List.mem_flatten.mpr ⟨b,(List.mem_filter.mp hb).1,ha⟩)))
  · rename_i hnew
    rw [List.mem_singleton] at hb
    rw [hb,List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact Or.inr ⟨hnew,by rw [m.edge_edge,leftFace_pow]⟩
    · exact Or.inl (hold ha)

/-- Peeling a hole produces daughters whose interiors and boundary darts
are contained in the original hole region. -/
theorem localDaughters_nested [Finite m.Dart] {e : WithHoles m.toRootedMap}
    (F : Frontier e) {c b : List m.Dart} (hc : c ∈ e.holes) {d : m.Dart} (hd : d ∈ c)
    (hb : b ∈ peelHole e.faces d (after d c)) :
    m.inside b ⊆ m.inside c ∧ ∀ a ∈ b, holeRegion c a := by
  let J := edgePeel e d
  let V := F.peel (show ∃ c ∈ e.holes, d ∈ c from ⟨c,hc,hd⟩)
  have hbJ : b ∈ J.holes := List.mem_flatMap.mpr ⟨c,hc,by rwa [ite_eq_left hd]⟩
  have outside {f : m.Face} (hf : f ∈ m.inside b) : f ∉ e.faces :=
    fun h => Set.disjoint_left.mp (V.inside_disjoint_faces hbJ) (Set.mem_insert_of_mem _ h) hf
  have cross {a : m.Dart} (ha : m.leftFace a ∈ m.inside c)
      (ho : m.leftFace (m.edge a) ∉ e.faces) : m.leftFace (m.edge a) ∈ m.inside c := by
    by_contra hn
    exact ho (F.valid.right_side c hc a
      (T68R.mem_hole_of_cross_into_inside F hc ha hn))
  have fresh (hn : m.leftFace d ∉ e.faces) : m.leftFace d ∈ m.inside c := by
    refine ⟨d,hd,fun h => hn ?_,Relation.ReflTransGen.refl⟩
    change d ∈ e.sides
    simpa only [m.edge_edge] using F.valid.right_side c hc _ h
  refine ⟨?_,?_⟩
  · rintro f ⟨a,ha,ha',hpath⟩
    have ho : m.leftFace a ∉ e.faces := outside ⟨a,ha,ha',.refl⟩
    have hstart : m.leftFace a ∈ m.inside c := by
      rcases child_boundary_cases hd hb ha with ha | ⟨hn,he⟩
      · exact ⟨a,ha,fun h => ho (by
          change a ∈ e.sides
          simpa only [m.edge_edge] using F.valid.right_side c hc _ h),.refl⟩
      · have H := cross (he.symm ▸ fresh hn) (by rwa [m.edge_edge] : m.leftFace (m.edge (m.edge a)) ∉ e.faces)
        simpa only [m.edge_edge] using H
    induction hpath with
    | refl => exact hstart
    | tail hp hstep ih =>
      obtain ⟨v,hv,he,hnv,hne⟩ := hstep
      have hnext := outside ⟨a,ha,ha',hp.tail ⟨v,hv,he,hnv,hne⟩⟩
      rw [← he] at hnext ⊢
      exact cross (hv ▸ ih) hnext
  · intro a ha
    rcases child_boundary_cases hd hb ha with ha | ⟨hn,he⟩
    · exact Or.inl ha
    · by_cases hb' : a ∈ c
      · exact Or.inl hb'
      · by_cases he' : m.edge a ∈ c
        · exact Or.inr (Or.inl he')
        · have hh : m.leftFace a ∈ m.inside c := by
            obtain ⟨v,hv,hn',hp⟩ := fresh hn
            refine ⟨v,hv,hn',hp.tail ?_⟩
            exact ⟨m.edge a,he,by rw [m.edge_edge],he',by simpa only [m.edge_edge] using hb'⟩
          exact Or.inr (Or.inr hh)

end GrowthFragmentationMartingales.T68W
