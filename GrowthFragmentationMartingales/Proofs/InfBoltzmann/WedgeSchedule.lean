/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.WedgeClosure

@[expose] public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.InfBoltzmann

open P63

private theorem opposite_on_frontier_iff {m u : BMap} {e : WithHoles m.toRootedMap}
    {s : WithHoles u.toRootedMap} {f : m.Dart → u.Dart} (hf : IsIso f e s) (hv : Valid e)
    {a : m.Dart} (ha : a ∈ e.sides) :
    m.edge a ∈ e.holes.flatten ↔ u.edge (f a) ∈ s.holes.flatten := by
  have he : s.holes.flatten = e.holes.flatten.map (across f) := by
    rw [hf.holes]
    generalize e.holes = l
    induction l with
    | nil => rfl
    | cons c l ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
  rw [he]
  refine ⟨fun h => List.mem_map.mpr ⟨m.edge a, h, by simp only [across, m.edge_edge]⟩, ?_⟩
  rintro h
  obtain ⟨b, hb, heq⟩ := List.mem_map.mp h
  obtain ⟨c, hc, hbc⟩ := List.mem_flatten.mp hb
  have hab : m.edge b = a :=
    hf.bijOn.injOn (hv.right_side c hc b hbc) ha (u.edge.injective heq)
  rwa [← hab, m.edge_edge]

/-- Words read from the root using face rotations and settled edges.
A word ceases to be readable at its first unsettled crossing. -/
noncomputable def readWord {m : BMap} (e : WithHoles m.toRootedMap) :
    List Bool → m.Dart → Option m.Dart
  | [], a => some a
  | false :: w, a => readWord e w (m.face a)
  | true :: w, a => if m.edge a ∈ e.holes.flatten then none else readWord e w (m.edge a)

theorem readWord_side {m : BMap} {e : WithHoles m.toRootedMap} (hv : Valid e)
    (w : List Bool) {a b : m.Dart} (ha : a ∈ e.sides) (hb : readWord e w a = some b) :
    b ∈ e.sides := by
  induction w generalizing a with
  | nil => exact (Option.some.inj hb) ▸ ha
  | cons x w ih =>
    cases x
    · exact ih (face_mem_sides.mpr ha) hb
    · by_cases hm : m.edge a ∈ e.holes.flatten
      · simp [readWord, hm] at hb
      · exact ih (hv.edge_mem_of_no_hole ha (fun _ hc hx => hm (List.mem_flatten.mpr ⟨_, hc, hx⟩)))
          (by simpa only [readWord, ite_eq_right hm] using hb)

theorem readWord_map {m u : BMap} {e : WithHoles m.toRootedMap}
    {s : WithHoles u.toRootedMap} {f : m.Dart → u.Dart} (hf : IsIso f e s)
    (hv : Valid e) (w : List Bool) {a : m.Dart} (ha : a ∈ e.sides) :
    readWord s w (f a) = (readWord e w a).map f := by
  induction w generalizing a with
  | nil => rfl
  | cons x w ih =>
    cases x
    · simp only [readWord, ← hf.face _ ha]
      exact ih (face_mem_sides.mpr ha)
    · have he := opposite_on_frontier_iff hf hv ha
      by_cases hm : m.edge a ∈ e.holes.flatten
      · simp [readWord, hm, he.mp hm]
      · have ho : ∀ c ∈ e.holes, m.edge a ∉ c :=
          fun c hc hx => hm (List.mem_flatten.mpr ⟨c, hc, hx⟩)
        simp only [readWord, ite_eq_right hm, ite_eq_right (he.not.mp hm)]
        rw [← hf.edge _ ha ho]
        exact ih (hv.edge_mem_of_no_hole ha ho)

/-- The frontier target of a displayed dart is reached by rotating
from that dart up to the first unsettled crossing. -/
def VertexTarget {m : BMap} (e : WithHoles m.toRootedMap) (a d : m.Dart) : Prop :=
  ∃ n : ℕ, (∀ i < n, m.edge (m.vertex^[i] a) ∉ e.holes.flatten) ∧
    d = m.edge (m.vertex^[n] a) ∧ d ∈ e.holes.flatten

theorem vertexTarget_unique {m : BMap} {e : WithHoles m.toRootedMap}
    {a d b : m.Dart} (hd : VertexTarget e a d) (hb : VertexTarget e a b) : d = b := by
  obtain ⟨n, hn, rfl, hd⟩ := hd
  obtain ⟨k, hk, rfl, hb⟩ := hb
  have he : n = k := le_antisymm (le_of_not_gt (fun h => hn k h hb))
    (le_of_not_gt (fun h => hk n h hd))
  rw [he]

private theorem vertexTarget_across {m u : BMap} {e : WithHoles m.toRootedMap}
    {s : WithHoles u.toRootedMap} {f : m.Dart → u.Dart} (hf : IsIso f e s)
    (hv : Valid e) {a d : m.Dart} (ha : a ∈ e.sides) (hd : VertexTarget e a d) :
    VertexTarget s (f a) (across f d) := by
  obtain ⟨n, hn, rfl, hd⟩ := hd
  have H (i : ℕ) (hi : i ≤ n) :
      m.vertex^[i] a ∈ e.sides ∧ f (m.vertex^[i] a) = u.vertex^[i] (f a) := by
    induction i with
    | zero => exact ⟨ha, rfl⟩
    | succ i ih =>
      obtain ⟨hside, he⟩ := ih (by omega)
      have hno : ∀ c ∈ e.holes, m.edge (m.vertex^[i] a) ∉ c :=
        fun c hc h => hn i (by omega) (List.mem_flatten.mpr ⟨c, hc, h⟩)
      have hcross := hv.edge_mem_of_no_hole hside hno
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hm (x : m.Dart) : m.vertex x = m.face (m.edge x) := by
        change m.vertex x = m.vertex (m.edge (m.edge x))
        rw [m.edge_edge]
      rw [hm, hf.face _ hcross, hf.edge _ hside hno, he]
      exact ⟨face_mem_sides.mpr hcross, by simp only [RootedMap.face, Equiv.trans_apply, u.edge_edge]⟩
  refine ⟨n, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hs, he⟩ := H i hi.le
    rw [← he]
    exact (opposite_on_frontier_iff hf hv hs).not.mp (hn i hi)
  · simp only [across, m.edge_edge, (H n le_rfl).2]
  · simpa only [across, m.edge_edge] using (opposite_on_frontier_iff hf hv (H n le_rfl).1).mp hd

/-- A natural priority identifies a word uniquely. The word anchors
the search for the first unsettled wedge at a particular vertex. -/
def WedgeCandidate {m : BMap} (e : WithHoles m.toRootedMap) (k : ℕ) (d : m.Dart) : Prop :=
  ∃ (w : List Bool) (a : m.Dart), Encodable.encode w = k ∧
    readWord e w (m.edge m.root) = some a ∧ VertexTarget e a d

private theorem candidate_unique {m : BMap} {e : WithHoles m.toRootedMap} {k : ℕ}
    {d b : m.Dart} (hd : WedgeCandidate e k d) (hb : WedgeCandidate e k b) : d = b := by
  obtain ⟨w, a, hw, ha, hd⟩ := hd
  obtain ⟨w', a', hw', ha', hb⟩ := hb
  have he := Encodable.encode_injective (hw.trans hw'.symm)
  subst w'
  have he' := Option.some.inj (ha.symm.trans ha')
  subst a'
  exact vertexTarget_unique hd hb

theorem candidate_map {m u : BMap} {e : WithHoles m.toRootedMap}
    {s : WithHoles u.toRootedMap} {f : m.Dart → u.Dart} (hf : IsIso f e s)
    (hv : Valid e) {k : ℕ} {d : m.Dart} (hd : WedgeCandidate e k d) :
    WedgeCandidate s k (across f d) := by
  obtain ⟨w, a, hw, ha, hd⟩ := hd
  have hside := readWord_side hv w hv.root_side ha
  have hr := readWord_map hf hv w hv.root_side
  rw [hf.root, ha, Option.map_some] at hr
  exact ⟨w, f a, hw, hr, vertexTarget_across hf hv hside hd⟩

noncomputable def nextWedge {m : BMap} (e : WithHoles m.toRootedMap) : Option m.Dart :=
  if h : ∃ k, ∃ d, WedgeCandidate e k d then some (Classical.choose (Nat.find_spec h)) else none

/-- The selected wedge has the least eligible priority and is uniquely
determined by the explored state. -/
theorem nextWedge_eq_some_of_minimal {m : BMap} {e : WithHoles m.toRootedMap}
    {k : ℕ} {d : m.Dart} (hd : WedgeCandidate e k d)
    (hmin : ∀ j < k, ¬ ∃ b, WedgeCandidate e j b) :
    nextWedge e = some d := by
  classical
  have h : ∃ k, ∃ d, WedgeCandidate e k d := ⟨k, d, hd⟩
  have he : Nat.find h = k := le_antisymm (Nat.find_min' h ⟨d, hd⟩)
    (le_of_not_gt (fun hn => hmin _ hn (Nat.find_spec h)))
  rw [nextWedge, dite_eq_left h]
  apply congrArg some
  apply candidate_unique _ hd
  rw [← he]
  exact Classical.choose_spec (Nat.find_spec h)

/-- Explore the wedge of the least-priority readable word whose vertex
has an unsettled frontier crossing. -/
noncomputable def wedgeAlgorithm : EdgePeelingAlgorithm where
  next _ e := nextWedge e
  mem_hole := by
    intro m e d hd
    unfold nextWedge at hd
    split at hd
    · rename_i h
      rw [← Option.some.inj hd]
      obtain ⟨w, a, hw, ha, n, hn, he, hm⟩ := Classical.choose_spec (Nat.find_spec h)
      exact List.mem_flatten.mp hm
    · contradiction
  next_eq := by
    intro m u e s f he hs hf
    let h₁ := valid_of_edgeReachable (perimeter_pos m) he
    let h₂ := valid_of_edgeReachable (perimeter_pos u) hs
    have hex (k : ℕ) : (∃ d, WedgeCandidate e k d) ↔ ∃ d, WedgeCandidate s k d := by
      refine ⟨fun ⟨d, hd⟩ => ⟨_, candidate_map hf h₁ hd⟩, ?_⟩
      obtain ⟨g, hg⟩ := same_symm h₁ h₂ (show e.Same s from ⟨f, hf⟩)
      exact fun ⟨d, hd⟩ => ⟨_, candidate_map hg h₂ hd⟩
    by_cases h : ∃ k, ∃ d, WedgeCandidate e k d
    · let k := Nat.find h
      let d := Classical.choose (Nat.find_spec h)
      have hd : WedgeCandidate e k d := Classical.choose_spec (Nat.find_spec h)
      have hmin (j : ℕ) (hj : j < k) := Nat.find_min h hj
      change nextWedge s = (nextWedge e).map (across f)
      rw [nextWedge_eq_some_of_minimal hd hmin,
        nextWedge_eq_some_of_minimal (candidate_map hf h₁ hd) (fun j hj => (hex j).not.mp (hmin j hj))]
      rfl
    · have hs : ¬ ∃ k, ∃ d, WedgeCandidate s k d := fun ⟨k, hk⟩ => h ⟨k, (hex k).mpr hk⟩
      change nextWedge s = (nextWedge e).map (across f)
      rw [nextWedge, dite_eq_right hs, nextWedge, dite_eq_right h]
      rfl

end GrowthFragmentationMartingales.InfBoltzmann
