/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.FrontierWalk
public import GrowthFragmentationMartingales.Proofs.T68.DualBall

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2

namespace GrowthFragmentationMartingales.T68

/-- After peeling at the clockwise end of the low block, the remaining list
starts with the upper block and ends with the unpeeled lower block. -/
@[expose] def TurnArc {D : Type*} (low : D → Bool) (l : List D) : Prop :=
  ∃ upper lower, l = upper ++ lower ∧
    (∀ a ∈ upper, low a = false) ∧ (∀ a ∈ lower, low a = true)

private theorem countP_upper {D : Type*} {low : D → Bool} {l : List D}
    (h : ∀ a ∈ l, low a = false) : l.countP low = 0 := by
  apply List.countP_eq_zero.mpr
  intro a ha
  simp [h a ha]

private theorem countP_drop_of_turnArc {D : Type*} {low : D → Bool} {l : List D}
    (h : TurnArc low l) (n : ℕ) :
    (l.drop n).countP low = min (l.length - n) (l.countP low) := by
  obtain ⟨u, v, rfl, hu, hv⟩ := h
  have huv : (u ++ v).countP low = v.length := by
    rw [List.countP_append, countP_upper hu, List.countP_eq_length.mpr hv, zero_add]
  rw [List.drop_append, List.countP_append, countP_upper (fun a ha => hu a (List.mem_of_mem_drop ha)),
    List.countP_eq_length.mpr (fun a ha => hv a (List.mem_of_mem_drop ha)), zero_add,
    List.length_drop, List.length_append, huv]
  omega

private theorem countP_take_of_turnArc {D : Type*} {low : D → Bool} {l : List D}
    (h : TurnArc low l) (n : ℕ) :
    (l.take n).countP low = l.countP low - (l.length - n) := by
  have hh := congrArg (List.countP low) (List.take_append_drop n l)
  rw [List.countP_append, countP_drop_of_turnArc h n] at hh
  omega

theorem TurnArc.drop {D : Type*} {low : D → Bool} {l : List D} (h : TurnArc low l) (n : ℕ) :
    TurnArc low (l.drop n) := by
  obtain ⟨u, v, rfl, hu, hv⟩ := h
  exact ⟨_, _, List.drop_append, fun a ha => hu a (List.mem_of_mem_drop ha),
    fun a ha => hv a (List.mem_of_mem_drop ha)⟩

theorem TurnArc.take {D : Type*} {low : D → Bool} {l : List D} (h : TurnArc low l) (n : ℕ) :
    TurnArc low (l.take n) := by
  obtain ⟨u, v, rfl, hu, hv⟩ := h
  exact ⟨_, _, List.take_append, fun a ha => hu a (List.mem_of_mem_take ha),
    fun a ha => hv a (List.mem_of_mem_take ha)⟩

/-- In a gluing, keeping the suffix places the discarded part on the upper side.
The remaining lower count is capped by the new perimeter. Keeping the prefix
places the discarded part on the lower side. Its length is the additional consumption. -/
theorem countP_gluing_of_turnArc {D : Type*} {low : D → Bool} {arc front back : List D} {a : D}
    (h : TurnArc low arc) (hs : arc = front ++ a :: back) :
    back.countP low = min back.length (arc.countP low) ∧
      front.countP low = min front.length (arc.countP low - (back.length + 1)) ∧
      TurnArc low front ∧ TurnArc low back := by
  have hb : arc.drop (front.length + 1) = back := by rw [hs, List.drop_append]; simp
  have hf : arc.take front.length = front := by rw [hs]; simp
  have hl : arc.length = front.length + back.length + 1 := by rw [hs]; simp; omega
  have hcount := countP_take_of_turnArc h front.length
  rw [hf, hl] at hcount
  have hcap : front.countP low ≤ front.length := List.countP_le_length
  refine ⟨?_, ?_, hf ▸ h.take _, hb ▸ h.drop _⟩
  · have H := countP_drop_of_turnArc h (front.length + 1)
    rw [hb, hl, show front.length + back.length + 1 - (front.length + 1) = back.length by omega] at H
    exact H
  · rw [← show front.countP low = arc.countP low - (back.length + 1) by omega, min_eq_right hcap]

/-- At the clockwise end of the lower block a gluing has the one-turn recursion
on each of the two daughters. Their capacities are their full perimeters. -/
theorem peelHole_gluing_turn {m : BMap} {faces : Set m.Face} {d : m.Dart} {arc : List m.Dart}
    (low : m.Dart → Bool) (hd : low d = true) (h : TurnArc low arc)
    (hf : m.leftFace d ∈ faces) (ha : m.edge d ∈ arc) :
    ∃ front back : List m.Dart,
      peelHole faces d arc = [front, back].filter (· ≠ []) ∧
      back.countP low = min back.length ((d :: arc).countP low - 1) ∧
      front.countP low = min front.length ((d :: arc).countP low - 1 - (back.length + 1)) ∧
      (d :: arc).length = front.length + back.length + 2 ∧
      TurnArc low front ∧ TurnArc low back := by
  classical
  let front := arc.takeWhile (fun x => decide (x ≠ m.edge d))
  let back := (arc.dropWhile (fun x => decide (x ≠ m.edge d))).drop 1
  have hs : arc = front ++ m.edge d :: back := P63.split_arc_at ha
  obtain ⟨hb, hp, ht, hu⟩ := countP_gluing_of_turnArc h hs
  refine ⟨front, back, by simp only [peelHole, ite_eq_left hf]; rfl, ?_, ?_, ?_, ht, hu⟩
  · simpa only [List.countP_cons, hd, ite_true, Nat.add_sub_cancel] using hb
  · simpa only [List.countP_cons, hd, ite_true, Nat.add_sub_cancel] using hp
  · simp only [List.length_cons]
    conv_lhs => rw [hs]
    simp
    omega

/-- A discovery at the minimum frontier height prepends upper sides and consumes
one lower side. -/
theorem peelHole_discovery_turn {m : BMap} {e : WithHoles m.toRootedMap} {d : m.Dart}
    {arc : List m.Dart} (he : EdgeReachable e) (hf : m.leftFace d ∉ e.faces)
    (hmin : ∀ c ∈ e.holes, ∀ a ∈ c, faceHeight m.toRootedMap (m.leftFace (m.edge d)) ≤
      faceHeight m.toRootedMap (m.leftFace (m.edge a)))
    (low : m.Dart → Bool) (hlow : ∀ a, low a = true ↔
      faceHeight m.toRootedMap (m.leftFace (m.edge a)) =
        faceHeight m.toRootedMap (m.leftFace (m.edge d)))
    (h : TurnArc low arc) :
    ∃ out, peelHole e.faces d arc = [out] ∧
      out.countP low = (d :: arc).countP low - 1 ∧ TurnArc low out := by
  classical
  let fresh := (List.range (Function.minimalPeriod m.face d - 1)).map
    (fun i => m.edge ((m.face ^ (Function.minimalPeriod m.face d - 1 - i)) d))
  have hnew (a : m.Dart) (ha : a ∈ fresh) : low a = false := by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
    apply Bool.eq_false_iff.mpr
    intro ht
    have hh := (hlow _).mp ht
    rw [m.edge_edge,
      show m.leftFace ((m.face ^ (Function.minimalPeriod m.face d - 1 - k)) d) = m.leftFace d from
        Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _)).symm,
      faceHeight_discovery he hf hmin] at hh
    omega
  have hd := (hlow d).mpr rfl
  refine ⟨fresh ++ arc, by simp only [peelHole, ite_eq_right hf]; rfl, ?_, ?_⟩
  · rw [List.countP_append, countP_upper hnew, zero_add, List.countP_cons, hd]
    simp
  · obtain ⟨u, v, rfl, hu, hv⟩ := h
    exact ⟨fresh ++ u, v, (List.append_assoc ..).symm,
      fun a ha => (List.mem_append.mp ha).elim (hnew a) (hu a), hv⟩

end GrowthFragmentationMartingales.T68
