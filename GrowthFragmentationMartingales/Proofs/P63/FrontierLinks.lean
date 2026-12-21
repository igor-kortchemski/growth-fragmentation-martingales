/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.GlueDarts

@[expose] public section

open Function Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles

namespace GrowthFragmentationMartingales.P63

/-- A vertex step across an exposed edge whose pairing has been settled. -/
def GluedVertexStep {T : RootedMap} (e : WithHoles T) (x y : T.Dart) : Prop :=
  IsGlued e x ∧ y = T.face (T.edge x)

/-- A corner from frontier dart `a` to `b` in boundary order. The reverse
vertex traversal starts with the face step across `b` and follows glued
pairs until it reaches the opposite side of `a`. -/
def FrontierLink {T : RootedMap} (e : WithHoles T) (a b : T.Dart) : Prop :=
  Relation.ReflTransGen (GluedVertexStep e) (T.face (T.edge b)) (T.edge a)

variable {m : BMap} {e : WithHoles m.toRootedMap} [Finite m.Dart]

/-- An old corner traversal remains present after another edge is peeled. -/
theorem FrontierLink.peel (h : Frontier e) (d : m.Dart) {a b : m.Dart}
    (hab : FrontierLink e a b) : FrontierLink (edgePeel e d) a b :=
  Relation.ReflTransGen.mono (fun x _ hx => ⟨h.isGlued_peel d x hx.1, hx.2⟩) _ _ hab

/-- Consecutive initial boundary darts are connected by a single face step. -/
theorem initialFrontierLink (m : BMap) (k : ℕ) :
    FrontierLink (WithHoles.start m.toRootedMap)
      (contour m.toRootedMap k) (contour m.toRootedMap (k + 1)) := by
  unfold FrontierLink
  rw [face_edge_contour]

/-- When two frontier darts are glued, the traversals on either side of the
newly paired edge concatenate at that edge. -/
theorem FrontierLink.splice (h : Frontier e) {d a b : m.Dart}
    (hd : ∃ c ∈ e.holes, d ∈ c) (hdb : FrontierLink e d b)
    (had : FrontierLink e a (m.edge d)) :
    FrontierLink (edgePeel e d) a b := by
  have H := hdb.peel h d
  have H' := had.peel h d
  unfold FrontierLink at H H' ⊢
  rw [m.edge_edge] at H'
  exact (H.tail ⟨h.peeled_glued hd, congrArg m.face (m.edge_edge d).symm⟩).trans H'

/-- The first dart inserted during a face discovery inherits the corner
before the peeled dart. -/
theorem FrontierLink.discover_first (h : Frontier e) {d a : m.Dart}
    (hd : ∃ c ∈ e.holes, d ∈ c) (had : FrontierLink e a d) :
    FrontierLink (edgePeel e d) a
      (m.edge ((m.face ^ (minimalPeriod m.face d - 1)) d)) := by
  obtain ⟨n, hn, _⟩ := exists_face_pow (m := m) (d := d) rfl
  have hperiod : minimalPeriod m.face d - 1 + 1 = minimalPeriod m.face d := by omega
  have he : m.face ((m.face ^ (minimalPeriod m.face d - 1)) d) = d := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ', hperiod, Equiv.Perm.coe_pow, iterate_minimalPeriod]
  unfold FrontierLink
  rw [m.edge_edge, he]
  exact (Relation.ReflTransGen.single
    ⟨(isGlued_edge (h.peel hd) d).mp (h.peeled_glued hd), rfl⟩).trans (had.peel h d)

/-- The last dart inserted during a face discovery inherits the corner
after the peeled dart. -/
theorem FrontierLink.discover_last (h : Frontier e) {d b : m.Dart}
    (hd : ∃ c ∈ e.holes, d ∈ c) (hdb : FrontierLink e d b) :
    FrontierLink (edgePeel e d) (m.edge (m.face d)) b := by
  unfold FrontierLink
  rw [m.edge_edge]
  exact (hdb.peel h d).tail ⟨h.peeled_glued hd, congrArg m.face (m.edge_edge d).symm⟩

omit [Finite m.Dart] in
/-- Adjacent new sides of a discovered face have a direct corner traversal. -/
theorem frontierLink_discover_adjacent (e : WithHoles m.toRootedMap) (d : m.Dart) (k : ℕ) :
    FrontierLink e (m.edge ((m.face ^ (k + 1)) d)) (m.edge ((m.face ^ k) d)) := by
  unfold FrontierLink
  rw [m.edge_edge, m.edge_edge, pow_succ', Equiv.Perm.mul_apply]

end GrowthFragmentationMartingales.P63
