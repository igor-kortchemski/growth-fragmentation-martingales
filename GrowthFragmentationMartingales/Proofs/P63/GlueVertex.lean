/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.FrontierOrder
public import GrowthFragmentationMartingales.Proofs.P63.GlueFill
public import PercolationLooptrees.Proofs.Shared.SubmapPlanar

@[expose] public section

open Function Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles PercolationLooptrees PercolationLooptrees.Proofs.SubmapPlanar
open scoped Classical

namespace GrowthFragmentationMartingales.P63

/-- The forward cyclic index is the successor index modulo the length. -/
theorem finRotate_val_mod {n : ℕ} (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  let : NeZero n := i.neZero
  rw [finRotate_apply, Fin.val_add]
  change (i.val + 1 % n) % n = _
  exact Nat.add_mod_mod _ _ _

/-- An adjacent pair of cyclic indices is a link of the cyclic chain. -/
theorem chain_finRotate {α : Type*} {R : α → α → Prop} {l : List α}
    (h : Cycle.Chain R l) (i : Fin l.length) : R l[i] l[finRotate l.length i] := by
  cases l with
  | nil => exact i.elim0
  | cons a l =>
    have H := (Cycle.chain_coe_cons _ _ _).mp h
    have H' : ((a :: l) ++ [a]).IsChain R := by simpa only [List.cons_append] using H
    have hi : i.val + 1 < ((a :: l) ++ [a]).length := by simp; omega
    have hh := List.isChain_iff_getElem.mp H' i.val hi
    rw [List.getElem_append_left i.isLt] at hh
    by_cases hj : i.val + 1 < (a :: l).length
    · rw [List.getElem_append_left hj] at hh
      have he : finRotate (a :: l).length i = ⟨i.val + 1, hj⟩ :=
        Fin.ext ((finRotate_val_mod i).trans (Nat.mod_eq_of_lt hj))
      have hs := congrArg (fun k : Fin (a :: l).length => (a :: l)[k]) he
      exact hs.symm ▸ hh
    · have heq : i.val + 1 = (a :: l).length := by omega
      have hlast : ((a :: l) ++ [a])[i.val + 1] = a :=
        ((List.getElem_append_right (by omega : (a :: l).length ≤ i.val + 1))).trans (by
          simp only [show i.val + 1 - (a :: l).length = 0 by omega, List.getElem_cons_zero])
      have hh := (List.isChain_iff_getElem.mp H' i.val hi)
      rw [List.getElem_append_left i.isLt, hlast] at hh
      have he : finRotate (a :: l).length i = ⟨0, by simp⟩ :=
        Fin.ext (by rw [finRotate_val_mod, heq, Nat.mod_self])
      have hs := congrArg (fun k : Fin (a :: l).length => (a :: l)[k]) he
      exact hs.symm ▸ hh

namespace GlueData

variable {m : BMap} {e : WithHoles m.toRootedMap} (U : GlueData e)
variable [Finite m.Dart]
variable (h : Frontier e)

/-- The glued darts coming from the filling components, including the
boundary slots that represent exterior filling darts. -/
def fillingDarts : Set U.Dart := range (fun a : Σ i, (U.filling i).Dart => U.dartEquiv h (.inr a))

theorem mem_fillingDarts_iff (d : U.Dart) :
    d ∈ U.fillingDarts h ↔ ∃ a : Σ i, (U.filling i).Dart, U.dartEquiv h (.inr a) = d := Iff.rfl

theorem not_mem_fillingDarts_iff (d : U.Dart) :
    d ∉ U.fillingDarts h ↔ ∃ a : {d : m.Dart // IsGlued e d}, U.dartEquiv h (.inl a) = d := by
  obtain ⟨b, rfl⟩ := (U.dartEquiv h).surjective d
  cases b with
  | inl a =>
    refine ⟨fun _ => ⟨a, rfl⟩, ?_⟩
    rintro - ⟨b, hb⟩
    exact Sum.inr_ne_inl ((U.dartEquiv h).injective hb)
  | inr a =>
    refine ⟨fun hn => (hn ⟨a, rfl⟩).elim, ?_⟩
    rintro ⟨b, hb⟩
    exact (Sum.inl_ne_inr ((U.dartEquiv h).injective hb)).elim

theorem embed_fillingDarts_of_glued {d : m.Dart} (hd : IsGlued e d) :
    U.embed h d ∉ U.fillingDarts h := by
  rw [U.not_mem_fillingDarts_iff h, U.embed_of_mem h hd.1]
  exact ⟨⟨d, hd⟩, U.dartEquiv_glued h _⟩

theorem vertex_embed_glued {d : m.Dart} (hd : IsGlued e d) :
    U.vertex h (U.embed h d) = U.embed h (m.vertex d) := by
  have he := ((isGlued_edge h d).mpr hd).1
  have hv : m.vertex d ∈ e.sides := by
    change m.leftFace (m.vertex d) ∈ e.faces
    rw [K5Potential.leftFace_vertex]
    exact he
  rw [U.embed_of_mem h hd.1, U.embed_of_mem h hv]
  change U.face (U.edge h (.inl ⟨d, hd.1⟩)) = _
  rw [U.edge_glued h ⟨d, hd⟩, U.face_exposed]
  simp only [vertex_eq_face_edge]

private theorem gluedVertexPath {a b : m.Dart}
    (H : Relation.ReflTransGen (GluedVertexStep e) a b) :
    ∃ k : ℕ, (U.vertex h)^[k] (U.embed h a) = U.embed h b ∧
      ∀ j < k, (U.vertex h)^[j] (U.embed h a) ∉ U.fillingDarts h := by
  induction H with
  | refl => exact ⟨0, rfl, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | @tail x y _ hs ih =>
    obtain ⟨k, hk, hmin⟩ := ih
    obtain ⟨hs, rfl⟩ := hs
    have hp := U.vertex_embed_glued h hs
    refine ⟨k + 1, ?_, ?_⟩
    · rw [iterate_succ_apply', hk, hp, vertex_eq_face_edge]
    · intro j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · exact hmin _ hj'
      · rw [hk]
        exact U.embed_fillingDarts_of_glued h hs

omit [Finite m.Dart] in
private theorem outerEquiv_face (i : Fin e.holes.length) (j : Fin e.holes[i].length) :
    (U.filling i).face (U.outerEquiv i j).val =
      (U.outerEquiv i ((finRotate e.holes[i].length).symm j)).val := by
  let k := (finRotate e.holes[i].length).symm j
  have hj : finRotate e.holes[i].length k = j := Equiv.apply_symm_apply _ _
  have hp : 0 < (U.filling i).perimeter := perimeter_pos _
  have heq : (j : ℕ) = (k.val + 1) % (U.filling i).perimeter := by
    rw [U.perimeter i, ← finRotate_val_mod, hj]
  have hcont : contour (U.filling i).toRootedMap j.val =
      contour (U.filling i).toRootedMap (k.val + 1) := by
    rw [heq, contour_mod hp]
  change (U.filling i).face ((U.filling i).edge (contour _ j.val)) =
    (U.filling i).edge (contour _ k.val)
  rw [hcont, face_edge_contour]

variable [∀ i, Finite (U.filling i).Dart]

/-- Passing through the explored sides is exactly the first-return vertex
rotation on the filling darts. -/
theorem firstReturn_glued_vertex
    (hl : ∀ c ∈ e.holes, Cycle.Chain (FrontierLink e) c)
    (i : Fin e.holes.length) (a : (U.filling i).Dart) :
    firstReturn (U.vertex h) (U.fillingDarts h) (U.fillingEmbed h i a) =
      U.fillingEmbed h i ((U.filling i).vertex a) := by
  let b := (U.filling i).edge a
  have hstep : U.vertex h (U.fillingEmbed h i a) = U.face (U.fillingEmbed h i b) := by
    change U.face (U.edge h (U.fillingEmbed h i a)) = _
    rw [← U.fillingEmbed_edge h i]
  by_cases hb : (U.filling i).leftFace b = (U.filling i).externalFace
  · obtain ⟨j, hj⟩ := (U.outerEquiv i).surjective ⟨b, hb⟩
    let k := (finRotate e.holes[i].length).symm j
    have hk : finRotate e.holes[i].length k = j := Equiv.apply_symm_apply _ _
    have hb' : (U.outerEquiv i j).val = b := congrArg Subtype.val hj
    have hf' : (U.outerEquiv i k).val = (U.filling i).vertex a := by
      rw [vertex_eq_face_edge]
      change _ = (U.filling i).face b
      rw [← hb', U.outerEquiv_face]
    have hslot (z : Fin e.holes[i].length) :
        U.fillingEmbed h i (U.outerEquiv i z).val = U.embed h (m.edge (holeDart e ⟨i, z⟩)) := by
      change U.dartEquiv h (.inr ⟨i, (U.outerEquiv i z).val⟩) = _
      rw [U.dartEquiv_outer]
      have hside := (holeSlotEquiv h ⟨i, z⟩).val.property
      rw [holeSlotEquiv_val h ⟨i, z⟩] at hside
      rw [U.embed_of_mem h hside]
      exact congrArg Sum.inl (Subtype.ext (holeSlotEquiv_val h ⟨i, z⟩))
    let start := m.face (m.edge (holeDart e ⟨i, j⟩))
    let stop := m.edge (holeDart e ⟨i, k⟩)
    have hstart : U.vertex h (U.fillingEmbed h i a) = U.embed h start := by
      rw [hstep, ← hb', hslot]
      have hs : m.edge (holeDart e ⟨i, j⟩) ∈ e.sides :=
        h.valid.right_side _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt)
      rw [U.embed_of_mem h hs, U.face_exposed]
      exact (U.embed_of_mem h (face_mem_sides.mpr hs)).symm
    have hstop : U.fillingEmbed h i ((U.filling i).vertex a) = U.embed h stop := by
      rw [← hf', hslot]
    have H : FrontierLink e (holeDart e ⟨i, k⟩) (holeDart e ⟨i, j⟩) := by
      rw [← hk]
      exact chain_finRotate (hl _ (List.getElem_mem i.isLt)) k
    obtain ⟨n, hn, hmin⟩ := U.gluedVertexPath h H
    have hret : (U.vertex h)^[n + 1] (U.fillingEmbed h i a) =
        U.fillingEmbed h i ((U.filling i).vertex a) := by
      rw [iterate_succ_apply, hstart]
      exact hn.trans hstop.symm
    rw [firstReturn_eq_iterate (k := n + 1) (by omega) ?_ ?_, hret]
    · rw [hret]
      exact ⟨⟨i, (U.filling i).vertex a⟩, rfl⟩
    · intro j hj hlt
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rw [iterate_succ_apply, hstart]
      exact hmin k (by omega)
  · have hs : U.vertex h (U.fillingEmbed h i a) =
        U.fillingEmbed h i ((U.filling i).vertex a) := by
      rw [hstep, vertex_eq_face_edge, ← U.gluedMap_face h]
      exact (U.fillingEmbed_face h i b hb).symm
    rw [firstReturn_eq_iterate (k := 1) one_pos ?_ (fun _ h₁ h₂ => by omega)]
    · exact hs
    · rw [iterate_one, hs]
      exact ⟨⟨i, (U.filling i).vertex a⟩, rfl⟩

end GlueData

end GrowthFragmentationMartingales.P63
