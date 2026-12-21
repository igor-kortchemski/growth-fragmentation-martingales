/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.FrontierTransport
public import GrowthFragmentationMartingales.Proofs.P63.HistoryGeometry
public import GrowthFragmentationMartingales.Proofs.P63.GlueVertex
public import PlanarMapsGrowthFragmentations.Peeling.FillingPlanar

@[expose] public section

open Set Function PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.P63

/-- A glued corner is a run of ambient vertex steps whose intermediate
darts are all glued in the explored state. -/
theorem gluedVertexSteps_iterate {T : RootedMap} {e : WithHoles T} {a b : T.Dart}
    (h : Relation.ReflTransGen (GluedVertexStep e) a b) :
    ∃ n : ℕ, T.vertex^[n] a = b ∧ ∀ j < n, IsGlued e (T.vertex^[j] a) := by
  induction h with
  | refl => exact ⟨0, rfl, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | @tail x y _ hs ih =>
    obtain ⟨n, hn, H⟩ := ih
    obtain ⟨hx, rfl⟩ := hs
    refine ⟨n + 1, ?_, ?_⟩
    · rw [iterate_succ_apply', hn, vertex_eq_face_edge]
    · intro j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · exact H j hj'
      · exact hn.symm ▸ hx

variable {m : BMap} {e : WithHoles m.toRootedMap} {c : List m.Dart} [SeparatedHoles e]

private theorem glued_not_inCut (h : Frontier e) (hc : c ∈ e.holes) {d : m.Dart}
    (hd : IsGlued e d) : d ∉ cutDartSet m.toRootedMap c := by
  rintro (hi | hi)
  · exact disjoint_left.mp (SeparatedHoles.disjoint h hc) hd.1 hi
  · exact hd.2.2 (List.mem_flatten.mpr ⟨c, hc, hi⟩)

/-- The cut-out follows the first return of each ambient vertex rotation.
This uses the actual corner walks and permits repeated vertices. -/
theorem cutRootedMap_isSubmap (h : Frontier e) (hc : c ∈ e.holes)
    (hl : Cycle.Chain (FrontierLink e) c) :
    IsSubmap (cutRootedMap h hc) m.toRootedMap Subtype.val := by
  refine ⟨Subtype.val_injective, fun _ => rfl, fun d => ?_⟩
  let b := cutEdge h hc d
  by_cases hb : m.leftFace b.val ∈ m.inside c
  · refine ⟨1, one_pos, ?_, fun _ hj hj' => by omega⟩
    change m.vertex d.val = (cutFace h hc b).val
    rw [cutFace_inner _ _ _ hb]
    exact vertex_eq_face_edge _
  · obtain ⟨i, hi⟩ := (cutExteriorEquiv h hc).surjective ⟨b, hb⟩
    have hbi : (cutExteriorEquiv h hc i).val = b := congrArg Subtype.val hi
    let j := (finRotate c.length).symm i
    have hij : finRotate c.length j = i := Equiv.apply_symm_apply _ _
    have hget : c[finRotate c.length j] = c[i] :=
      congrArg (fun k : Fin c.length => c[k]) hij
    have H : FrontierLink e c[j] c[i] := hget ▸ chain_finRotate hl j
    obtain ⟨n, hn, hN⟩ := gluedVertexSteps_iterate H
    have hd : d.val = c[i] := by
      apply m.edge.injective
      change b.val = _
      rw [← hbi, cutExteriorEquiv_val]
    refine ⟨n + 1, Nat.succ_pos _, ?_, ?_⟩
    · change m.vertex^[n + 1] d.val = (cutFace h hc b).val
      rw [iterate_succ_apply, hd, vertex_eq_face_edge, hn, ← hbi, cutFace_exterior, cutExteriorEquiv_val]
    · intro k hk hk'
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [iterate_succ_apply, hd, vertex_eq_face_edge]
      intro hmem
      obtain ⟨d', he⟩ := hmem
      exact glued_not_inCut h hc (hN l (Nat.lt_of_succ_lt_succ hk')) (he ▸ d'.property)

private theorem cutFace_inner_iff (h : Frontier e) (hc : c ∈ e.holes)
    (d : cutDartSet m.toRootedMap c) :
    m.leftFace (cutFace h hc d).val ∈ m.inside c ↔ m.leftFace d.val ∈ m.inside c := by
  by_cases hd : m.leftFace d.val ∈ m.inside c
  · rw [cutFace_inner _ _ _ hd, leftFace_face]
  · obtain ⟨i, hi⟩ := (cutExteriorEquiv h hc).surjective ⟨d, hd⟩
    have H : (cutExteriorEquiv h hc i).val = d := congrArg Subtype.val hi
    rw [← H, cutFace_exterior]
    exact iff_of_false (cutExteriorEquiv h hc _).property (cutExteriorEquiv h hc _).property

theorem cutRootedMap_face_finite (h : Frontier e) (hc : c ∈ e.holes)
    (d : (cutRootedMap h hc).Dart) :
    {a | (cutRootedMap h hc).face.SameCycle d a}.Finite := by
  let T := cutRootedMap h hc
  by_cases hd : T.leftFace d = T.externalFace
  · apply (Set.finite_range (fun i : Fin c.length => (cutExteriorEquiv h hc i).val)).subset
    intro a ha
    have he : T.leftFace a = T.externalFace := (Quotient.sound ha).symm.trans hd
    obtain ⟨i, hi⟩ := (cutExteriorEquiv h hc).surjective ⟨a, (cutRootedMap_external_iff h hc a).mp he⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  · apply ((m.face_finite d.val).preimage Subtype.val_injective.injOn).subset
    intro a ha
    change T.face.SameCycle d a at ha
    rw [cutRootedMap_face] at ha
    have hin : m.leftFace d.val ∈ m.inside c :=
      not_not.mp ((cutRootedMap_external_iff h hc d).not.mp hd)
    suffices he : m.leftFace a.val = m.leftFace d.val from (Quotient.exact he).symm
    apply sameCycle_induction (P := fun a => m.leftFace a.val = m.leftFace d.val) _ _ ha rfl
    · intro x hx
      rw [cutFace_inner _ _ _ (hx.symm ▸ hin), leftFace_face, hx]
    · intro x hx
      have hy : m.leftFace ((cutFace h hc).symm x).val ∈ m.inside c := by
        apply (cutFace_inner_iff h hc _).mp
        rw [Equiv.apply_symm_apply, hx]
        exact hin
      have he := cutFace_inner h hc ((cutFace h hc).symm x) hy
      rw [Equiv.apply_symm_apply] at he
      rw [← leftFace_face ((cutFace h hc).symm x).val, ← he, hx]

private theorem card_cycle_of_finite_orbit {D : Type*} (p : Equiv.Perm D) (a : D)
    (hf : {d | p.SameCycle a d}.Finite) :
    Nat.card {d // p.SameCycle a d} = minimalPeriod p a := by
  let S : Set D := {d | p.SameCycle a d}
  have hh : p.IsCycleOn S :=
    ⟨p.bijOn (fun _ => Equiv.Perm.sameCycle_apply_right),
      fun _ hx _ hy => (show p.SameCycle a _ from hx).symm.trans hy⟩
  have ha : a ∈ S := Equiv.Perm.SameCycle.refl _ _
  have hpos : 0 < minimalPeriod p a := by
    apply minimalPeriod_pos_of_mem_periodicPts
    have hS : S.Finite := hf
    let J := hS.toFinset
    have hJ : (J : Set D) = S := hS.coe_toFinset
    have hj : p.IsCycleOn J := hJ.symm ▸ hh
    have haj : a ∈ J := Finset.mem_coe.mp (hJ.symm ▸ ha)
    exact ⟨J.card, Finset.card_pos.mpr ⟨a, haj⟩, by
      change p^[J.card] a = a
      rw [p.iterate_eq_pow]
      exact hj.pow_card_apply haj⟩
  let F (i : Fin (minimalPeriod p a)) : S :=
    ⟨(p ^ i.val) a, (Equiv.Perm.SameCycle.refl p a).pow_right⟩
  have hF : Bijective F := by
    constructor
    · intro i j h
      apply Fin.ext
      apply (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp
      simpa only [p.iterate_eq_pow] using congrArg Subtype.val h
    · rintro ⟨x, hx⟩
      obtain ⟨n, hn⟩ := hh.exists_pow_eq' hf ha hx
      refine ⟨⟨n % minimalPeriod p a, Nat.mod_lt _ hpos⟩, Subtype.ext ?_⟩
      change (p ^ (n % minimalPeriod p a)) a = x
      rw [← p.iterate_eq_pow, Function.iterate_mod_minimalPeriod_eq, p.iterate_eq_pow, hn]
  exact (Nat.card_congr (Equiv.ofBijective F hF)).symm.trans (Nat.card_fin _)

/-- General cut-out map with its planar rotation and even face degrees.
Only the ordered boundary length is needed for the new exterior face. -/
noncomputable def cutBMapOfLinks (h : Frontier e) (hc : c ∈ e.holes)
    (hl : Cycle.Chain (FrontierLink e) c) (he : Even c.length) : BMap where
  toRootedMap := cutRootedMap h hc
  planar := (cutRootedMap_isSubmap h hc hl).isPlanar m.planar
  face_finite := cutRootedMap_face_finite h hc
  even_degree d := by
    let T := cutRootedMap h hc
    by_cases hd : T.leftFace d = T.externalFace
    · rw [← card_cycle_of_finite_orbit T.face d (cutRootedMap_face_finite h hc d)]
      let S : Set T.Dart := {a | T.leftFace a = T.externalFace}
      let U : {a : T.Dart // T.face.SameCycle d a} ≃ S :=
        Equiv.subtypeEquivRight fun a => ⟨fun h => (Quotient.sound h).symm.trans hd,
          fun h => (Quotient.exact (h.trans hd.symm)).symm⟩
      rw [Nat.card_congr U]
      change Even T.perimeter
      rwa [cutRootedMap_perimeter h hc]
    · have hinner := not_not.mp ((cutRootedMap_external_iff h hc d).not.mp hd)
      rw [cutRootedMap_inner_period h hc hinner]
      exact m.even_degree d.val

end GrowthFragmentationMartingales.P63
