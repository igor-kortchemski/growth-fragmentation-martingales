/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.Frontier
public import Mathlib.GroupTheory.Perm.Fin
public import PlanarMapsGrowthFragmentations.Peeling.FillingRegion

@[expose] public section

open Function Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles K5Potential
open scoped Classical

namespace GrowthFragmentationMartingales.P63

/-- Darts of a cut-out hole. Each interior dart is retained, and the dart
opposite each ordered side of the hole is used for its new exterior. -/
def cutDartSet (m : RootedMap) (c : List m.Dart) : Set m.Dart :=
  {d | m.leftFace d ∈ m.inside c ∨ m.edge d ∈ c}

variable {m : BMap} {e : WithHoles m.toRootedMap} {c : List m.Dart}

/-- The interiors of the holes avoid the explored faces. -/
class SeparatedHoles (e : WithHoles m.toRootedMap) : Prop where
  disjoint : ∀ (_ : Frontier e) {c : List m.Dart}, c ∈ e.holes →
    Disjoint e.faces (m.toRootedMap.inside c)

instance finite_separatedHoles (e : WithHoles m.toRootedMap) [Finite m.Dart] :
    SeparatedHoles e :=
  ⟨fun h _ hc => h.inside_disjoint_faces hc⟩

theorem cutDartSet_edge [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes) (d : m.Dart) :
    m.edge d ∈ cutDartSet m.toRootedMap c ↔ d ∈ cutDartSet m.toRootedMap c := by
  have hedge {a : m.Dart} (ha : a ∈ cutDartSet m.toRootedMap c) :
      m.edge a ∈ cutDartSet m.toRootedMap c := by
    change m.leftFace (m.edge a) ∈ m.inside c ∨ m.edge (m.edge a) ∈ c
    rw [m.edge_edge]
    by_cases has : m.leftFace (m.edge a) ∈ m.inside c
    · exact Or.inl has
    · right
      rcases ha with ha | ha
      · by_contra hn
        have hne : m.edge a ∉ c := by
          intro hm
          apply disjoint_left.mp (SeparatedHoles.disjoint h hc) _ ha
          change a ∈ e.sides
          simpa only [m.edge_edge] using h.valid.right_side c hc (m.edge a) hm
        exact has (leftFace_edge_mem_inside ha hn hne)
      · by_contra hn
        exact has ⟨m.edge a, ha, by rwa [m.edge_edge], .refl⟩
  exact ⟨fun hd => by simpa only [m.edge_edge] using hedge hd, hedge⟩

/-- The cut-out inherits the edge involution of the ambient map. -/
noncomputable def cutEdge [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes) :
    Equiv.Perm (cutDartSet m.toRootedMap c) :=
  m.edge.subtypePerm (cutDartSet_edge h hc)

theorem cutEdge_val [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes)
    (d : cutDartSet m.toRootedMap c) :
    (cutEdge h hc d).val = m.edge d.val := rfl

/-- On the cut dart type, the exterior sides correspond to the ordered
frontier with their orientation reversed. -/
noncomputable def cutExteriorEquiv [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes) :
    Fin c.length ≃ {d : cutDartSet m.toRootedMap c // m.leftFace d.val ∉ m.inside c} := by
  let F (i : Fin c.length) :
      {d : cutDartSet m.toRootedMap c // m.leftFace d.val ∉ m.inside c} :=
    ⟨⟨m.edge c[i], Or.inr (by rw [m.edge_edge]; exact List.getElem_mem i.isLt)⟩,
      disjoint_left.mp (SeparatedHoles.disjoint h hc)
        (h.valid.right_side c hc c[i] (List.getElem_mem i.isLt))⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro i j hij
    apply List.nodup_iff_injective_getElem.mp ((List.nodup_flatten.mp h.nodup).1 _ hc)
    exact m.edge.injective (congrArg (fun x => x.val.val) hij)
  · intro d
    have hm : m.edge d.val.val ∈ c := d.val.property.resolve_left d.property
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
    refine ⟨⟨i, hi⟩, Subtype.ext (Subtype.ext ?_)⟩
    change m.edge c[i] = d.val.val
    rw [he, m.edge_edge]

theorem cutExteriorEquiv_val [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes)
    (i : Fin c.length) : (cutExteriorEquiv h hc i).val.val = m.edge c[i] := rfl

noncomputable def cutInnerFace (m : RootedMap) (c : List m.Dart) :
    Equiv.Perm {d : cutDartSet m c // m.leftFace d.val ∈ m.inside c} := by
  let S : Set m.Dart := {d | m.leftFace d ∈ m.inside c}
  let E : S ≃ {d : cutDartSet m c // m.leftFace d.val ∈ m.inside c} :=
    ⟨fun d => ⟨⟨d.val, Or.inl d.property⟩, d.property⟩, fun d => ⟨d.val.val, d.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  exact E.permCongr (m.face.subtypePerm (fun d => by
    change m.leftFace (m.face d) ∈ m.inside c ↔ m.leftFace d ∈ m.inside c
    rw [PeelingD2.leftFace_face]))

/-- The new face permutation keeps the inner faces and orders the exterior
darts in reverse frontier order. -/
noncomputable def cutFace [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes) :
    Equiv.Perm (cutDartSet m.toRootedMap c) :=
  (Equiv.sumCompl (fun d : cutDartSet m.toRootedMap c => m.leftFace d.val ∈ m.inside c)).permCongr
    (Equiv.Perm.sumCongr (cutInnerFace m.toRootedMap c)
      ((cutExteriorEquiv h hc).permCongr (finRotate c.length).symm))

theorem cutFace_inner [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes)
    (d : cutDartSet m.toRootedMap c) (hd : m.leftFace d.val ∈ m.inside c) :
    (cutFace h hc d).val = m.face d.val := by
  change (cutFace h hc ((Equiv.sumCompl (fun a : cutDartSet m.toRootedMap c =>
    m.leftFace a.val ∈ m.inside c)) (Sum.inl ⟨d, hd⟩))).val = _
  rw [cutFace, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

theorem cutFace_exterior [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes)
    (i : Fin c.length) :
    cutFace h hc (cutExteriorEquiv h hc i).val =
      (cutExteriorEquiv h hc ((finRotate c.length).symm i)).val := by
  change cutFace h hc ((Equiv.sumCompl _) (Sum.inr (cutExteriorEquiv h hc i))) = _
  rw [cutFace, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  change ((cutExteriorEquiv h hc).permCongr (finRotate c.length).symm
    (cutExteriorEquiv h hc i)).val = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]

private theorem cutFace_inner_pow [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes)
    {d : cutDartSet m.toRootedMap c} (hd : m.leftFace d.val ∈ m.inside c) (n : ℕ) :
    ((cutFace h hc ^ n) d).val = (m.face ^ n) d.val ∧
      m.leftFace ((cutFace h hc ^ n) d).val ∈ m.inside c := by
  induction n with
  | zero => exact ⟨rfl, hd⟩
  | succ n ih =>
    rw [pow_succ', pow_succ' m.face, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      cutFace_inner h hc _ ih.2]
    exact ⟨congrArg m.face ih.1, by simpa only [PeelingD2.leftFace_face] using ih.2⟩

private theorem cutFace_pow_exterior [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes)
    (n : ℕ) (i : Fin c.length) :
    (cutFace h hc ^ n) (cutExteriorEquiv h hc i).val =
      (cutExteriorEquiv h hc (((finRotate c.length).symm ^ n) i)).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, cutFace_exterior]

private theorem finRotate_symm_transitive {n : ℕ} (a b : Fin n) :
    Equiv.Perm.SameCycle (finRotate n)⁻¹ a b := by
  rw [Equiv.Perm.sameCycle_inv]
  by_cases hn : 2 ≤ n
  · have hs (i : Fin n) : (finRotate n) i ≠ i := by
      have hi : i ∈ (finRotate n).support := by rw [support_finRotate_of_le hn]; exact Finset.mem_univ _
      simpa only [Equiv.Perm.mem_support] using hi
    exact (isCycle_finRotate_of_le hn).sameCycle (hs a) (hs b)
  · have h : a = b := by apply Fin.ext; omega
    subst b
    exact .refl _ _

/-- The vertex rotation for the cut follows its inherited edge across, then
the new face permutation. -/
noncomputable def cutVertex [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes) :
    Equiv.Perm (cutDartSet m.toRootedMap c) :=
  (cutEdge h hc).trans (cutFace h hc)

/-- Root the cut on the first boundary dart. -/
noncomputable def cutRoot [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes) :
    cutDartSet m.toRootedMap c :=
  cutEdge h hc (cutExteriorEquiv h hc ⟨0, List.length_pos_iff.mpr (h.valid.nonempty _ hc)⟩).val

theorem cutEdge_involution [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes)
    (d : cutDartSet m.toRootedMap c) :
    cutEdge h hc (cutEdge h hc d) = d :=
  Subtype.ext (m.edge_edge d.val)

/-- The cut dart permutations are connected. Along the exterior face all
frontier edges are reachable, and each interior region path starts at one
of those edges. -/
theorem cut_connected [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes)
    (d : cutDartSet m.toRootedMap c) :
    ∃ p ∈ Subgroup.closure {cutEdge h hc, cutVertex h hc}, p (cutRoot h hc) = d := by
  let G := Subgroup.closure {cutEdge h hc, cutVertex h hc}
  let R (d : cutDartSet m.toRootedMap c) := ∃ p ∈ G, p (cutRoot h hc) = d
  have hedge : cutEdge h hc ∈ G := Subgroup.subset_closure (mem_insert _ _)
  have hver : cutVertex h hc ∈ G := Subgroup.subset_closure (mem_insert_of_mem _ rfl)
  have hface : cutFace h hc ∈ G := by
    have heq : cutVertex h hc * cutEdge h hc = cutFace h hc := by
      apply Equiv.ext
      intro a
      change cutFace h hc (cutEdge h hc (cutEdge h hc a)) = _
      rw [cutEdge_involution]
    rw [← heq]
    exact G.mul_mem hver hedge
  have mul {p : Equiv.Perm (cutDartSet m.toRootedMap c)} (hp : p ∈ G)
      {a : cutDartSet m.toRootedMap c} (ha : R a) : R (p a) := by
    obtain ⟨g, hg, rfl⟩ := ha
    exact ⟨p * g, G.mul_mem hp hg, rfl⟩
  have rext (a : cutDartSet m.toRootedMap c) (ha : m.leftFace a.val ∉ m.inside c) : R a := by
    let i : Fin c.length := ⟨0, List.length_pos_iff.mpr (h.valid.nonempty _ hc)⟩
    obtain ⟨j, hj⟩ := (cutExteriorEquiv h hc).surjective ⟨a, ha⟩
    obtain ⟨n, hn⟩ := (finRotate_symm_transitive i j).exists_nat_pow_eq
    have hr : R (cutRoot h hc) := ⟨1, G.one_mem, rfl⟩
    have HR := mul hedge hr
    change R (cutEdge h hc (cutEdge h hc (cutExteriorEquiv h hc i).val)) at HR
    rw [cutEdge_involution] at HR
    have H := mul (G.pow_mem hface n) HR
    change ((finRotate c.length).symm ^ n) i = j at hn
    rw [cutFace_pow_exterior, hn, hj] at H
    exact H
  have rface (a b : cutDartSet m.toRootedMap c) (ha : m.leftFace a.val ∈ m.inside c)
      (hab : m.leftFace b.val = m.leftFace a.val) (hr : R a) : R b := by
    obtain ⟨n, _, hn⟩ := exists_face_pow hab
    have heq : (cutFace h hc ^ n) a = b :=
      Subtype.ext ((cutFace_inner_pow h hc ha n).1.trans hn)
    exact heq ▸ mul (G.pow_mem hface n) hr
  have rint {f : m.Face} (hf : f ∈ m.inside c) :
      ∀ a : cutDartSet m.toRootedMap c, m.leftFace a.val = f → R a := by
    obtain ⟨b, hb, hbn, hpath⟩ := hf
    have hbi : m.leftFace b ∈ m.inside c := ⟨b, hb, hbn, .refl⟩
    let b' : cutDartSet m.toRootedMap c := ⟨b, Or.inl hbi⟩
    have hb' : m.leftFace (cutEdge h hc b').val ∉ m.inside c :=
      disjoint_left.mp (SeparatedHoles.disjoint h hc) (h.valid.right_side c hc b hb)
    have hR : R b' := by
      simpa only [cutEdge_involution] using mul hedge (rext _ hb')
    induction hpath with
    | refl => exact fun a ha => rface b' a hbi ha hR
    | tail hpath hstep ih =>
      obtain ⟨a, ha, ha', hd, he⟩ := hstep
      have hai : m.leftFace a ∈ m.inside c := ⟨b, hb, hbn, ha ▸ hpath⟩
      let a' : cutDartSet m.toRootedMap c := ⟨a, Or.inl hai⟩
      have har := mul hedge (ih a' ha)
      have hai' : m.leftFace (cutEdge h hc a').val ∈ m.inside c :=
        ⟨b, hb, hbn, ha' ▸ hpath.tail ⟨a, ha, ha', hd, he⟩⟩
      exact fun x hx => rface (cutEdge h hc a') x hai' (hx.trans ha'.symm) har
  by_cases hd : m.leftFace d.val ∈ m.inside c
  · exact rint hd d rfl
  · exact rext d hd

private theorem closed_target {T : RootedMap} {c : List T.Dart} (hc : ∃ v, Walk v c v)
    (i : Fin c.length) : T.target c[i] = T.origin c[finRotate c.length i] := by
  obtain ⟨v, hw⟩ := hc
  have hn : c ≠ [] := List.length_pos_iff.mp (Nat.zero_lt_of_lt i.isLt)
  have heq : c.map T.target = (c.map T.origin).rotate 1 := by
    obtain ⟨d, l, rfl⟩ := List.exists_cons_of_ne_nil hn
    rw [walk_targets hw (by simp), walk_origin_head hw]
    simp
  have hk : i.val < (c.map T.target).length := by simp
  have hh := List.getElem_of_eq heq hk
  simp only [List.getElem_map, List.getElem_rotate, List.length_map] at hh
  have hi : (finRotate c.length i).val = (i.val + 1) % c.length := by
    let : NeZero c.length := i.neZero
    rw [finRotate_apply, Fin.val_add]
    change (i.val + 1 % c.length) % c.length = _
    exact Nat.add_mod_mod _ _ _
  let j : Fin c.length := ⟨(i.val + 1) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  have hj : j = finRotate c.length i := Fin.ext hi.symm
  exact hh.trans (congrArg (fun k : Fin c.length => T.origin c[k]) hj)

/-- Each vertex turn of the cut stays at the same ambient vertex. -/
theorem cutVertex_origin [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes)
    (a : cutDartSet m.toRootedMap c) :
    m.origin (cutVertex h hc a).val = m.origin a.val := by
  let b := cutEdge h hc a
  change m.origin (cutFace h hc b).val = _
  by_cases hb : m.leftFace b.val ∈ m.inside c
  · rw [cutFace_inner h hc b hb]
    exact (K5Potential.origin_vertex (T := m.toRootedMap) (m.edge b.val)).trans
      (congrArg m.origin (m.edge_edge a.val))
  · obtain ⟨i, hi⟩ := (cutExteriorEquiv h hc).surjective ⟨b, hb⟩
    have hbi : (cutExteriorEquiv h hc i).val = b := congrArg Subtype.val hi
    have ha : a.val = c[i] := by
      apply m.edge.injective
      change b.val = _
      rw [← hbi, cutExteriorEquiv_val]
    rw [← hbi, cutFace_exterior, cutExteriorEquiv_val, ha]
    have ht := closed_target (h.closed c hc) ((finRotate c.length).symm i)
    exact ht.trans (congrArg (fun k : Fin c.length => m.origin c[k])
      ((finRotate c.length).apply_symm_apply i))

/-- Vertex cycles of the cut lie in the corresponding ambient vertex
cycles, even if an ambient vertex occurs repeatedly on the boundary. -/
theorem cutVertex_sameCycle [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes)
    {a b : cutDartSet m.toRootedMap c} (hab : (cutVertex h hc).SameCycle a b) :
    m.vertex.SameCycle a.val b.val := by
  have he (d : cutDartSet m.toRootedMap c) :
      m.vertex.SameCycle d.val (cutVertex h hc d).val :=
    (Quotient.exact (cutVertex_origin h hc d)).symm
  exact sameCycle_induction
    (P := fun d : cutDartSet m.toRootedMap c => m.vertex.SameCycle a.val d.val)
    (fun d hd => hd.trans (he d))
    (fun d hd => hd.trans (by simpa only [Equiv.apply_symm_apply] using (he ((cutVertex h hc).symm d)).symm))
    hab (.refl _ _)

/-- The rooted rotation system of a cut-out hole. -/
noncomputable abbrev cutRootedMap [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes) : RootedMap where
  Dart := cutDartSet m.toRootedMap c
  edge := cutEdge h hc
  vertex := cutVertex h hc
  root := cutRoot h hc
  edge_edge := cutEdge_involution h hc
  edge_ne d hd := m.edge_ne d.val (congrArg Subtype.val hd)
  connected := cut_connected h hc
  locallyFinite d :=
    ((m.locallyFinite d.val).preimage Subtype.val_injective.injOn).subset
      (fun _ ha => cutVertex_sameCycle h hc ha)

theorem cutRootedMap_face [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes) :
    (cutRootedMap h hc).face = cutFace h hc := by
  apply Equiv.ext
  intro a
  exact congrArg (cutFace h hc) (cutEdge_involution h hc a)

/-- The cut's root face consists exactly of the reversals of the boundary darts. -/
theorem cutRootedMap_external_iff [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes)
    (d : cutDartSet m.toRootedMap c) :
    (cutRootedMap h hc).leftFace d = (cutRootedMap h hc).externalFace ↔
      m.leftFace d.val ∉ m.inside c := by
  let i : Fin c.length := ⟨0, List.length_pos_iff.mpr (h.valid.nonempty _ hc)⟩
  let a := (cutExteriorEquiv h hc i).val
  have ha : (cutRootedMap h hc).edge (cutRootedMap h hc).root = a :=
    cutEdge_involution h hc a
  change (cutRootedMap h hc).leftFace d =
    (cutRootedMap h hc).leftFace ((cutRootedMap h hc).edge (cutRootedMap h hc).root) ↔ _
  rw [ha]
  constructor
  · intro hd
    have H : (cutRootedMap h hc).face.SameCycle a d := (Quotient.exact hd).symm
    rw [cutRootedMap_face] at H
    have hr (d : cutDartSet m.toRootedMap c) (hd : m.leftFace d.val ∉ m.inside c) :
        m.leftFace (cutFace h hc d).val ∉ m.inside c := by
      obtain ⟨j, hj⟩ := (cutExteriorEquiv h hc).surjective ⟨d, hd⟩
      have hd' : (cutExteriorEquiv h hc j).val = d := congrArg Subtype.val hj
      rw [← hd', cutFace_exterior]
      exact (cutExteriorEquiv h hc _).property
    apply sameCycle_induction (P := fun d => m.leftFace d.val ∉ m.inside c) hr _ H
      (cutExteriorEquiv h hc i).property
    intro x hx hin
    apply hx
    have hh := cutFace_inner h hc ((cutFace h hc).symm x) hin
    rw [Equiv.apply_symm_apply] at hh
    rw [hh, PeelingD2.leftFace_face]
    exact hin
  · intro hd
    obtain ⟨j, hj⟩ := (cutExteriorEquiv h hc).surjective ⟨d, hd⟩
    obtain ⟨n, hn⟩ := (finRotate_symm_transitive i j).exists_nat_pow_eq
    change ((finRotate c.length).symm ^ n) i = j at hn
    apply Quotient.sound
    apply Equiv.Perm.SameCycle.symm
    rw [cutRootedMap_face]
    refine ⟨n, ?_⟩
    rw [zpow_natCast, cutFace_pow_exterior, hn, hj]

/-- The perimeter of the cut-out map is the length of the frontier. -/
theorem cutRootedMap_perimeter [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes) :
    (cutRootedMap h hc).perimeter = c.length := by
  change Nat.card {d : cutDartSet m.toRootedMap c //
    (cutRootedMap h hc).leftFace d = (cutRootedMap h hc).externalFace} = _
  rw [Nat.card_congr (Equiv.subtypeEquivRight (cutRootedMap_external_iff h hc)),
    Nat.card_congr (cutExteriorEquiv h hc).symm, Nat.card_fin]

theorem cutRootedMap_contour [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes)
    (k : ℕ) (hk : k < c.length) :
    (cutRootedMap h hc).edge (contour (cutRootedMap h hc) k) =
      (cutExteriorEquiv h hc ⟨k, hk⟩).val := by
  induction k with
  | zero => exact cutEdge_involution h hc _
  | succ k ih =>
    let u := cutRootedMap h hc
    apply u.face.injective
    rw [face_edge_contour, ih (Nat.lt_of_succ_lt hk), cutRootedMap_face, cutFace_exterior]
    apply congrArg (fun i => (cutExteriorEquiv h hc i).val)
    apply (finRotate c.length).injective
    rw [Equiv.apply_symm_apply, finRotate_apply]
    apply Fin.ext
    simp [Fin.val_add, Nat.mod_eq_of_lt hk]

/-- The boundary of the cut-out map follows the stored frontier order. -/
theorem cutRootedMap_boundary [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes) :
    (cutRootedMap h hc).boundary.map Subtype.val = c := by
  apply List.ext_getElem
  · rw [List.length_map, length_boundary, cutRootedMap_perimeter]
  · intro k hk hk'
    rw [List.getElem_map, getElem_boundary, ← (cutRootedMap h hc).edge_edge (contour _ k),
      cutRootedMap_contour h hc k hk']
    change m.edge ((cutExteriorEquiv h hc ⟨k, hk'⟩).val.val) = c[k]
    rw [cutExteriorEquiv_val, m.edge_edge]
    rfl

/-- The cut-out rooted map fills the original hole through the inclusion of
its retained darts. -/
theorem cutRootedMap_isFilling [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes) :
    IsFilling c (cutRootedMap h hc) := by
  refine ⟨Subtype.val, cutRootedMap_boundary h hc, ⟨?_, Subtype.val_injective.injOn, ?_⟩,
    Subtype.val_injective.injOn, ?_, fun _ _ _ => rfl⟩
  · intro d hd
    exact not_not.mp ((cutRootedMap_external_iff h hc d).not.mp hd)
  · intro d hd
    let a : cutDartSet m.toRootedMap c := ⟨d, Or.inl hd⟩
    exact ⟨a, (cutRootedMap_external_iff h hc a).not.mpr (not_not_intro hd), rfl⟩
  · intro d hd
    rw [cutRootedMap_face]
    exact cutFace_inner h hc d (not_not.mp ((cutRootedMap_external_iff h hc d).not.mp hd))

/-- Cutting preserves the period of every inner face. -/
theorem cutRootedMap_inner_period [SeparatedHoles e] (h : Frontier e) (hc : c ∈ e.holes)
    {d : cutDartSet m.toRootedMap c} (hd : m.leftFace d.val ∈ m.inside c) :
    minimalPeriod (cutRootedMap h hc).face d = minimalPeriod m.face d.val := by
  rw [cutRootedMap_face]
  have hperiod (n : ℕ) :
      IsPeriodicPt (cutFace h hc) n d ↔ IsPeriodicPt m.face n d.val := by
    change (cutFace h hc)^[n] d = d ↔ m.face^[n] d.val = d.val
    rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, ← (cutFace_inner_pow h hc hd n).1]
    exact ⟨congrArg Subtype.val, Subtype.ext⟩
  exact Nat.dvd_antisymm ((hperiod _).mpr (isPeriodicPt_minimalPeriod m.face d.val)).minimalPeriod_dvd
    ((hperiod _).mp (isPeriodicPt_minimalPeriod (cutFace h hc) d)).minimalPeriod_dvd

end GrowthFragmentationMartingales.P63
