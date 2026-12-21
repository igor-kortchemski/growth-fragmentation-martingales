/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.OrientedPath
public import PlanarMapsGrowthFragmentations.Counting.RootStepClose

public section

open Set Function Equiv.Perm PlanarMapsGrowthFragmentations
open GrowthFragmentationMartingales.P63 WithHoles PeelingD2
open PlanarMapsGrowthFragmentations.RootStep
open PercolationLooptrees.Peeling
open scoped Classical

namespace GrowthFragmentationMartingales.T68

set_option backward.isDefEq.respectTransparency false

def carrierAt (m : BMap) (d : m.Dart) : AMap m.Dart :=
  ⟨m.edge, m.vertex, m.edge d⟩

private theorem carrierAt_valid (m : BMap) [Finite m.Dart] (d : m.Dart) :
    (carrierAt m d).Valid := by
  refine ⟨m.edge_edge, m.edge_ne, carrier_connected m.toRootedMap, ?_⟩
  have H := (Counting.finitePlanar_of_isPlanar m.planar).2
  change 2 * (Nat.card m.Vertex + Nat.card m.Face) = Nat.card m.Dart + 4
  rw [PlanarMapsGrowthFragmentations.PeelingD2.card_dart m.toRootedMap, H]
  omega

private theorem single_valid : singleCarrier.Valid := by
  let : Finite singleEdge.Dart := inferInstanceAs (Finite Bool)
  exact carrier_valid singleEdge

private theorem single_face_cycle (a b : Bool) : singleCarrier.face.SameCycle a b :=
  bool_sameCycle _ _

/-- Pinch a single edge into the face at the chosen corner and restore the
original root. The new edge is a pendant edge in that face. -/
@[expose] noncomputable def graftCarrier (m : BMap) (d : m.Dart) : AMap (m.Dart ⊕ Bool) :=
  { glue (carrierAt m d) singleCarrier with root := .inl m.root }

theorem graft_valid (m : BMap) [Finite m.Dart] (d : m.Dart) :
    (graftCarrier m d).Valid := by
  let : Fintype m.Dart := Fintype.ofFinite _
  exact glue_valid _ _ (carrierAt_valid m d) single_valid

/-- The finite rooted rotation system after grafting a pendant edge. -/
@[expose] noncomputable def graftMap (m : BMap) [Finite m.Dart] (d : m.Dart) : RootedMap :=
  realizeMap (graftCarrier m d) (graft_valid m d)

theorem graftMap_planar (m : BMap) [Finite m.Dart] (d : m.Dart) : (graftMap m d).IsPlanar := by
  let T := graftMap m d
  let : Finite T.Dart := inferInstanceAs (Finite (m.Dart ⊕ Bool))
  intro r
  refine ⟨T, ⟨inferInstance, ?_⟩, Counting.agreeUpTo_self T r⟩
  have hg := (graft_valid m d).2.2.2
  change 2 * (Nat.card T.Vertex + Nat.card T.Face) = Nat.card T.Dart + 4 at hg
  rw [PeelingD2.card_dart T] at hg
  omega

/-- Grafting inserts the two pendant darts immediately before the chosen
dart in the rotation of its left face. -/
theorem graftMap_face (m : BMap) [Finite m.Dart] (d : m.Dart) :
    (graftMap m d).face =
      Equiv.swap (.inl d) (.inr true) * Equiv.sumCongr m.face singleCarrier.face := by
  change (glue (carrierAt m d) singleCarrier).face = _
  rw [glue_face, glueG2_def]
  have hl : (carrierAt m d).t2 = d := m.edge_edge d
  rw [hl]
  rfl

private theorem graftMap_old_sameCycle (m : BMap) [Finite m.Dart] (d a b : m.Dart) :
    (graftMap m d).face.SameCycle (.inl a) (.inl b) ↔ m.face.SameCycle a b := by
  let : Fintype m.Dart := Fintype.ofFinite _
  have hh : ¬ Equiv.Perm.SameCycle (Equiv.sumCongr m.face singleCarrier.face) (.inl d) (.inr true) := by
    simp [sumCongr_sameCycle_inl]
  rw [graftMap_face, merge_sameCycle hh]
  have H (t : m.Dart) :
      Equiv.Perm.SameCycle (Equiv.sumCongr m.face singleCarrier.face)
        (Sum.inl d) (Sum.inl t) ↔ m.face.SameCycle d t := by
    rw [sumCongr_sameCycle_inl]
    simp
  rw [H, H]
  simp only [sumCongr_sameCycle_inl, sumCongr_sameCycle_inr, Sum.inl.injEq, Sum.inl_ne_inr,
    false_and, exists_false, or_false]
  constructor
  · intro h
    rcases h with ⟨x, rfl, hx⟩ | ⟨ha, hb⟩
    · exact hx
    · exact ha.symm.trans hb
  · intro h
    exact Or.inl ⟨b, rfl, h⟩

private theorem graftMap_new_sameCycle (m : BMap) [Finite m.Dart] (d a : m.Dart) (x : Bool) :
    (graftMap m d).face.SameCycle (.inl a) (.inr x) ↔ m.face.SameCycle d a := by
  let : Fintype m.Dart := Fintype.ofFinite _
  have hh : ¬ Equiv.Perm.SameCycle (Equiv.sumCongr m.face singleCarrier.face) (.inl d) (.inr true) := by
    simp [sumCongr_sameCycle_inl]
  rw [graftMap_face, merge_sameCycle hh]
  simp [sumCongr_sameCycle_inl, sumCongr_sameCycle_inr, single_face_cycle]

private theorem graftMap_new_sameCycle_new (m : BMap) [Finite m.Dart] (d : m.Dart) (x y : Bool) :
    (graftMap m d).face.SameCycle (.inr x) (.inr y) := by
  let : Fintype m.Dart := Fintype.ofFinite _
  have hh : ¬ Equiv.Perm.SameCycle (Equiv.sumCongr m.face singleCarrier.face) (.inl d) (.inr true) := by
    simp [sumCongr_sameCycle_inl]
  rw [graftMap_face, merge_sameCycle hh]
  exact Or.inl ((sumCongr_sameCycle_inr _ _ _ _).mpr ⟨_, rfl, single_face_cycle x y⟩)

private theorem graft_old_face_size (m : BMap) [Finite m.Dart] (d a : m.Dart) :
    Nat.card {x | (graftMap m d).face.SameCycle (.inl a) x} =
      Nat.card {x | m.face.SameCycle a x} + if m.face.SameCycle d a then 2 else 0 := by
  let R := graftMap m d
  let S : Set m.Dart := {x | m.face.SameCycle a x}
  let T : Set Bool := {x | m.face.SameCycle d a}
  have he : {x | R.face.SameCycle (.inl a) x} = Sum.inl '' S ∪ Sum.inr '' T := by
    ext x
    cases x with
    | inl x =>
      rw [Set.mem_ofPred_eq, graftMap_old_sameCycle m d a x, Set.mem_union, Set.mem_image, Set.mem_image]
      constructor
      · intro hx
        exact Or.inl ⟨x, hx, rfl⟩
      · rintro (⟨y, hy, he⟩ | ⟨y, hy, he⟩)
        · exact Sum.inl.inj he ▸ hy
        · cases he
    | inr x => simpa [R, S, T, Set.mem_image, Set.mem_union, Set.mem_ofPred_eq, Sum.inl.injEq, Sum.inr.injEq]
        using graftMap_new_sameCycle m d a x

  have hd : Disjoint (Sum.inl '' S : Set (m.Dart ⊕ Bool)) (Sum.inr '' T) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
    cases h
  rw [Nat.card_coe_set_eq, he]
  change ((Sum.inl '' S : Set (m.Dart ⊕ Bool)) ∪ Sum.inr '' T).ncard = _
  rw [ncard_union_eq hd, ncard_image_of_injective _ Sum.inl_injective,
    ncard_image_of_injective _ Sum.inr_injective, ← Nat.card_coe_set_eq S]
  by_cases hh : m.face.SameCycle d a <;> simp [S, T, hh]

private theorem face_period_eq_cycle_card {m : RootedMap} [Finite m.Dart] (d : m.Dart) :
    Function.minimalPeriod m.face d = Nat.card {a | m.face.SameCycle d a} := by
  let p := Function.minimalPeriod m.face d
  let f (i : Fin p) : {a | m.face.SameCycle d a} :=
    ⟨(m.face ^ (i : ℕ)) d, Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _)⟩
  have hi : Injective f := by
    intro i j h
    apply Fin.ext
    apply Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt
    simpa only [f, Equiv.Perm.coe_pow] using congrArg Subtype.val h
  have hs : Surjective f := by
    intro a
    obtain ⟨n, hn⟩ := a.property.exists_nat_pow_eq
    have hpos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts
      (by rw [Function.injective_iff_periodicPts_eq_univ.mp m.face.injective]; exact Set.mem_univ _)
    refine ⟨⟨n % p, Nat.mod_lt _ hpos⟩, Subtype.ext ?_⟩
    change (m.face ^ (n % p)) d = a.val
    rw [Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq]
    exact hn

  exact (Nat.card_fin p).symm.trans (Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩))

theorem graftMap_old_period (m : BMap) [Finite m.Dart] (d a : m.Dart) :
    Function.minimalPeriod (graftMap m d).face (.inl a) =
      Function.minimalPeriod m.face a + if m.face.SameCycle d a then 2 else 0 := by
  let : Finite (graftMap m d).Dart := inferInstanceAs (Finite (m.Dart ⊕ Bool))
  rw [face_period_eq_cycle_card, face_period_eq_cycle_card, graft_old_face_size]

theorem graftMap_even (m : BMap) [Finite m.Dart] (d : m.Dart) (a : (graftMap m d).Dart) :
    Even (Function.minimalPeriod (graftMap m d).face a) := by
  cases a with
  | inl a =>
    rw [graftMap_old_period]
    split_ifs
    · exact (m.even_degree a).add (by decide)
    · simpa only [add_zero] using m.even_degree a
  | inr a =>
    have H := (graftMap_new_sameCycle m d d a).mpr (.refl _ _)
    let : Finite (graftMap m d).Dart := inferInstanceAs (Finite (m.Dart ⊕ Bool))
    have hEq : Function.minimalPeriod (graftMap m d).face (.inr a) =
        Function.minimalPeriod (graftMap m d).face (.inl d) := by
      rw [face_period_eq_cycle_card (m := graftMap m d) (.inr a),
        face_period_eq_cycle_card (m := graftMap m d) (.inl d)]
      exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => ⟨H.trans, H.symm.trans⟩))
    rw [hEq, graftMap_old_period, ite_eq_left (Equiv.Perm.SameCycle.refl _ _)]
    exact (m.even_degree d).add (by decide)

/-- Graft a pendant edge in a chosen face of a finite bipartite map. -/
@[expose] noncomputable def graftBMap (m : BMap) [Finite m.Dart] (d : m.Dart) : BMap where
  toRootedMap := graftMap m d
  planar := graftMap_planar m d
  face_finite _ := @Set.toFinite (m.Dart ⊕ Bool) _ _
  even_degree := graftMap_even m d

theorem graftBMap_perimeter (m : BMap) [Finite m.Dart] (d : m.Dart) :
    (graftBMap m d).perimeter = m.perimeter +
      if m.leftFace d = m.externalFace then 2 else 0 := by
  change (graftBMap m d).faceDeg ((graftBMap m d).leftFace (.inl (m.edge m.root))) =
      m.faceDeg (m.leftFace (m.edge m.root)) + _
  rw [faceDeg_eq_period, faceDeg_eq_period]
  change Function.minimalPeriod (graftMap m d).face (.inl (m.edge m.root)) = _
  rw [graftMap_old_period]
  have H : m.face.SameCycle d (m.edge m.root) ↔ m.leftFace d = m.externalFace := by
    exact ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩
  by_cases h : m.leftFace d = m.externalFace <;> simp [H, h]

theorem graftMap_step_old (m : BMap) [Finite m.Dart] (d a : m.Dart) (hn : m.face a ≠ d) :
    (graftMap m d).face (.inl a) = .inl (m.face a) := by
  rw [graftMap_face, Equiv.Perm.mul_apply]
  change Equiv.swap (Sum.inl d) (Sum.inr true) (Sum.inl (m.face a)) = _
  exact Equiv.swap_apply_of_ne_of_ne (by exact fun h => hn (Sum.inl.inj h)) (by simp)

theorem graftMap_enter_leaf (m : BMap) [Finite m.Dart] (d a : m.Dart) (he : m.face a = d) :
    (graftMap m d).face (.inl a) = .inr true := by
  rw [graftMap_face, Equiv.Perm.mul_apply]
  change Equiv.swap (Sum.inl d) (Sum.inr true) (Sum.inl (m.face a)) = _
  rw [he, Equiv.swap_apply_left]

theorem graftMap_leaf_steps (m : BMap) [Finite m.Dart] (d : m.Dart) :
    (graftMap m d).face (.inr true) = .inr false ∧ (graftMap m d).face (.inr false) = .inl d := by
  rw [graftMap_face]
  constructor
  · change Equiv.swap (Sum.inl d) (Sum.inr true) (Sum.inr false) = _
    exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  · change Equiv.swap (Sum.inl d) (Sum.inr true) (Sum.inr true) = _
    exact Equiv.swap_apply_right _ _

private theorem graft_iterate_avoid (m : BMap) [Finite m.Dart] (d x : m.Dart) (n : ℕ)
    (h : ∀ i, 0 < i → i ≤ n → m.face^[i] x ≠ d) :
    (graftMap m d).face^[n] (.inl x) = .inl (m.face^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (fun i hi hn => h i hi (Nat.le_succ_of_le hn))]
    have H := h (n + 1) (Nat.succ_pos _) le_rfl
    rw [Function.iterate_succ_apply'] at H
    rw [graftMap_step_old _ _ _ H, Function.iterate_succ_apply']

/-- A one-faced disk with the root edge separating two prescribed lengths.
The root is hit at distance `2b + 1` from its opposite in the positive
face rotation, so the clockwise front and back arcs have lengths `2a` and
`2b` in the boundary orientation. -/
theorem exists_tree_disk (a b : ℕ) :
    ∃ m : BMap, Finite m.Dart ∧ m.perimeter = 2 * (a + b + 1) ∧
      (∀ d, m.leftFace d = m.externalFace) ∧
      m.face^[2 * b + 1] (m.edge m.root) = m.root := by
  let leaf : BMap :=
    { toRootedMap := singleEdge.toRootedMap
      planar := singleEdge.planar
      face_finite _ := @Set.toFinite Bool _ _
      even_degree := fun d => by
        let : Finite singleEdge.Dart := inferInstanceAs (Finite Bool)
        rw [face_period_eq_cycle_card]
        have hs : {x : singleEdge.Dart | singleEdge.face.SameCycle d x} = Set.univ := by
          ext x
          exact iff_of_true (single_face_cycle _ _) (Set.mem_univ _)
        rw [hs, Nat.card_coe_set_eq, Set.ncard_univ]
        change Even (Nat.card Bool)
        simp }
  let graft (m : BMap) [Finite m.Dart] (d : m.Dart) := graftBMap m d
  have H (a b : ℕ) (m : BMap) [Finite m.Dart] (hp : m.perimeter = 2 * (a + b + 1))
      (hs : ∀ d, m.leftFace d = m.externalFace) (hroot : m.face^[2 * b + 1] (m.edge m.root) = m.root)
      (g : Bool) :
      ∃ u : BMap, Finite u.Dart ∧
        u.perimeter = 2 * (a + b + 1 + 1) ∧
        (∀ d, u.leftFace d = u.externalFace) ∧
        u.face^[2 * b + 1 + (if g then 2 else 0)] (u.edge u.root) = u.root := by
    let x := m.edge m.root
    let y := m.root
    let d := if g then y else x
    let u := graft m d
    have hu : Finite u.Dart := inferInstanceAs (Finite (m.Dart ⊕ Bool))
    have hj : u.perimeter = 2 * (a + b + 1 + 1) := by
      change (graftBMap m d).perimeter = _
      rw [graftBMap_perimeter, ite_eq_left (hs d), hp]
      omega
    have hs' (z : u.Dart) : u.leftFace z = u.externalFace := by
      have hh (t : m.Dart) : m.face.SameCycle x t := (Quotient.exact (hs t)).symm
      change (graftBMap m d).leftFace z = (graftBMap m d).leftFace (.inl x)
      apply Quotient.sound
      symm
      cases z with
      | inl t => exact (graftMap_old_sameCycle m d x t).mpr (hh t)
      | inr t => exact (graftMap_new_sameCycle m d x t).mpr (hh d).symm
    refine ⟨u, hu, hj, hs', ?_⟩
    change (graftMap m d).face^[2 * b + 1 + (if g then 2 else 0)] (.inl x) = .inl y
    have hp' : Function.minimalPeriod m.face x = m.perimeter := (faceDeg_eq_period m x).symm
    have hi : 2 * b + 1 < Function.minimalPeriod m.face x := by rw [hp', hp]; omega
    cases g with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      have havoid (i : ℕ) (hi₀ : 0 < i) (hi₁ : i ≤ 2 * b + 1) : m.face^[i] x ≠ x := by
        intro he
        have hidx := Function.iterate_injOn_Iio_minimalPeriod (hi₁.trans_lt hi)
          (show 0 < Function.minimalPeriod m.face x by omega) (by simpa using he)
        omega
      exact (graft_iterate_avoid m x x _ havoid).trans (congrArg Sum.inl hroot)
    | true =>
      simp only [ite_true]
      have havoid (i : ℕ) (_hi₀ : 0 < i) (hi₁ : i ≤ 2 * b) : m.face^[i] x ≠ y := by
        intro he
        have hidx := Function.iterate_injOn_Iio_minimalPeriod (by omega : i < Function.minimalPeriod m.face x)
          hi (he.trans hroot.symm)
        omega
      have hl := graft_iterate_avoid m y x (2 * b) havoid
      have he : m.face (m.face^[2 * b] x) = y := by
        simpa only [Function.iterate_succ_apply'] using hroot
      change (graftMap m y).face^[2 * b + 1 + 2] (.inl x) = .inl y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        hl, graftMap_enter_leaf m y _ he, (graftMap_leaf_steps m y).1, (graftMap_leaf_steps m y).2]
  induction a with
  | zero =>
    induction b with
    | zero =>
      have hleaf : Finite leaf.Dart := inferInstanceAs (Finite Bool)
      refine ⟨leaf, hleaf, singleEdge_perimeter, ?_, ?_⟩
      · intro d
        apply Quotient.sound
        exact single_face_cycle _ _
      · rfl
    | succ b ih =>
      obtain ⟨m, hm, hp, hs, hr⟩ := ih
      let : Finite m.Dart := hm
      obtain ⟨u, hu, he, ht, hroot⟩ := H 0 b m hp hs hr true
      exact ⟨u, hu, by omega, ht, by simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hroot⟩
  | succ a ih =>
    obtain ⟨m, hm, hp, hs, hr⟩ := ih
    let : Finite m.Dart := hm
    obtain ⟨u, hu, he, ht, hroot⟩ := H a b m hp hs hr false
    exact ⟨u, hu, by omega, ht, by simpa using hroot⟩

private theorem face_iterate_edge_contour (m : BMap) (i : ℕ) :
    m.face^[i] (m.edge (contour m.toRootedMap i)) = m.edge m.root := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, face_edge_contour, ih]

/-- A finite disk template for every ordered gluing, including an empty
discarded or retained daughter. -/
theorem exists_root_gluing_disk (a b : ℕ) :
    ∃ m : BMap, Finite m.Dart ∧ m.perimeter = 2 * (a + b + 1) ∧
      m.edge m.root ∈ after m.root m.boundary ∧
      (gluingFront m.root m.boundary).length = 2 * a ∧
      (gluingBack m.root m.boundary).length = 2 * b := by
  obtain ⟨m, hm, hp, hs, hface⟩ := exists_tree_disk a b
  let : Finite m.Dart := hm
  let k := 2 * a + 1
  have hk : k < m.boundary.length := by rw [length_boundary, hp]; dsimp [k]; omega
  have H : m.face^[k] m.root = m.edge m.root := by
    have H := Function.iterate_minimalPeriod (f := m.face) (x := m.edge m.root)
    rw [← faceDeg_eq_period m (m.edge m.root)] at H
    change m.face^[m.perimeter] (m.edge m.root) = _ at H
    rw [hp, show 2 * (a + b + 1) = k + (2 * b + 1) by dsimp [k]; omega,
      Function.iterate_add_apply, hface] at H
    exact H
  have he : m.boundary[k] = m.edge m.root := by
    rw [getElem_boundary]
    have Hv := (m.face.injective.iterate k) (H.trans (face_iterate_edge_contour m k).symm)
    exact m.edge.injective (Hv.symm.trans (m.edge_edge m.root).symm)
  have hroot : m.boundary[0] = m.root := by rw [getElem_boundary]; rfl
  have h0 := (boundary_nodup (perimeter_pos m)).idxOf_getElem 0
    (by simpa only [length_boundary] using perimeter_pos m)
  have hk' := (boundary_nodup (perimeter_pos m)).idxOf_getElem k hk
  rw [hroot] at h0
  rw [he] at hk'
  have hrootMem : m.root ∈ m.boundary := (boundary_mem (perimeter_pos m) _).mpr rfl
  have hr := cons_after hrootMem
  rw [h0, List.rotate_zero] at hr
  have hop : m.edge m.root ∈ after m.root m.boundary := by
    have HH : m.edge m.root ∈ m.boundary := he ▸ List.getElem_mem hk
    rw [← hr] at HH
    exact (List.mem_cons.mp HH).resolve_left (m.edge_ne _)
  have hsplit : after m.root m.boundary =
      gluingFront m.root m.boundary ++ m.edge m.root :: gluingBack m.root m.boundary :=
    split_arc_at hop
  have hix : m.boundary.idxOf (m.edge m.root) = (gluingFront m.root m.boundary).length + 1 := by
    conv_lhs => rw [← hr, hsplit]
    rw [List.idxOf_cons_ne _ (m.edge_ne _).symm]
    have hn : m.edge m.root ∉ gluingFront m.root m.boundary := by
      intro hh
      have hh' := List.mem_takeWhile_imp hh
      simp at hh'
    rw [List.idxOf_append_of_notMem hn, List.idxOf_cons_self, add_zero]
  have hlen := congrArg List.length hr
  have hl := congrArg List.length hsplit
  simp only [List.length_cons, length_boundary] at hlen
  simp only [List.length_append, List.length_cons] at hl
  exact ⟨m, hm, hp, hop, by dsimp [k] at hk'; omega, by dsimp [k] at hk'; omega⟩

private def flipBool : Equiv.Perm Bool := Equiv.swap true false

private def twoFaceCarrier : AMap (Bool × Bool) :=
  ⟨Equiv.prodCongr flipBool (1 : Equiv.Perm Bool),
    Equiv.prodCongr (1 : Equiv.Perm Bool) flipBool, (false, false)⟩

private theorem card_orbits_of_involution {D : Type*} [Finite D] (σ : Equiv.Perm D)
    (h₂ : ∀ a, σ (σ a) = a) (hn : ∀ a, σ a ≠ a) :
    Nat.card D = 2 * Nat.card (BGW.RandomMaps.OrbitClass σ) := by
  let V := BGW.RandomMaps.OrbitClass σ
  let π (a : D) : V := Quotient.mk _ a
  let : Finite V := inferInstanceAs (Finite (Quotient _))
  let : Fintype V := Fintype.ofFinite _
  have hcard (z : V) : Nat.card {a // π a = z} = 2 := by
    refine Quotient.inductionOn z fun a => ?_
    have hset : {b | π b = π a} = {a, σ a} := by
      ext b
      constructor
      · intro hb
        obtain ⟨n, hn⟩ := (show σ.SameCycle a b from (Quotient.exact hb).symm).exists_nat_pow_eq
        have hP : Function.IsPeriodicPt σ 2 a := h₂ a
        have H := hP.iterate_mod_apply n
        have hlt : n % 2 < 2 := Nat.mod_lt _ (by decide)
        have hn' : σ^[n] a = b := hn
        rw [hn'] at H
        change b = a ∨ b = σ a
        rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hz | ho
        · exact Or.inl (by simpa only [hz, Function.iterate_zero, id_eq] using H.symm)
        · exact Or.inr (by simpa only [ho, Function.iterate_one] using H.symm)
      · intro hb
        rcases Set.mem_insert_iff.mp hb with rfl | hb
        · rfl
        · subst b
          exact Quotient.sound (Equiv.Perm.sameCycle_apply_right.mpr (.refl _ _)).symm
    rw [show {a' : D // π a' = π a} = ↑{b | π b = π a} from rfl, Nat.card_coe_set_eq, hset]
    exact Set.ncard_pair (hn a).symm
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π), Nat.card_sigma]
  simp only [hcard, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [Nat.mul_comm, ← Nat.card_eq_fintype_card]
  rfl

private theorem twoFace_valid : twoFaceCarrier.Valid := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    rcases a with ⟨a, b⟩
    cases a <;> cases b <;> rfl
  · intro a h
    rcases a with ⟨a, b⟩
    cases a <;> cases b <;> cases h
  · apply (rc_iff _ _).mpr
    intro P hP a ha b
    have H : b = a ∨ b = twoFaceCarrier.edge a ∨ b = twoFaceCarrier.vertex a ∨
        b = twoFaceCarrier.edge (twoFaceCarrier.vertex a) := by
      obtain ⟨a, x⟩ := a
      obtain ⟨b, y⟩ := b
      cases a <;> cases x <;> cases b <;> cases y <;> decide
    rcases H with rfl | rfl | rfl | rfl
    · exact ha
    · exact (hP _ ha).1
    · exact (hP _ ha).2
    · exact (hP _ (hP _ ha).2).1
  · have hv := card_orbits_of_involution twoFaceCarrier.vertex
      (by rintro ⟨a,b⟩; cases a <;> cases b <;> rfl)
      (by rintro ⟨a,b⟩ h; cases a <;> cases b <;> cases h)
    have hf := card_orbits_of_involution twoFaceCarrier.face
      (by rintro ⟨a,b⟩; cases a <;> cases b <;> rfl)
      (by rintro ⟨a,b⟩ h; cases a <;> cases b <;> cases h)
    change 2 * (Nat.card (BGW.RandomMaps.OrbitClass twoFaceCarrier.vertex) +
      Nat.card (BGW.RandomMaps.OrbitClass twoFaceCarrier.face)) = Nat.card (Bool × Bool) + 4
    rw [Nat.card_prod] at hv hf ⊢
    simp only [Nat.card_eq_fintype_card, Fintype.card_bool] at hv hf ⊢
    omega

private def twoFaceMap : RootedMap := realizeMap twoFaceCarrier twoFace_valid

private theorem twoFace_period (d : twoFaceMap.Dart) : Function.minimalPeriod twoFaceMap.face d = 2 := by
  have hp : Function.IsPeriodicPt twoFaceMap.face 2 d := by
    obtain ⟨a,b⟩ := d
    cases a <;> cases b <;> rfl
  have hn : twoFaceMap.face d ≠ d := by
    obtain ⟨a,b⟩ := d
    intro he
    cases a <;> cases b <;> cases he
  have hdiv := hp.minimalPeriod_dvd
  have hpos := hp.minimalPeriod_pos (by decide)
  have hne : Function.minimalPeriod twoFaceMap.face d ≠ 1 := fun H => hn
    (by simpa only [H, Function.iterate_one] using
      (Function.iterate_minimalPeriod (f := twoFaceMap.face) (x := d)))
  have hle : Function.minimalPeriod twoFaceMap.face d ≤ 2 := Nat.le_of_dvd (by decide) hdiv
  omega

private def twoFaceDisk : BMap where
  toRootedMap := twoFaceMap
  planar r := by
    let : Finite twoFaceMap.Dart := inferInstanceAs (Finite (Bool × Bool))
    refine ⟨twoFaceMap, ⟨inferInstance, ?_⟩, Counting.agreeUpTo_self _ _⟩
    have H := twoFace_valid.2.2.2
    change 2 * (Nat.card twoFaceMap.Vertex + Nat.card twoFaceMap.Face) =
      Nat.card twoFaceMap.Dart + 4 at H
    rw [PeelingD2.card_dart] at H
    omega
  face_finite _ := @Set.toFinite (Bool × Bool) _ _
  even_degree d := by rw [twoFace_period]; decide

private theorem twoFace_separate : twoFaceDisk.leftFace twoFaceDisk.root ≠ twoFaceDisk.externalFace := by
  intro h
  let : Finite twoFaceMap.Dart := inferInstanceAs (Finite (Bool × Bool))
  have H := (show twoFaceMap.face.SameCycle twoFaceMap.root (twoFaceMap.edge twoFaceMap.root)
    from Quotient.exact h).exists_nat_pow_eq
  obtain ⟨n, hn⟩ := H
  have hp : Function.IsPeriodicPt twoFaceMap.face 2 twoFaceMap.root := rfl
  have hn₀ := hp.iterate_mod_apply n
  have hn' : twoFaceMap.face^[n] twoFaceMap.root = twoFaceMap.edge twoFaceMap.root := hn
  rw [hn'] at hn₀
  have hlt : n % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hz | ho
  · rw [hz, Function.iterate_zero, id_eq] at hn₀
    exact twoFaceMap.edge_ne _ hn₀.symm
  · rw [ho, Function.iterate_one] at hn₀
    cases hn₀

/-- Finite disk with prescribed positive exterior half-perimeter and
a prescribed degree at the fresh face incident to its root. -/
theorem exists_root_discovery_disk (p k : ℕ) (hp : 0 < p) :
    ∃ m : BMap, Finite m.Dart ∧ m.perimeter = 2 * p ∧
      m.leftFace m.root ≠ m.externalFace ∧ m.faceDeg (m.leftFace m.root) = 2 * (k + 1) := by
  have H (p k : ℕ) : ∃ m : BMap, Finite m.Dart ∧ m.perimeter = 2 * (p + 1) ∧
      m.leftFace m.root ≠ m.externalFace ∧ m.faceDeg (m.leftFace m.root) = 2 * (k + 1) := by
    induction p with
    | zero =>
      induction k with
      | zero =>
        refine ⟨twoFaceDisk, inferInstanceAs (Finite (Bool × Bool)), ?_, twoFace_separate, ?_⟩
        · change twoFaceDisk.faceDeg (twoFaceDisk.leftFace (twoFaceDisk.edge twoFaceDisk.root)) = _
          rw [faceDeg_eq_period]
          exact twoFace_period _
        · rw [faceDeg_eq_period]
          exact twoFace_period _
      | succ k ih =>
        obtain ⟨m, hm, hp, hn, hd⟩ := ih
        let : Finite m.Dart := hm
        let v := graftBMap m m.root
        refine ⟨v, inferInstanceAs (Finite (m.Dart ⊕ Bool)), ?_, ?_, ?_⟩
        · exact (graftBMap_perimeter m m.root).trans (by rw [ite_eq_right hn, add_zero, hp])
        · intro h
          apply hn
          exact Quotient.sound ((graftMap_old_sameCycle m m.root m.root _).mp (Quotient.exact h))
        · rw [faceDeg_eq_period] at hd ⊢
          change Function.minimalPeriod (graftMap m m.root).face (.inl m.root) = _
          rw [graftMap_old_period, ite_eq_left (Equiv.Perm.SameCycle.refl _ _), hd]
          omega
    | succ p ih =>
      obtain ⟨m, hm, hp, hn, hd⟩ := ih
      let : Finite m.Dart := hm
      let v := graftBMap m (m.edge m.root)
      refine ⟨v, inferInstanceAs (Finite (m.Dart ⊕ Bool)), ?_, ?_, ?_⟩
      · exact (graftBMap_perimeter m _).trans (by rw [ite_eq_left (show m.leftFace (m.edge m.root) = m.externalFace from rfl), hp]; omega)
      · intro h
        apply hn
        exact Quotient.sound ((graftMap_old_sameCycle m _ m.root _).mp (Quotient.exact h))
      · rw [faceDeg_eq_period] at hd ⊢
        change Function.minimalPeriod (graftMap m (m.edge m.root)).face (.inl m.root) = _
        rw [graftMap_old_period, ite_eq_right (fun h => hn (Quotient.sound h.symm)), hd, add_zero]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact H j k

end GrowthFragmentationMartingales.T68
