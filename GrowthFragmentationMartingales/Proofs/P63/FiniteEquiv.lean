/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.FillingTransport
public import GrowthFragmentationMartingales.Proofs.P63.FiniteEvents

@[expose] public section

open Set Function MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.Counting
open PlanarMapsGrowthFragmentations.PeelingD2 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P63

variable (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] (n ℓ : ℕ)

abbrev FiniteFibre :=
  {x : allMapClasses ℓ // (A.explore m n).Same (A.explore (Quotient.out x.val) n)}

abbrev FillingTuple :=
  (i : Fin (A.explore m n).holes.length) → allMapClasses ((A.explore m n).holes[i].length / 2)

/-- The tuple is represented by the fillings read in the order of the
reference exploration. -/
def Fits (u : BMap) (y : FillingTuple (m := m) A n) : Prop :=
  ∃ (f : m.Dart → u.Dart), IsIso f (A.explore m n) (A.explore u n) ∧
    ∀ i, IsFilling ((A.explore m n).holes[i].map (across f))
      (Quotient.out (y i).val).toRootedMap

omit [Finite m.Dart] in
private theorem finiteOut {A : EdgePeelingAlgorithm} {n ℓ : ℕ} (x : FiniteFibre (m := m) A n ℓ) :
    Finite (Quotient.out x.val.val).Dart := allMapClasses_out_finite x.val

private theorem classOut_perimeter {ℓ : ℕ} (x : allMapClasses ℓ) :
    (Quotient.out x.val).perimeter = 2 * ℓ := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp x.property
  exact (P61.mapClass_out_constraints ⟨x.val, hk⟩).2.1

private def classOfMap (u : BMap) [Finite u.Dart] {ℓ : ℕ} (hp : u.perimeter = 2 * ℓ) :
    allMapClasses ℓ :=
  ⟨Quotient.mk BMap.isoSetoid u, Set.mem_iUnion.mpr ⟨Nat.card u.Vertex, u,
    ⟨inferInstance, hp, rfl⟩, rfl⟩⟩

private theorem filling_classOfMap {u v : BMap} [Finite u.Dart] {ℓ : ℕ} (hp : u.perimeter = 2 * ℓ)
    {c : List v.Dart} (h : IsFilling c u.toRootedMap) :
    IsFilling c (Quotient.out (classOfMap u hp).val).toRootedMap := by
  obtain ⟨F⟩ := nonempty_mapIso (show (Quotient.out (classOfMap u hp).val).Iso u from
    Quotient.exact (Quotient.out_eq (Quotient.mk BMap.isoSetoid u)))
  exact filling_of_sourceIso F h

theorem fits_of_fibre (x : FiniteFibre (m := m) A n ℓ) :
    ∃ y : FillingTuple (m := m) A n, Fits (m := m) A n (Quotient.out x.val.val) y := by
  let v := Quotient.out x.val.val
  let e := A.explore m n
  let e' := A.explore v n
  have : Finite v.Dart := finiteOut x
  have h := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  have h' := frontier_of_reachable (perimeter_pos v) (explore_reachable A v n)
  obtain ⟨f, hf⟩ := x.property
  let J := holeIndex ⟨f, hf⟩
  let U := cutGlueData h'
  have hu (i : Fin e.holes.length) : (U.filling (J i)).perimeter = 2 * (e.holes[i].length / 2) := by
    have hz : e'.holes[J i].length = e.holes[i].length :=
      (congrArg List.length (holeIndex_get hf i)).trans (List.length_map _)
    have hev := cutRootedMap_even_perimeter h (List.getElem_mem i.isLt)
    rw [cutRootedMap_perimeter] at hev
    obtain ⟨j, hj⟩ := hev
    change e.holes[i].length = j + j at hj
    rw [U.perimeter, hz, hj]
    omega
  refine ⟨fun i => classOfMap (U.filling (J i)) (hu i), f, hf, ?_⟩
  intro i
  rw [← holeIndex_get hf i]
  exact filling_classOfMap (hu i) (cutRootedMap_isFilling h' (List.getElem_mem (J i).isLt))

private theorem fits_unique {u : BMap} {y z : FillingTuple (m := m) A n}
    (hy : Fits (m := m) A n u y) (hz : Fits (m := m) A n u z) : y = z := by
  obtain ⟨f, hf, hy⟩ := hy
  obtain ⟨g, hg, hz⟩ := hz
  have h := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  have he := h.isIso_eqOn hf hg
  funext i
  have hh : (A.explore m n).holes[i].map (across f) =
      (A.explore m n).holes[i].map (across g) := by
    apply List.map_congr_left
    intro d hd
    exact congrArg u.edge (he (h.valid.right_side _ (List.getElem_mem i.isLt) _ hd))
  have hzi := hz i
  rw [← hh] at hzi
  have hc : (A.explore m n).holes[i].map (across f) ≠ [] :=
    fun hnil => h.valid.nonempty _ (List.getElem_mem i.isLt) (List.map_eq_nil_iff.mp hnil)
  exact Subtype.ext ((Quotient.out_eq (y i).val).symm.trans
    ((Quotient.sound (filling_unique hc (hy i) hzi)).trans (Quotient.out_eq (z i).val)))

noncomputable def tupleOf (x : FiniteFibre (m := m) A n ℓ) :
    FillingTuple (m := m) A n :=
  (fits_of_fibre A n ℓ x).choose

theorem tupleOf_fits (x : FiniteFibre (m := m) A n ℓ) :
    Fits (m := m) A n (Quotient.out x.val.val) (tupleOf A n ℓ x) :=
  (fits_of_fibre A n ℓ x).choose_spec

noncomputable def dataOfTuple (y : FillingTuple (m := m) A n) : GlueData (A.explore m n) where
  filling i := Quotient.out (y i).val
  perimeter i := by
    have h := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
    have he := cutRootedMap_even_perimeter h (List.getElem_mem i.isLt)
    rw [cutRootedMap_perimeter] at he
    obtain ⟨k, hk⟩ := he
    change (A.explore m n).holes[i].length = k + k at hk
    rw [classOut_perimeter, hk]
    omega

instance dataOfTuple_finite (y : FillingTuple (m := m) A n) (i : Fin (A.explore m n).holes.length) :
    Finite ((dataOfTuple A n y).filling i).Dart :=
  allMapClasses_out_finite (y i)

private theorem fits_realized (hp : m.perimeter = 2 * ℓ) (y : FillingTuple (m := m) A n) :
    ∃ x : FiniteFibre (m := m) A n ℓ, Fits (m := m) A n (Quotient.out x.val.val) y := by
  let e := A.explore m n
  let h := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  let U := dataOfTuple A n y
  let hP := U.glued_finitePlanar h (explore_reachable A m n)
  let v := U.gluedBMap h hP
  have hv : v.perimeter = 2 * ℓ := (U.gluedBMap_perimeter h hP).trans hp
  let b := classOfMap v hv
  let w := Quotient.out b.val
  obtain ⟨F⟩ := nonempty_mapIso (show v.Iso w from Quotient.exact (Quotient.out_eq b.val).symm)
  let f := F.darts ∘ U.embed h
  have hE : SideEmbedding (u := w) e f := (U.sideEmbedding h hP).compMapIso F
  have hr := replay_image A (perimeter_pos m) hE n le_rfl
  have hf : IsIso f e (A.explore w n) := by
    rw [hr]
    exact hE.image_iso subset_rfl le_rfl h
  refine ⟨⟨b, f, hf⟩, f, hf, ?_⟩
  intro i
  have hi := filling_of_ambientIso F (U.fillingEmbed_isFilling h i)
  rw [List.map_map] at hi
  have heq : e.holes[i].map (F.darts ∘ across (T := m.toRootedMap) (T' := v.toRootedMap) (U.embed h)) =
      e.holes[i].map (across (T := m.toRootedMap) (T' := w.toRootedMap) f) := by
    apply List.map_congr_left
    intro d _
    exact (across_compMapIso F (U.embed h) d).symm
  rw [heq] at hi
  exact hi

private theorem fits_recovers (x : FiniteFibre (m := m) A n ℓ)
    {y : FillingTuple (m := m) A n} (hy : Fits (m := m) A n (Quotient.out x.val.val) y) :
    Nonempty (MapIso
      ((dataOfTuple A n y).gluedMap (frontier_of_reachable (perimeter_pos m)
        (explore_reachable A m n))) (Quotient.out x.val.val).toRootedMap) := by
  let v := Quotient.out x.val.val
  have : Finite v.Dart := finiteOut x
  obtain ⟨f, hf, hy⟩ := hy
  let U := dataOfTuple A n y
  have hp := frontier_of_reachable (perimeter_pos v) (explore_reachable A v n)
  choose g hg using hy
  exact ⟨U.gluedMatchIso hf hp g hg
    (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n))⟩

/-- Finite completions of an exploration are in bijection with the ordered
tuple of finite filling classes. -/
noncomputable def fillingEquiv (hp : m.perimeter = 2 * ℓ) :
    FiniteFibre (m := m) A n ℓ ≃ FillingTuple (m := m) A n :=
  Equiv.ofBijective (tupleOf A n ℓ) ⟨by
    intro x z he
    obtain ⟨fx⟩ := fits_recovers A n ℓ x (tupleOf_fits A n ℓ x)
    have hz : Fits (m := m) A n (Quotient.out z.val.val) (tupleOf A n ℓ x) :=
      he.symm ▸ tupleOf_fits A n ℓ z
    obtain ⟨fz⟩ := fits_recovers A n ℓ z hz
    exact Subtype.ext (Subtype.ext ((Quotient.out_eq x.val.val).symm.trans
      ((Quotient.sound (bMap_iso (compMapIso (reverseMapIso fx) fz))).trans (Quotient.out_eq z.val.val))))
    , fun y => by
      obtain ⟨x, hx⟩ := fits_realized A n ℓ hp y
      exact ⟨x, fits_unique A n (tupleOf_fits A n ℓ x) hx⟩⟩

/-- The bijection carries the Boltzmann weight to the product of the
explored weight and the filling weights. -/
theorem fillingEquiv_weight (q : ℕ → ℝ≥0) (hp : m.perimeter = 2 * ℓ)
    (x : FiniteFibre (m := m) A n ℓ) :
    (Quotient.out x.val.val).weight q = tildeWeight q (A.explore m n) *
      ∏ i, (Quotient.out ((fillingEquiv A n ℓ hp x) i).val).weight q := by
  let v := Quotient.out x.val.val
  let y := fillingEquiv A n ℓ hp x
  let e := A.explore m n
  let e' := A.explore v n
  have : Finite v.Dart := finiteOut x
  obtain ⟨f, hf, hfill⟩ := tupleOf_fits A n ℓ x
  let J := holeIndex ⟨f, hf⟩
  let U (j : Fin e'.holes.length) : BMap := Quotient.out (y (J.symm j)).val
  have hu (j : Fin e'.holes.length) : IsFilling e'.holes[j] (U j).toRootedMap := by
    have heq : e'.holes[j] = e.holes[J.symm j].map (across f) :=
      (congrArg (fun k : Fin e'.holes.length => e'.holes[k]) (J.apply_symm_apply j).symm).trans
        (holeIndex_get hf (J.symm j))
    rw [heq]
    exact hfill (J.symm j)
  rw [weight_factorization_of_reachable q (perimeter_pos v) (explore_reachable A v n) U hu,
    ← tildeWeight_same q (valid_of_edgeReachable (perimeter_pos m)
      (explore_reachable A m n)).external ⟨f, hf⟩]
  apply congrArg (tildeWeight q e * ·)
  exact Fintype.prod_equiv J.symm _ _ (fun j => rfl)

/-- The vertex count of each completion is the internal vertex count plus
the vertex counts of its ordered fillings. -/
theorem fillingEquiv_vertex_count (hp : m.perimeter = 2 * ℓ)
    (x : FiniteFibre (m := m) A n ℓ) :
    Nat.card (Quotient.out x.val.val).Vertex = internalVertices (A.explore m n) +
      ∑ i, Nat.card (Quotient.out ((fillingEquiv A n ℓ hp x) i).val).Vertex := by
  let e := A.explore m n
  let hr := explore_reachable A m n
  let h := frontier_of_reachable (perimeter_pos m) hr
  let U := dataOfTuple A n (fillingEquiv A n ℓ hp x)
  obtain ⟨F⟩ := fits_recovers A n ℓ x (tupleOf_fits A n ℓ x)
  exact (Nat.card_congr F.vertices.symm).trans
    (U.glued_vertex_count h (frontier_chain_of_reachable hr))

/-- The unpointed probability identity in eq:peellaw1 for a finite
reference exploration. -/
theorem boltzmannLaw_explore (q : ℕ → ℝ≥0) (hp : m.perimeter = 2 * ℓ) :
    boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n)} =
      tildeWeight q (A.explore m n) / partWfull q ℓ *
        ∏ i : Fin (A.explore m n).holes.length, partWfull q ((A.explore m n).holes[i].length / 2) := by
  have h := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  exact boltzmannLaw_explore_of_fillingEquiv q A m ℓ n _ _
    (fun i => hole_halfPerimeter_pos h (List.getElem_mem i.isLt)) _
    (fillingEquiv A n ℓ hp) (fillingEquiv_weight A n ℓ q hp)

/-- Measurable map events are invariant under rooted isomorphism. -/
theorem measurable_isoInvariant {B : Set BMap} (hB : MeasurableSet B) :
    ∀ ⦃m u : BMap⦄, m.Iso u → (m ∈ B ↔ u ∈ B) := by
  induction B, hB using MeasurableSpace.generateFrom_induction with
  | hC S hS _ =>
    obtain ⟨r, v, rfl⟩ := hS
    intro m u h
    obtain ⟨F⟩ := nonempty_mapIso h
    exact F.agreeUpTo_right v.toRootedMap r
  | empty => intro m u _; rfl
  | compl S _ ih => intro m u h; exact (ih h).not
  | iUnion S _ ih =>
    intro m u h
    simp only [Set.mem_iUnion]
    exact exists_congr fun j => ih j h

theorem measurable_finiteIsoInvariant {B : Set BMap} (hB : MeasurableSet B) :
    FiniteIsoInvariant B := by
  intro m u _ h
  exact measurable_isoInvariant hB h

theorem holesFilledIn_iff {u : BMap} {y : FillingTuple (m := m) A n}
    (hy : Fits (m := m) A n u y) (B : ℕ → Set BMap) (hB : ∀ i, MeasurableSet (B i))
    (I : Set ℕ) :
    HolesFilledIn (A.explore u n) B I ↔
      ∀ i : Fin (A.explore m n).holes.length, i.val ∉ I → Quotient.out (y i).val ∈ B i := by
  obtain ⟨f, hf, hfill⟩ := hy
  let J := holeIndex ⟨f, hf⟩
  have he (i : Fin (A.explore m n).holes.length) :
      (A.explore u n).holes[J i] = (A.explore m n).holes[i].map (across f) :=
    holeIndex_get hf i
  have hj (i : Fin (A.explore m n).holes.length) : (J i).val = i.val := rfl
  constructor
  · intro h i hi
    obtain ⟨v, hv, hfv⟩ := h (J i) _ (by simpa only [hj i] using hi)
      (List.getElem?_eq_getElem (J i).isLt)
    change IsFilling (A.explore u n).holes[J i] v.toRootedMap at hfv
    rw [he i] at hfv
    have hc : (A.explore m n).holes[i].map (across f) ≠ [] :=
      fun hnil => (frontier_of_reachable (perimeter_pos m)
        (explore_reachable A m n)).valid.nonempty _
          (List.getElem_mem i.isLt) (List.map_eq_nil_iff.mp hnil)
    exact (measurable_finiteIsoInvariant (hB i) (allMapClasses_out_finite (y i))
      (filling_unique hc (hfill i) hfv)).mpr (by simpa only [hj i] using hv)
  · intro h j c hI hc
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hc
    let i := J.symm ⟨j, hlt⟩
    have heq : J i = ⟨j, hlt⟩ := J.apply_symm_apply _
    have hi : i.val = j := (hj i).symm.trans (congrArg Fin.val heq)
    refine ⟨Quotient.out (y i).val, by simpa only [hi] using h i (by simpa only [hi] using hI), ?_⟩
    have hh := congrArg (fun k : Fin (A.explore u n).holes.length => (A.explore u n).holes[k]) heq
    change (A.explore u n).holes[J i] = (A.explore u n).holes[j] at hh
    exact ((he i).symm.trans hh) ▸ hfill i

private theorem holesFilledIn_of_mapIso {u v : BMap} [Finite u.Dart]
    (F : MapIso u.toRootedMap v.toRootedMap) (B : ℕ → Set BMap)
    (I : Set ℕ) (h : HolesFilledIn (A.explore u n) B I) : HolesFilledIn (A.explore v n) B I := by
  have hEmbedding : SideEmbedding (A.explore u n) F.darts :=
    ⟨F.darts.injective.injOn, (F.edge u.root).trans (congrArg v.edge F.root),
      fun d _ => F.face d, fun d _ => F.edge d⟩
  have hr := replay_image A (perimeter_pos u) hEmbedding n le_rfl
  have hf : IsIso F.darts (A.explore u n) (A.explore v n) := by
    rw [hr]
    exact hEmbedding.image_iso subset_rfl le_rfl
      (frontier_of_reachable (perimeter_pos u) (explore_reachable A u n))
  intro j c hj hc
  rw [hf.holes, List.getElem?_map, Option.map_eq_some_iff] at hc
  obtain ⟨b, hb, rfl⟩ := hc
  obtain ⟨w, hw, hfill⟩ := h j b hj hb
  have he : b.map (across F.darts) = b.map F.darts := by
    apply List.map_congr_left
    intro d _
    simp only [across, ← F.edge]
    exact congrArg F.darts (u.edge_edge d)
  rw [he]
  exact ⟨w, hw, filling_of_ambientIso F hfill⟩

omit [Finite m.Dart] in
theorem joint_finiteIsoInvariant (B : ℕ → Set BMap) (I : Set ℕ) :
    FiniteIsoInvariant {u | (A.explore m n).Same (A.explore u n) ∧
      HolesFilledIn (A.explore u n) B I} := by
  intro u v hu h
  obtain ⟨F⟩ := nonempty_mapIso h
  have : Finite v.Dart := Finite.of_equiv u.Dart F.darts
  exact and_congr (exploreEvent_finiteIsoInvariant A m n hu h)
    ⟨holesFilledIn_of_mapIso A n F B I, holesFilledIn_of_mapIso A n (reverseMapIso F) B I⟩

/-- The joint mass of the exploration event and a rectangle of finite
fillings, expressed in unnormalized filling weights. -/
theorem boltzmannLaw_explore_fillings_weight (q : ℕ → ℝ≥0) (hp : m.perimeter = 2 * ℓ)
    (B : ℕ → Set BMap) (hB : ∀ i, MeasurableSet (B i)) :
    boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n) ∧
      HolesFilledIn (A.explore u n) B ∅} =
      tildeWeight q (A.explore m n) / partWfull q ℓ *
        ∏ i : Fin (A.explore m n).holes.length,
          ∑' x : {x : allMapClasses ((A.explore m n).holes[i].length / 2) //
            Quotient.out x.val ∈ B i}, (Quotient.out x.val.val).weight q := by
  let E := fillingEquiv A n ℓ hp
  let C := {x : allMapClasses ℓ //
    (A.explore m n).Same (A.explore (Quotient.out x.val) n) ∧
      HolesFilledIn (A.explore (Quotient.out x.val) n) B ∅}
  let D (i : Fin (A.explore m n).holes.length) :=
    {x : allMapClasses ((A.explore m n).holes[i].length / 2) // Quotient.out x.val ∈ B i}
  have h (x : FiniteFibre (m := m) A n ℓ) :
      HolesFilledIn (A.explore (Quotient.out x.val.val) n) B ∅ ↔
        ∀ i : Fin (A.explore m n).holes.length, Quotient.out ((E x) i).val ∈ B i :=
    by
      have hfit : Fits A n (Quotient.out x.val.val) (E x) := tupleOf_fits A n ℓ x
      simpa only [Set.notMem_empty, not_false_eq_true, true_implies] using holesFilledIn_iff A n hfit B hB ∅
  let F : C ≃ ∀ i, D i :=
    { toFun := fun x i => ⟨E ⟨x.val, x.property.1⟩ i, (h _).mp x.property.2 i⟩
      invFun := fun y => by
        let x := E.symm (fun i => (y i).val)
        refine ⟨x.val, x.property, (h x).mpr ?_⟩
        intro i
        change Quotient.out ((E (E.symm (fun j => (y j).val))) i).val ∈ B i
        rw [E.apply_symm_apply]
        exact (y i).property
      left_inv := by
        intro x
        apply Subtype.ext
        exact congrArg (fun z : FiniteFibre (m := m) A n ℓ => z.val)
          (E.symm_apply_apply ⟨x.val, x.property.1⟩)
      right_inv := by
        intro y
        funext i
        apply Subtype.ext
        exact congrFun (E.apply_symm_apply (fun j => (y j).val)) i }
  rw [boltzmannLaw_apply_finiteIsoInvariant q ℓ (joint_finiteIsoInvariant A n B ∅)]
  change (∑' x : C, (Quotient.out x.val.val).weight q) / _ = _
  have hw (x : C) : (Quotient.out x.val.val).weight q =
      tildeWeight q (A.explore m n) * ∏ i, (Quotient.out (F x i).val.val).weight q :=
    fillingEquiv_weight A n ℓ q hp ⟨x.val, x.property.1⟩
  simp only [hw, ENNReal.tsum_mul_left]
  rw [F.tsum_eq (fun y => ∏ i, (Quotient.out (y i).val.val).weight q),
    tsum_fin_product (α := D) (fun _ x => (Quotient.out x.val.val).weight q),
    div_eq_mul_inv, div_eq_mul_inv]
  ac_rfl

end GrowthFragmentationMartingales.P63
