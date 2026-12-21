/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.CutPlanar
public import GrowthFragmentationMartingales.Proofs.P63.FaceWeights
public import GrowthFragmentationMartingales.Proofs.P61.MapWeights
public import PlanarMapsGrowthFragmentations.Peeling.FillingSubmap
public import PlanarMapsGrowthFragmentations.StageB.AnnulusContact

@[expose] public section

open Function Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped Classical BigOperators ENNReal NNReal

namespace GrowthFragmentationMartingales.P63

variable {m : BMap} {e : WithHoles m.toRootedMap} {c : List m.Dart}

private theorem face_card_eq_period (T : RootedMap) [Finite T.Dart] (d : T.Dart) :
    Nat.card {a // T.leftFace a = T.leftFace d} = minimalPeriod T.face d := by
  have he (a : T.Dart) : T.leftFace a = T.leftFace d ↔ T.face.SameCycle d a :=
    ⟨fun h => (Quotient.exact h).symm, fun h => Quotient.sound h.symm⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight he), StageB.Corollary26.card_cycle]

/-- Every hole of a finite reachable exploration has even perimeter. -/
theorem cutRootedMap_even_perimeter [Finite m.Dart] (h : Frontier e) (hc : c ∈ e.holes) :
    Even (cutRootedMap h hc).perimeter := by
  let T := cutRootedMap h hc
  let : Finite T.Face := inferInstanceAs (Finite (Quotient _))
  let : Fintype T.Face := Fintype.ofFinite _
  let deg (f : T.Face) := Nat.card {a : T.Dart // T.leftFace a = f}
  have hcard : Nat.card T.Dart = ∑ f, deg f := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv T.leftFace).symm
  have htotal : Even (∑ f, deg f) := by
    rw [← hcard, card_dart]
    exact even_two_mul _
  have hins (f : T.Face) (hf : f ≠ T.externalFace) : Even (deg f) := by
    have he : T.leftFace f.out = f := Quotient.out_eq f
    have hne : T.leftFace f.out ≠ T.externalFace := he.trans_ne hf
    have hd := not_not.mp ((cutRootedMap_external_iff h hc f.out).not.mp hne)
    change Even (Nat.card {a : T.Dart // T.leftFace a = f})
    rw [← he, face_card_eq_period, cutRootedMap_inner_period h hc hd]
    exact m.even_degree f.out.val
  have hd : Even (∑ f ∈ Finset.univ.erase T.externalFace, deg f) :=
    Finset.even_sum deg fun f hf => hins f (Finset.ne_of_mem_erase hf)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ T.externalFace), Nat.even_add] at htotal
  exact htotal.mp hd

/-- All faces of the finite cut-out have even degree. -/
theorem cutRootedMap_even_degree [Finite m.Dart] (h : Frontier e) (hc : c ∈ e.holes)
    (d : (cutRootedMap h hc).Dart) : Even (minimalPeriod (cutRootedMap h hc).face d) := by
  let T := cutRootedMap h hc
  by_cases hd : T.leftFace d = T.externalFace
  · rw [← face_card_eq_period, hd]
    exact cutRootedMap_even_perimeter h hc
  · have hi := not_not.mp ((cutRootedMap_external_iff h hc d).not.mp hd)
    rw [cutRootedMap_inner_period h hc hi]
    exact m.even_degree d.val

/-- The cut-out of a hole in a finite exploration is a bipartite planar map. -/
noncomputable def cutBMap [Finite m.Dart] (h : Frontier e) (hc : c ∈ e.holes) : BMap where
  toRootedMap := cutRootedMap h hc
  planar r := ⟨_, cutRootedMap_finitePlanar h hc, Counting.agreeUpTo_self _ r⟩
  face_finite _ := Set.toFinite _
  even_degree := cutRootedMap_even_degree h hc

/-- Each ordered hole of a finite reachable exploration has a finite filling. -/
theorem exists_finite_filling [Finite m.Dart] (hp : 0 < m.perimeter) (he : EdgeReachable e)
    (hc : c ∈ e.holes) :
    ∃ u : BMap, Finite u.Dart ∧ IsFilling c u.toRootedMap ∧ u.perimeter = c.length := by
  have hh := frontier_of_reachable hp he
  exact ⟨cutBMap hh hc, inferInstanceAs (Finite (cutDartSet m.toRootedMap c)),
    cutRootedMap_isFilling hh hc, cutRootedMap_perimeter hh hc⟩

/-- The ordered holes of a finite reachable exploration have positive
half-perimeters. -/
theorem hole_halfPerimeter_pos [Finite m.Dart] (h : Frontier e) (hc : c ∈ e.holes) :
    0 < c.length / 2 := by
  have hn := List.length_pos_iff.mpr (h.valid.nonempty _ hc)
  have he := cutRootedMap_even_perimeter h hc
  rw [cutRootedMap_perimeter] at he
  obtain ⟨k, hk⟩ := he
  omega

/-- The isomorphism class of the cut-out filling, in the class space
indexed by its half-perimeter. -/
noncomputable def cutClass [Finite m.Dart] (h : Frontier e) (hc : c ∈ e.holes) :
    allMapClasses (c.length / 2) := by
  let u := cutBMap h hc
  have hp : u.perimeter = 2 * (c.length / 2) := by
    change (cutRootedMap h hc).perimeter = _
    rw [cutRootedMap_perimeter]
    have he := cutRootedMap_even_perimeter h hc
    rw [cutRootedMap_perimeter] at he
    obtain ⟨k, hk⟩ := he
    omega
  exact ⟨Quotient.mk BMap.isoSetoid u, mem_iUnion.mpr ⟨Nat.card u.Vertex, u,
    ⟨inferInstanceAs (Finite (cutDartSet m.toRootedMap c)), hp, rfl⟩, rfl⟩⟩

/-- The cut class is independent of the choice of finite filling representative. -/
theorem eq_cutClass [Finite m.Dart] (h : Frontier e) (hc : c ∈ e.holes) {u : BMap}
    (hu : IsFilling c u.toRootedMap) :
    Quotient.mk BMap.isoSetoid u = (cutClass h hc).val :=
  Quotient.sound (filling_unique (h.valid.nonempty _ hc) hu (cutRootedMap_isFilling h hc))

/-- Cutting a finite reachable map gives the product weight of its ordered
tuple of filling classes. -/
theorem weight_cutClasses (q : ℕ → ℝ≥0) [Finite m.Dart] (hp : 0 < m.perimeter)
    (he : EdgeReachable e) :
    m.weight q = tildeWeight q e * ∏ i : Fin e.holes.length,
      (Quotient.out (cutClass (frontier_of_reachable hp he) (List.getElem_mem i.isLt)).val).weight q := by
  let h := frontier_of_reachable hp he
  let u (i : Fin e.holes.length) := cutBMap h (List.getElem_mem i.isLt)
  rw [weight_factorization_of_reachable q hp he u
    (fun i => cutRootedMap_isFilling h (List.getElem_mem i.isLt))]
  apply congrArg (tildeWeight q e * ·)
  apply Finset.prod_congr rfl
  intro i _
  exact P61.weight_eq_of_iso q (Quotient.exact (Quotient.out_eq
    (Quotient.mk BMap.isoSetoid (u i))).symm)

end GrowthFragmentationMartingales.P63
