/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.SizedFixedFillings
public import GrowthFragmentationMartingales.Proofs.P63.MixedFillingLocality

@[expose] public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.P63

/-- A fixed filling test is invariant under relabeling on the finite support. -/
theorem mixed_finiteIsoInvariant (A : EdgePeelingAlgorithm) {m : BMap} (n : ℕ)
    (j : Fin (A.explore m n).holes.length) (D : ℕ → BMap) (B : Set BMap) :
    FiniteIsoInvariant (MixedFillingEvent A m n j D B) := by
  let D' (i : ℕ) := if i = j.val then B else {w : BMap | (D i).Iso w}
  have he : MixedFillingEvent A m n j D B = {u | (A.explore m n).Same (A.explore u n) ∧
      HolesFilledIn (A.explore u n) D' ∅} := by
    ext u
    constructor
    · rintro ⟨⟨hs, hfix⟩, c, hc, t, ht, hfill⟩
      refine ⟨hs, fun i d _ hd => ?_⟩
      by_cases hi : i = j.val
      · subst i
        have hdc : d = c := Option.some.inj (hd.symm.trans hc)
        exact ⟨t, by simpa [D'] using ht, hdc.symm ▸ hfill⟩
      · exact ⟨D i, by simp only [D', hi, ite_false]; exact BMap.isoSetoid.refl _,
          hfix i d hi hd⟩
    · rintro ⟨hs, h⟩
      have hj : j.val < (A.explore u n).holes.length := (same_hole_count hs) ▸ j.isLt
      let c := (A.explore u n).holes[j.val]
      have hc : (A.explore u n).holes[j.val]? = some c := List.getElem?_eq_getElem hj
      obtain ⟨t, ht, hfill⟩ := h j.val c (by simp) hc
      refine ⟨⟨hs, fun i d hi hd => ?_⟩, c, hc, t, by simpa [D'] using ht, hfill⟩
      obtain ⟨w, hw, hwd⟩ := h i d (by simp) hd
      have hi' : i ≠ j.val := fun he => hi (Set.mem_singleton_iff.mpr he)
      have hIso : (D i).Iso w := by simpa only [D', hi', ite_false, Set.mem_ofPred] using hw
      obtain ⟨F⟩ := nonempty_mapIso hIso
      exact filling_of_sourceIso F hwd
  rw [he]
  exact joint_finiteIsoInvariant A n D' ∅

/-- The size-conditioned mixed event factors into the finite side weights
and the class sum of the marked filling in its prescribed size stratum. -/
theorem boltzmannSized_mixedFillingEvent (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart]
    (n ℓ : ℕ) (q : ℕ → ℝ≥0) (hp : m.perimeter = 2 * ℓ)
    (z : FillingTuple (m := m) A n) (j : Fin (A.explore m n).holes.length)
    (N : ℕ) (hN : fixedFillingSize A n z j ≤ N) (B : Set BMap) (hB : MeasurableSet B) :
    boltzmannSized q ℓ N (MixedFillingEvent A m n j (tupleRep A n z) B) =
      tildeWeight q (A.explore m n) / partW q ℓ N *
        ((∑' a : {x : mapClasses ((A.explore m n).holes[j].length / 2)
          (N - fixedFillingSize A n z j) // Quotient.out x.val ∈ B},
          (Quotient.out a.val.val).weight q) *
          ∏ i ∈ Finset.univ.erase j, (Quotient.out (z i).val).weight q) := by
  let e := A.explore m n
  let D := tupleRep A n z
  let S := FixedFillingEvent A m n {j.val} D
  let T := MixedFillingEvent A m n j D B
  let C := {x : mapClasses ℓ N // Quotient.out x.val ∈ S}
  let C' := {x : mapClasses ℓ N // Quotient.out x.val ∈ T}
  let k := e.holes[j].length / 2
  let b := fixedFillingSize A n z j
  let M := {x : mapClasses k (N - b) // Quotient.out x.val ∈ B}
  obtain ⟨E, hE⟩ := exists_sizedFixedFillingEquiv A n ℓ q hp z j N hN
  have H (x : C) : Quotient.out x.val.val ∈ T ↔ Quotient.out (E x).val ∈ B := by
    obtain ⟨c, hc, hf⟩ := (hE x).2
    have hne : c ≠ [] :=
      (valid_of_edgeReachable (perimeter_pos (Quotient.out x.val.val))
        (explore_reachable A (Quotient.out x.val.val) n)).nonempty c (List.mem_of_getElem? hc)
    constructor
    · rintro ⟨_, d, hd, t, ht, htfill⟩
      have hdc : d = c := Option.some.inj (hd.symm.trans hc)
      have hi := filling_unique hne hf (hdc ▸ htfill)
      exact (measurable_finiteIsoInvariant hB (P61.mapClass_out_constraints (E x)).1 hi).mpr ht
    · intro hw
      exact ⟨x.property, c, hc, Quotient.out (E x).val, hw, hf⟩
  let F : C' ≃ {x : C // Quotient.out x.val.val ∈ T} :=
    { toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property⟩
      invFun := fun x => ⟨x.val.val, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let G : C' ≃ M := F.trans (E.subtypeEquiv H)
  have hw (x : C') : (Quotient.out x.val.val).weight q =
      tildeWeight q e * ((Quotient.out (G x).val.val).weight q *
        ∏ i ∈ Finset.univ.erase j, (Quotient.out (z i).val).weight q) :=
    (hE (F x).val).1
  rw [boltzmannSized_apply_finiteIsoInvariant q ℓ N (mixed_finiteIsoInvariant A n j D B)]
  change (∑' x : C', (Quotient.out x.val.val).weight q) / _ = _
  simp only [hw, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [G.tsum_eq (fun a => (Quotient.out a.val.val).weight q)]
  simp only [div_eq_mul_inv]
  ac_rfl

end GrowthFragmentationMartingales.P63
