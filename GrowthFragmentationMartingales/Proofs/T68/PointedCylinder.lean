/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.PointedRect
public import GrowthFragmentationMartingales.Proofs.T68.PeelingCylinder

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68

private theorem tsum_pointedClassWeight_univ (q : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < k) :
    (∑' a : allMapClasses k, pointedClassWeight q Set.univ a) = partWpt q k := by
  rw [partWpt_eq_tsum q hk]
  apply tsum_congr
  intro a
  let u := Quotient.out a.val
  let : Finite u.Dart := allMapClasses_out_finite a
  let : Finite u.Vertex := inferInstanceAs (Finite (Quotient _))
  let : Fintype u.Vertex := Fintype.ofFinite _
  let E : {v : u.Vertex // (⟨u, v⟩ : PMap) ∈ (Set.univ : Set PMap)} ≃ u.Vertex :=
    ⟨Subtype.val, fun v => ⟨v, Set.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  change (∑' _ : {v : u.Vertex // (⟨u, v⟩ : PMap) ∈ (Set.univ : Set PMap)}, u.weight q) = _
  rw [E.tsum_eq (fun _ => u.weight q), tsum_fintype, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, ← Nat.card_eq_fintype_card]

/-- Cylinder mass with one indicated hole containing the pointed vertex. Each
other hole has its ordinary disk weight, while the indicated hole has its
pointed partition function. -/
theorem pointed_cylinderMass {q : ℕ → ℝ≥0} {m : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm)
    {ℓ n : ℕ} (hp : m.perimeter = 2 * ℓ) (j : Fin (A.explore m n).holes.length) :
    pointedBoltzmannLaw q ℓ
      {p | (A.explore m n).Same (A.explore p.map n) ∧ PointedInHole A n j Set.univ p ∧
        HolesFilledIn (A.explore p.map n) (fun _ => Set.univ) {j.val}} =
      tildeWeight q (A.explore m n) / partWpt q ℓ *
        (∏ i : Fin (A.explore m n).holes.length,
           if i = j then partWpt q ((A.explore m n).holes[i].length / 2)
           else partWfull q ((A.explore m n).holes[i].length / 2)) := by
  classical
  have hf := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  have hk (i : Fin (A.explore m n).holes.length) :
      0 < (A.explore m n).holes[i].length / 2 :=
    hole_halfPerimeter_pos hf (List.getElem_mem i.isLt)
  rw [pointedBoltzmannLaw_explore_fillings_weight A n ℓ q hp (fun _ => Set.univ)
    (fun _ => MeasurableSet.univ) Set.univ (by intro a b hab; simp) j]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  split_ifs
  · exact tsum_pointedClassWeight_univ q (hk i)
  · rw [partWfull_eq_tsum q (hk i)]
    let k := (A.explore m n).holes[i].length / 2
    let E : {a : allMapClasses k // Quotient.out a.val ∈ (Set.univ : Set BMap)} ≃ allMapClasses k :=
      Equiv.subtypeUnivEquiv (fun _ => Set.mem_univ _)
    exact E.tsum_eq (fun a => (Quotient.out a.val).weight q)

/-- Marking a hole in a pointed cylinder changes the ordinary mass by the
ratio of marked and unmarked partition functions, at the root and at the mark. -/
theorem pointed_cylinderMass_eq_ordinary_mul {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {m : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm) {ℓ n : ℕ}
    (hp : m.perimeter = 2 * ℓ) (j : Fin (A.explore m n).holes.length) :
    pointedBoltzmannLaw q ℓ
      {p | (A.explore m n).Same (A.explore p.map n) ∧ PointedInHole A n j Set.univ p ∧
        HolesFilledIn (A.explore p.map n) (fun _ => Set.univ) {j.val}} =
      cylinderMass q ℓ A m n * (partWfull q ℓ / partWpt q ℓ) *
        (partWpt q ((A.explore m n).holes[j].length / 2) /
          partWfull q ((A.explore m n).holes[j].length / 2)) := by
  classical
  let e := A.explore m n
  let k (i : Fin e.holes.length) := e.holes[i].length / 2
  let W (i : Fin e.holes.length) := partWfull q (k i)
  have hℓ : 0 < ℓ := by have H := perimeter_pos m; omega
  have hf := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  have hk : 0 < k j := hole_halfPerimeter_pos hf (List.getElem_mem j.isLt)
  have hprod :
      (∏ i : Fin e.holes.length, if i = j then partWpt q (k i) else W i) =
        (partWpt q (k j) / W j) * ∏ i, W i := by
    rw [mul_prod_eq_prod_mul_at j]
    apply Finset.prod_congr rfl
    intro i _
    split_ifs with h
    · subst i
      exact (ENNReal.div_mul_cancel (partWfull_pos hq hk).ne' (partWfull_ne_top hq hk)).symm
    · exact (one_mul _).symm
  rw [pointed_cylinderMass A hp j, cylinderMass, boltzmannLaw_explore A n ℓ q hp]
  change tildeWeight q e / partWpt q ℓ * _ = (tildeWeight q e / partWfull q ℓ *
    (∏ i, W i)) * (partWfull q ℓ / partWpt q ℓ) * (partWpt q (k j) / W j)
  rw [hprod, div_eq_mul_inv, div_eq_mul_inv (tildeWeight q e), div_eq_mul_inv (partWfull q ℓ)]
  calc
    _ = (tildeWeight q e * (partWpt q ℓ)⁻¹ *
        ((partWpt q (k j) / W j) * ∏ i, W i)) * (partWfull q ℓ / partWfull q ℓ) := by
      rw [ENNReal.div_self (partWfull_pos hq hℓ).ne' (partWfull_ne_top hq hℓ), mul_one]
    _ = _ := by rw [div_eq_mul_inv (partWfull q ℓ) (partWfull q ℓ)]; ring

/-- On a finite completion, reading the pointed mark in a cylinder is
equivalent to checking membership in the actual filling vertex set. -/
theorem pointedInHole_univ_iff {p : PMap} [Finite p.map.Dart] (A : EdgePeelingAlgorithm)
    {n j : ℕ} {c : List p.map.Dart} (hc : (A.explore p.map n).holes[j]? = some c) :
    PointedInHole A n j Set.univ p ↔ p.pt ∈ fillingVertices c := by
  constructor
  · intro h
    exact (h c hc).1
  · intro h d hd
    have hcd : c = d := Option.some.inj (hc.symm.trans hd)
    subst d
    obtain ⟨u, _, ⟨g, hg⟩, _⟩ := exists_finite_filling (perimeter_pos p.map)
      (explore_reachable A p.map n) (List.mem_of_getElem? hc)
    have hold := h
    obtain ⟨a, ha, ham⟩ := h
    have hpre : ∃ v : u.Dart, (u.leftFace v ≠ u.externalFace ∨ v ∈ u.boundary) ∧ g v = a := by
      rcases ham with ha | ha
      · rw [← hg.1] at ha
        obtain ⟨v, hv, he⟩ := List.mem_map.mp ha
        exact ⟨v, Or.inr hv, he⟩
      · obtain ⟨v, hv, he⟩ := hg.2.1.surjOn ha
        exact ⟨v, Or.inl hv, he⟩
    obtain ⟨v, hv, he⟩ := hpre
    exact ⟨hold, ⟨u, u.origin v⟩, Set.mem_univ _, g, hg, v, hv, rfl, he.symm ▸ ha⟩

/-- On finite maps the untested side-filling requirements in a marked cylinder
are automatic for the entire exploration. -/
theorem finite_holesFilledIn_univ (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart]
    (n : ℕ) (J : Set ℕ) :
    HolesFilledIn (A.explore m n) (fun _ => Set.univ) J := by
  intro i c _ hc
  obtain ⟨u, _, hu, _⟩ := exists_finite_filling (perimeter_pos m) (explore_reachable A m n)
    (List.mem_of_getElem? hc)
  exact ⟨u, Set.mem_univ _, hu⟩

/-- The pointed Boltzmann measure is supported on finite completions. -/
theorem ae_pointedBoltzmann_finiteDart (q : ℕ → ℝ≥0) (ℓ : ℕ) :
    ∀ᵐ p ∂pointedBoltzmannLaw q ℓ, Finite p.map.Dart := by
  apply ae_iff.mpr
  rw [pointedBoltzmannLaw_apply]
  have h (x : allMapClasses ℓ) :
      (∑' _ : {a : (Quotient.out x.val).Vertex // ¬ Finite (Quotient.out x.val).Dart},
        (Quotient.out x.val).weight q) = 0 := by
    let : IsEmpty {a : (Quotient.out x.val).Vertex // ¬ Finite (Quotient.out x.val).Dart} :=
      ⟨fun a => a.property (allMapClasses_out_finite x)⟩
    exact tsum_empty
  simp only [Set.mem_ofPred_eq, h, tsum_zero, ENNReal.zero_div]

/-- The indexed pointed cylinder expressed using the vertex set tested
by the frozen pointed-cycle selector. -/
@[expose] def pointedVisibleCylinder (A : EdgePeelingAlgorithm) {m : BMap} (n : ℕ)
    (j : Fin (A.explore m n).holes.length) : Set PMap :=
  {p | (A.explore m n).Same (A.explore p.map n) ∧
    ∀ c, (A.explore p.map n).holes[j.val]? = some c → p.pt ∈ fillingVertices c}

theorem ae_pointedVisibleCylinder_eq (q : ℕ → ℝ≥0) (ℓ : ℕ) (A : EdgePeelingAlgorithm)
    {m : BMap} (n : ℕ) (j : Fin (A.explore m n).holes.length) :
    pointedVisibleCylinder A n j =ᵐ[pointedBoltzmannLaw q ℓ]
      {p | (A.explore m n).Same (A.explore p.map n) ∧ PointedInHole A n j Set.univ p ∧
        HolesFilledIn (A.explore p.map n) (fun _ => Set.univ) {j.val}} := by
  filter_upwards [ae_pointedBoltzmann_finiteDart q ℓ] with p hp
  let : Finite p.map.Dart := hp
  apply propext
  constructor
  · intro h
    exact ⟨h.1, fun c hc => ((pointedInHole_univ_iff A hc).mpr (h.2 c hc)) c hc,
      finite_holesFilledIn_univ A n _⟩
  · intro h
    exact ⟨h.1, fun c hc => (h.2.1 c hc).1⟩

end GrowthFragmentationMartingales.T68
