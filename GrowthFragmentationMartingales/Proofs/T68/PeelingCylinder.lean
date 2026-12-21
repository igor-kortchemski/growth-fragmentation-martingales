/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.FiniteEquiv
public import GrowthFragmentationMartingales.Proofs.P63.PointedMass
public import GrowthFragmentationMartingales.Proofs.T68.TurnGeometry

@[expose] public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles GrowthFragmentationMartingales.P63
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68

/-- The probability of a finite explored state under the ordinary Boltzmann law. -/
noncomputable def cylinderMass (q : ℕ → ℝ≥0) (ℓ : ℕ) (A : EdgePeelingAlgorithm)
    (m : BMap) (n : ℕ) : ℝ≥0∞ :=
  boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n)}

noncomputable def holeProduct {D : Type*} (q : ℕ → ℝ≥0) (l : List (List D)) : ℝ≥0∞ :=
  (l.map fun c => partWfull q (c.length / 2)).prod

private theorem cylinderMass_eq (q : ℕ → ℝ≥0) {ℓ : ℕ} (A : EdgePeelingAlgorithm)
    {m : BMap} [Finite m.Dart] (hp : m.perimeter = 2 * ℓ) (n : ℕ) :
    cylinderMass q ℓ A m n =
      tildeWeight q (A.explore m n) / partWfull q ℓ * holeProduct q (A.explore m n).holes := by
  rw [cylinderMass, boltzmannLaw_explore A n ℓ q hp, holeProduct, ← List.ofFn_getElem_eq_map,
    List.prod_ofFn]
  rfl

/-- The initial exploration cylinder has the full ordinary mass. -/
theorem cylinderMass_zero {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] {ℓ : ℕ}
    (hp : m.perimeter = 2 * ℓ) : cylinderMass q ℓ A m 0 = 1 := by
  have hℓ : 0 < ℓ := by have H := perimeter_pos m; omega
  have hlen : m.boundary.length / 2 = ℓ := by
    rw [length_boundary, hp]
    omega
  rw [cylinderMass_eq q A hp]
  change tildeWeight q (WithHoles.start m.toRootedMap) / partWfull q ℓ *
    holeProduct q [m.boundary] = 1
  have hw : tildeWeight q (WithHoles.start m.toRootedMap) = 1 := by
    simp [tildeWeight, WithHoles.start]
  simp only [hw, holeProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hlen]
  exact ENNReal.div_mul_cancel (partWfull_pos hq hℓ).ne' (partWfull_ne_top hq hℓ)

noncomputable def discoveryWeight (q : ℕ → ℝ≥0) {m : BMap}
    (e : WithHoles m.toRootedMap) (d : m.Dart) : ℝ≥0∞ :=
  open Classical in
  if m.leftFace d ∈ e.faces then 1 else q (m.faceDeg (m.leftFace d) / 2)

private theorem tildeWeight_peel (q : ℕ → ℝ≥0) {m : BMap} [Finite m.Dart]
    {e : WithHoles m.toRootedMap} (hv : Valid e) (d : m.Dart) :
    tildeWeight q (edgePeel e d) = discoveryWeight q e d * tildeWeight q e := by
  classical
  by_cases hd : m.leftFace d ∈ e.faces
  · have hh : (edgePeel e d).faces = e.faces := insert_eq_of_mem hd
    simp [tildeWeight, discoveryWeight, hd, hh]
  · have hne : m.leftFace d ≠ m.externalFace := fun h => hd (h.symm ▸ hv.external)
    have hset : {F | F ∈ (edgePeel e d).faces ∧ F ≠ m.externalFace} =
        insert (m.leftFace d) {F | F ∈ e.faces ∧ F ≠ m.externalFace} := by
      ext F
      change (F ∈ insert (m.leftFace d) e.faces ∧ F ≠ m.externalFace) ↔ _
      simp only [mem_insert_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨rfl | h, he⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, he⟩
      · rintro (rfl | ⟨h, he⟩)
        · exact ⟨Or.inl rfl, hne⟩
        · exact ⟨Or.inr h, he⟩
    let : Finite m.Face := inferInstanceAs (Finite (Quotient _))
    simp only [tildeWeight, discoveryWeight, ite_eq_right hd]
    change (∏ᶠ F ∈ {F | F ∈ (edgePeel e d).faces ∧ F ≠ m.externalFace},
      (q (m.faceDeg F / 2) : ℝ≥0∞)) = _
    rw [hset, finprod_mem_insert _ (fun h => hd h.1) (Set.toFinite _)]
    rfl

theorem holes_peel_at {m : BMap} {e : WithHoles m.toRootedMap}
    (hf : Frontier e) {d : m.Dart} {l r : List (List m.Dart)} {c : List m.Dart}
    (hc : e.holes = l ++ c :: r) (hd : d ∈ c) :
    (edgePeel e d).holes = l ++ peelHole e.faces d (after d c) ++ r := by
  classical
  have hn : (l.flatten ++ c ++ r.flatten).Nodup := by
    simpa only [hc, List.flatten_append, List.flatten_cons, List.append_assoc] using hf.nodup
  have h₁ := List.nodup_append'.mp hn
  have h₂ := List.nodup_append'.mp h₁.1
  have hl : d ∉ l.flatten := fun h => List.disjoint_left.mp h₂.2.2 h hd
  have hr : d ∉ r.flatten := fun h => List.disjoint_left.mp h₁.2.2 (List.mem_append_right _ hd) h
  have unchanged (p : List (List m.Dart)) (hp : d ∉ p.flatten) :
      p.flatMap (fun b => if d ∈ b then peelHole e.faces d (after d b) else [b]) = p := by
    induction p with
    | nil => rfl
    | cons b p ih =>
      rw [List.flatten_cons, List.mem_append, not_or] at hp
      simp only [List.flatMap_cons, ite_eq_right hp.1, List.singleton_append, ih hp.2]
  change e.holes.flatMap _ = _
  rw [hc, List.flatMap_append, List.flatMap_cons, ite_eq_left hd,
    unchanged l hl, unchanged r hr, List.append_assoc]

/-- Proposition 6.3 gives the one-step ordinary cylinder factor without
division by the probability of the old cylinder. -/
theorem cylinderMass_succ_factor {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {m : BMap} [Finite m.Dart] (A : EdgePeelingAlgorithm) {ℓ n : ℕ} (hp : m.perimeter = 2 * ℓ)
    {d : m.Dart} (hd : A.next m (A.explore m n) = some d)
    {l r : List (List m.Dart)} {cy : List m.Dart}
    (hc : (A.explore m n).holes = l ++ cy :: r) (hm : d ∈ cy) :
    cylinderMass q ℓ A m (n + 1) = cylinderMass q ℓ A m n *
      (discoveryWeight q (A.explore m n) d *
        holeProduct q (peelHole (A.explore m n).faces d (after d cy)) /
        partWfull q (cy.length / 2)) := by
  let e := A.explore m n
  let v := cy.length / 2
  have hv := valid_of_edgeReachable (P63.perimeter_pos m) (explore_reachable A m n)
  have hf := frontier_of_reachable (P63.perimeter_pos m) (explore_reachable A m n)
  have hvpos : 0 < v := hole_halfPerimeter_pos hf (by rw [hc]; exact List.mem_append_right _ (List.mem_cons_self ..))
  have hs : A.explore m (n + 1) = edgePeel e d := by
    rw [EdgePeelingAlgorithm.explore, hd]
  rw [cylinderMass_eq q A hp (n + 1), cylinderMass_eq q A hp n, hs,
    tildeWeight_peel q hv, holes_peel_at hf hc hm]
  unfold holeProduct
  rw [show e.holes = l ++ cy :: r from hc]
  simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
  have hw₀ : partWfull q v ≠ 0 := (partWfull_pos hq hvpos).ne'
  have hwt : partWfull q v ≠ ⊤ := partWfull_ne_top hq hvpos
  simp only [div_eq_mul_inv]
  have hh : partWfull q (cy.length / 2) * (partWfull q (cy.length / 2))⁻¹ = 1 :=
    ENNReal.mul_inv_cancel hw₀ hwt
  generalize hW : partWfull q (cy.length / 2) = W at hh ⊢
  let L := (discoveryWeight q e d * tildeWeight q e * (partWfull q ℓ)⁻¹) *
    ((l.map fun c => partWfull q (c.length / 2)).prod *
      (((peelHole e.faces d (after d cy)).map fun c => partWfull q (c.length / 2)).prod *
        (r.map fun c => partWfull q (c.length / 2)).prod))
  calc
    _ = L := by dsimp [L, e]; ac_rfl
    _ = L * (W * W⁻¹) := by rw [hh, mul_one]
    _ = _ := by dsimp [L, e]; ac_rfl

end GrowthFragmentationMartingales.T68
