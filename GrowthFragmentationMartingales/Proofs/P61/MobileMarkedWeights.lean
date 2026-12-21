/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P61.MobileMarkedTransport
public import GrowthFragmentationMartingales.Proofs.P61.MarkedTrees
public import GrowthFragmentationMartingales.Proofs.P61.MobileWeights
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

open BGW BGW.PlaneTree
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P61

open scoped Mobile.LabelBridge

-- Adapted from the fringe lookup underlying BGW.RandomMaps.outdegree.
theorem mobileOutdegree_eq_degreeAt {t : PlaneTree} (u : t.Vertex) :
    Mobile.outdegree u = t.degreeAt u.1 := by
  exact (degreeAt_of_fringe (Mobile.fringe_subtree u)).symm

/-- Deleting the degree of one vertex gives the product over the remaining vertices,
also when several of them have the same degree. -/
theorem prod_degree_erase (t : PlaneTree) (u : t.Vertex) (w : ℕ → ℝ≥0∞) :
    ((t.degrees.erase (t.degreeAt u.1)).map w).prod =
      ∏ᶠ v : {v : t.Vertex // v ≠ u}, w (t.degreeAt v.1.1) := by
  classical
  let : Fintype {v : t.Vertex // v ≠ u} := Fintype.ofFinite _
  let d := t.degreeAt
  have hu : u.1 ∈ t.vertices := (mem_vertices_iff t _).2 u.2
  have hdeg : d u.1 ∈ t.degrees := by
    rw [← map_degreeAt_vertices]
    exact List.mem_map.mpr ⟨_, hu, rfl⟩
  have hp := (List.perm_cons_erase hu).map d
  rw [map_degreeAt_vertices, List.map_cons] at hp
  have hp' := ((List.perm_cons_erase hdeg).symm.trans hp).cons_inv
  calc
    _ = (((t.vertices.erase u.1).map d).map w).prod := (hp'.map w).prod_eq
    _ = ∏ x ∈ (t.vertices.erase u.1).toFinset, w (d x) := by
      rw [List.map_map, List.prod_toFinset _ (List.Nodup.erase _ (nodup_vertices t))]
      rfl
    _ = _ := by
      let f : {x // x ∈ (t.vertices.erase u.1).toFinset} ≃ {v : t.Vertex // v ≠ u} :=
        { toFun := fun x => by
            have h := (nodup_vertices t).mem_erase_iff.mp (List.mem_toFinset.mp x.2)
            exact ⟨⟨x.1, (mem_vertices_iff t _).1 h.2⟩, fun hx => h.1 (congrArg Subtype.val hx)⟩
          invFun := fun v => ⟨v.1.1, List.mem_toFinset.mpr ((nodup_vertices t).mem_erase_iff.mpr
            ⟨fun hx => v.2 (Subtype.ext hx), (mem_vertices_iff t _).2 v.1.2⟩)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [finprod_eq_prod_of_fintype, ← Finset.prod_coe_sort, ← f.prod_comp]
      rfl

private theorem shapeMass_at_internal (q : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < k) :
    shapeMass q k = (Nat.card (Mobile.LabelBridge k) : ℝ≥0∞) * (q k : ℝ≥0∞) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [shapeMass, BGW.RandomMaps.card_labelBridge hk, Mobile.card_labelBridge hk]

private theorem labelBridge_card_eq (k : ℕ) (hk : 0 < k) :
    Nat.card (Mobile.LabelBridge k) = Nat.card (BGW.RandomMaps.LabelBridge k) := by
  rw [Mobile.card_labelBridge hk, BGW.RandomMaps.card_labelBridge hk]

/-- Summing the bridge choices at an internal vertex preserves the bridge factor
at the marked vertex and multiplies the other face weights by their bridge factors. -/
theorem marked_bridge_product (q : ℕ → ℝ≥0) (t : PlaneTree) (ℓ : ℕ)
    (u : Mobile.InternalVertex t) (hu : Mobile.outdegree u.1 = ℓ) :
    (Nat.card (Mobile.BridgeChoices t) : ℝ≥0∞) *
        (∏ᶠ v : {v : Mobile.InternalVertex t // v ≠ u}, (q (Mobile.outdegree v.1.1) : ℝ≥0∞)) =
      (Nat.card (BGW.RandomMaps.LabelBridge ℓ) : ℝ≥0∞) *
        ((t.degrees.erase ℓ).map (shapeMass q)).prod := by
  classical
  let : Fintype (Mobile.InternalVertex t) := Fintype.ofFinite _
  let : Fintype {v : t.Vertex // v ≠ u.1} := Fintype.ofFinite _
  have hb : (0 : ℕ) < ℓ := hu ▸ u.2
  let B (v : Mobile.InternalVertex t) := (Nat.card (Mobile.LabelBridge (Mobile.outdegree v.1)) : ℝ≥0∞)
  have hc : (Nat.card (Mobile.BridgeChoices t) : ℝ≥0∞) = ∏ v, B v := by
    rw [Mobile.BridgeChoices, Nat.card_pi, Nat.cast_prod]
  have hB : (∏ v, B v) = B u * ∏ᶠ v : {v // v ≠ u}, B v.1 := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne B u]
    congr 1
    exact (finprod_eq_prod_of_fintype (fun v : {v // v ≠ u} => B v.1)).symm
  rw [hc, hB, mul_assoc, ← finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
  have hℓ : B u = (Nat.card (BGW.RandomMaps.LabelBridge ℓ) : ℝ≥0∞) := by
    dsimp [B]
    rw [hu, labelBridge_card_eq ℓ hb]
  rw [hℓ]
  congr 1
  have hp (v : {v : Mobile.InternalVertex t // v ≠ u}) :
      B v.1 * (q (Mobile.outdegree v.1.1) : ℝ≥0∞) = shapeMass q (Mobile.outdegree v.1.1) :=
    (shapeMass_at_internal q v.1.2).symm
  simp_rw [hp]
  have hdeg : t.degreeAt u.1.1 = ℓ := (mobileOutdegree_eq_degreeAt u.1).symm.trans hu
  rw [← hdeg, prod_degree_erase, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  let e : {v : Mobile.InternalVertex t // v ≠ u} ≃
      {v : {v : t.Vertex // v ≠ u.1} // 0 < Mobile.outdegree v.1} :=
    { toFun := fun v => ⟨⟨v.1.1, fun h => v.2 (Subtype.ext h)⟩, v.1.2⟩
      invFun := fun v => ⟨⟨v.1.1, v.2⟩, fun h => v.1.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f (v : {v : t.Vertex // v ≠ u.1}) := shapeMass q (Mobile.outdegree v.1)
  simp_rw [← mobileOutdegree_eq_degreeAt]
  change (∏ v : {v : Mobile.InternalVertex t // v ≠ u}, f (e v).1) = ∏ v, f v
  rw [e.prod_comp (fun v => f v.1)]
  calc
    _ = ∏ v ∈ Finset.univ.filter (fun v => 0 < Mobile.outdegree v.1), f v := by
      symm
      exact Finset.prod_subtype _ (fun _ => by simp) _
    _ = _ := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro v _
      split
      · rfl
      · rename_i h
        have h0 : Mobile.outdegree v.1 = 0 := by omega
        simp [f, h0, shapeMass]

/-- Face-marking weight of a labelled mobile. Its labels only determine its multiplicity. -/
noncomputable def mobileMarkedTerm (q : ℕ → ℝ≥0) (ℓ : ℕ) {t : PlaneTree}
    (u : Mobile.InternalVertex t) : ℝ≥0∞ :=
  if Mobile.outdegree u.1 = ℓ then
    ∏ᶠ v : {v : Mobile.InternalVertex t // v ≠ u}, (q (Mobile.outdegree v.1.1) : ℝ≥0∞)
  else 0

/-- After summing the labels and sign of a fixed shape, DFS enumeration gives the
marked degree-word weight of that shape. -/
theorem sum_mobileMarkedTerm_shape (q : ℕ → ℝ≥0) (ℓ m j : ℕ)
    (hℓ : 0 < ℓ) (s : {t : PlaneTree // t.size = m + 1 ∧ t.degreeCount 0 = j}) :
    (Nat.card (Mobile.BridgeChoices s.1) : ℝ≥0∞) *
        (∑' u : Mobile.InternalVertex s.1, mobileMarkedTerm q ℓ u) =
      (Nat.card (BGW.RandomMaps.LabelBridge ℓ) : ℝ≥0∞) *
        ∑' i : Fin (m + 1), markedTreeWeight (shapeMass q) ℓ j (⟨s.1, s.2.1⟩, i) := by
  classical
  let t := s.1
  let e : Fin (m + 1) ≃ t.Vertex := (finCongr s.2.1.symm).trans t.dfsEquiv
  let D (v : t.Vertex) := Mobile.outdegree v
  let F (v : t.Vertex) := if D v = ℓ then ((t.degrees.erase ℓ).map (shapeMass q)).prod else 0
  have hp (u : Mobile.InternalVertex t) :
      (Nat.card (Mobile.BridgeChoices t) : ℝ≥0∞) * mobileMarkedTerm q ℓ u =
        (Nat.card (BGW.RandomMaps.LabelBridge ℓ) : ℝ≥0∞) * F u.1 := by
    by_cases h : D u.1 = ℓ
    · have h' : Mobile.outdegree u.1 = ℓ := h
      simpa only [mobileMarkedTerm, F, ite_eq_left h, ite_eq_left h'] using marked_bridge_product q t ℓ u h
    · simp [mobileMarkedTerm, F, D, h]
  rw [← ENNReal.tsum_mul_left, tsum_congr hp, ENNReal.tsum_mul_left]
  congr 1
  calc
    (∑' u : Mobile.InternalVertex t, F u.1) = ∑' v : t.Vertex, F v := by
      change (∑' u : {v : t.Vertex | 0 < D v}, F u.1) = _
      rw [tsum_subtype]
      apply tsum_congr
      intro v
      by_cases h : v ∈ {v | 0 < D v}
      · exact Set.indicator_of_mem h F
      · rw [Set.indicator_of_notMem h]
        change ¬0 < D v at h
        have hn : D v ≠ ℓ := by omega
        simp [F, hn]
    _ = _ := by
      rw [← e.tsum_eq]
      apply tsum_congr
      intro i
      rw [markedTreeWeight_eq_erase]
      have hD : D (e i) = t.degreeAt (e i).1 := mobileOutdegree_eq_degreeAt _
      simp only [F, hD]
      change (if t.degreeAt (e i).1 = ℓ then ((t.degrees.erase ℓ).map (shapeMass q)).prod else 0) =
        if t.degreeAt (e i).1 = ℓ ∧ t.degreeCount 0 = j then
          ((t.degrees.erase ℓ).map (shapeMass q)).prod else 0
      exact if_congr (and_iff_left (show t.degreeCount 0 = j from s.2.2)).symm rfl rfl

/-- Summing over the local bridge choices contributes their cardinality and a
factor two for the sign. -/
theorem sum_labelled_mobile_marks (q : ℕ → ℝ≥0) (ℓ m j : ℕ) (hℓ : 0 < ℓ) :
    (∑' x : Mobile.OrientedLabelledMobileCell (m + 1) j,
      ∑' u : Mobile.InternalVertex x.1.1.tree, mobileMarkedTerm q ℓ u) =
      2 * (Nat.card (BGW.RandomMaps.LabelBridge ℓ) : ℝ≥0∞) *
        ∑' T : MarkedTree m, markedTreeWeight (shapeMass q) ℓ j T := by
  classical
  let S := {t : PlaneTree // t.size = m + 1 ∧ t.degreeCount 0 = j}
  let W (s : S) := ∑' u : Mobile.InternalVertex s.1, mobileMarkedTerm q ℓ u
  let e := Mobile.bridgeSignEquiv (m + 1) j
  rw [← e.tsum_eq, ENNReal.tsum_sigma']
  change (∑' s : S, ∑' _ : Mobile.BridgeChoices s.1 × Bool, W s) = _
  have hs (s : S) : (∑' _ : Mobile.BridgeChoices s.1 × Bool, W s) =
      2 * ((Nat.card (Mobile.BridgeChoices s.1) : ℝ≥0∞) * W s) := by
    let : Fintype (Mobile.InternalVertex s.1) := Fintype.ofFinite _
    let : Finite (Mobile.BridgeChoices s.1) :=
      inferInstanceAs (Finite (∀ u : Mobile.InternalVertex s.1, Mobile.LabelBridge (Mobile.outdegree u.1)))
    let : Fintype (Mobile.BridgeChoices s.1 × Bool) := Fintype.ofFinite _
    rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.cast_mul,
      Nat.cast_ofNat, mul_comm _ (2 : ℝ≥0∞), mul_assoc]
  simp_rw [hs, show ∀ s : S, (Nat.card (Mobile.BridgeChoices s.1) : ℝ≥0∞) * W s =
      (Nat.card (BGW.RandomMaps.LabelBridge ℓ) : ℝ≥0∞) *
        ∑' i : Fin (m + 1), markedTreeWeight (shapeMass q) ℓ j (⟨s.1, s.2.1⟩, i)
      from sum_mobileMarkedTerm_shape q ℓ m j hℓ, ENNReal.tsum_mul_left]
  let P := {t : PlaneTree // t.size = m + 1}
  let R : Set P := {t | t.1.degreeCount 0 = j}
  let E : S ≃ R :=
    { toFun := fun s => ⟨⟨s.1, s.2.1⟩, s.2.2⟩
      invFun := fun s => ⟨s.1.1, s.1.2, s.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f (t : P) := ∑' i : Fin (m + 1), markedTreeWeight (shapeMass q) ℓ j (t, i)
  have he : (∑' s : S, ∑' i : Fin (m + 1), markedTreeWeight (shapeMass q) ℓ j (⟨s.1, s.2.1⟩, i)) =
      ∑' t : P, f t := by
    change (∑' s : S, f (E s).1) = _
    rw [E.tsum_eq (fun t => f t.1), tsum_subtype]
    apply tsum_congr
    intro t
    by_cases h : t ∈ R
    · exact Set.indicator_of_mem h f
    · rw [Set.indicator_of_notMem h]
      symm
      exact ENNReal.tsum_eq_zero.mpr fun i => ite_eq_right (fun hs => h hs.2)
  rw [he, ← ENNReal.tsum_prod' (f := fun T : MarkedTree m => markedTreeWeight (shapeMass q) ℓ j T)]
  ac_rfl


end GrowthFragmentationMartingales.P61
