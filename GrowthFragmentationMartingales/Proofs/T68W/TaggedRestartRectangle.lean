/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.MarkedDaughterStop

public section

open MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68

private theorem ordinary_filling_prob {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] (n : ℕ)
    (i : Fin (A.explore m n).holes.length) :
    IsProbabilityMeasure (boltzmannLaw q ((A.explore m n).holes[i].length / 2)) := by
  have hi := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)) (List.getElem_mem i.isLt)
  exact N12.boltzmannLaw_prob q hi (partWfull_pos hq hi) (partWfull_ne_top hq hi).lt_top


/-- The infinite stopped restart tests the marked and all ordinary fillings jointly. -/
theorem measure_infinite_markedDaughter_restart_rectangle
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (U : ℕ → Measure BMap) (hU : ∀ k ≥ 1, IsInfiniteBoltzmann q k (U k))
    {ℓ birth slot r n : ℕ} (hℓ : 1 ≤ ℓ)
    {m : BMap} [Finite m.Dart] (hp : m.perimeter = 2*ℓ)
    (j : Fin (layerAlgorithm.explore m n).holes.length)
    {v : BMap} (hv : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore v n))
    (hmark : InfiniteLayerSupport v ∧ infiniteSlot layerAlgorithm v n j.val)
    (hstop : MarkedDaughterStop (fun d => (v.inside d).Infinite) birth slot r n j.val)
    (B : ℕ → Set BMap) (hB : ∀ i, MeasurableSet (B i)) :
    let E (S : ℕ → Set BMap) := {u | u ∈ IndexedFillingEvent (m := m) layerAlgorithm n j
      S ∧
        MarkedDaughterStop (fun d => (u.inside d).Infinite) birth slot r n j.val}
    U ℓ (E B) = U ℓ (E (fun _ => univ)) *
      ∏ i : Fin (layerAlgorithm.explore m n).holes.length,
        if i = j then U ((layerAlgorithm.explore m n).holes[i].length / 2) (B i)
        else boltzmannLaw q ((layerAlgorithm.explore m n).holes[i].length / 2) (B i) := by
  dsimp only
  let A := layerAlgorithm
  let F (S : ℕ → Set BMap) := IndexedFillingEvent (m := m) A n j S
  have he (S : ℕ → Set BMap) :
      U ℓ {u | u ∈ F S ∧ MarkedDaughterStop (fun d => (u.inside d).Infinite) birth slot r n j.val} =
        U ℓ (F S) := by
    apply measure_congr
    filter_upwards [ae_infiniteLayerSupport hq hℓ (hU ℓ hℓ)] with u hu
    apply propext
    refine ⟨And.left,fun h => ⟨h,?_⟩⟩
    have huSlot : InfiniteLayerSupport u ∧ infiniteSlot A u n j.val :=
      ⟨hu,(same_hole_count h.1) ▸ j.isLt,h.2.1⟩
    have V (w : BMap) := valid_of_edgeReachable (perimeter_pos w) (explore_reachable A w n)
    have hh := same_trans (V v) (same_symm (V m) (V v) hv) h.1
    exact ((isMarkedHistoryStop_infiniteDaughter birth slot r).invariant hh hmark huSlot).mp hstop
  rw [he B, he (fun _ => univ)]
  dsimp only [F]
  rw [infiniteBoltzmann_explore_fillings A n j B hq ℓ hp U hU hℓ hB,
    infiniteBoltzmann_explore_fillings A n j (fun _ => univ) hq ℓ hp U hU hℓ
      (fun _ => MeasurableSet.univ)]
  have hone (i : Fin (A.explore m n).holes.length) :
      (if i = j then U ((A.explore m n).holes[i].length / 2) univ
        else boltzmannLaw q ((A.explore m n).holes[i].length / 2) univ) = 1 := by
    by_cases hi : i = j
    · have hpos := hole_halfPerimeter_pos
        (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)) (List.getElem_mem i.isLt)
      rw [ite_eq_left hi]
      exact (hU _ hpos).1.measure_univ
    · rw [ite_eq_right hi]
      exact (ordinary_filling_prob hq A n i).measure_univ
  simp only [hone,Finset.prod_const_one,mul_one]
  rfl

/-- The pointed stopped restart tests the marked and all ordinary fillings jointly. -/
theorem measure_pointed_markedDaughter_restart_rectangle
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ birth slot r n : ℕ} {m : BMap} [Finite m.Dart] (hp : m.perimeter = 2*ℓ)
    (j : Fin (layerAlgorithm.explore m n).holes.length)
    {v : PMap} (hv : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore v.map n))
    (hmark : Finite v.map.Dart ∧ pointedSlot layerAlgorithm v n j.val)
    (hstop : MarkedDaughterStop (fun d => v.pt ∈ fillingVertices d) birth slot r n j.val)
    (D : ℕ → Set BMap) (hD : ∀ i, MeasurableSet (D i)) {B : Set PMap} (hB : PMap.IsIsoInvariant B) :
    let E (C : ℕ → Set BMap) (S : Set PMap) := {u | (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u.map n) ∧
      PointedInHole layerAlgorithm n j.val S u ∧ HolesFilledIn (layerAlgorithm.explore u.map n) C {j.val} ∧
        MarkedDaughterStop (fun d => u.pt ∈ fillingVertices d) birth slot r n j.val}
    pointedBoltzmannLaw q ℓ (E D B) =
      pointedBoltzmannLaw q ℓ (E (fun _ => univ) univ) *
        (pointedBoltzmannLaw q ((layerAlgorithm.explore m n).holes[j].length / 2) B *
          ∏ i : Fin (layerAlgorithm.explore m n).holes.length,
            if i = j then 1 else boltzmannLaw q ((layerAlgorithm.explore m n).holes[i].length / 2) (D i)) := by
  dsimp only
  let A := layerAlgorithm
  let F (C : ℕ → Set BMap) (S : Set PMap) := {u | (A.explore m n).Same (A.explore u.map n) ∧
    PointedInHole A n j.val S u ∧ HolesFilledIn (A.explore u.map n) C {j.val}}
  have he (C : ℕ → Set BMap) (S : Set PMap) :
      pointedBoltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u.map n) ∧
          PointedInHole A n j.val S u ∧ HolesFilledIn (A.explore u.map n) C {j.val} ∧
          MarkedDaughterStop (fun d => u.pt ∈ fillingVertices d) birth slot r n j.val} =
        pointedBoltzmannLaw q ℓ (F C S) := by
    apply measure_congr
    filter_upwards [ae_pointedBoltzmann_finiteDart q ℓ] with u hu
    apply propext
    refine ⟨fun ⟨h,hB,hC,_⟩ => ⟨h,hB,hC⟩,fun ⟨h,hB,hC⟩ => ⟨h,hB,hC,?_⟩⟩
    have ht : PointedInHole A n j.val univ u := by
      intro d hd
      obtain ⟨hm,w,_,hw⟩ := hB d hd
      exact ⟨hm,w,mem_univ _,hw⟩
    have huSlot : Finite u.map.Dart ∧ pointedSlot A u n j.val :=
      ⟨hu,(same_hole_count h) ▸ j.isLt,ht⟩
    have V (w : BMap) := valid_of_edgeReachable (perimeter_pos w) (explore_reachable A w n)
    have hh := same_trans (V v.map) (same_symm (V m) (V v.map) hv) h
    exact ((isMarkedHistoryStop_pointedDaughter birth slot r).invariant hh hmark huSlot).mp hstop
  rw [he D B, he (fun _ => univ) univ]
  dsimp only [F]
  rw [pointedBoltzmannLaw_explore_fillings hq A n ℓ hp D hD B hB j,
    pointedBoltzmannLaw_explore_fillings hq A n ℓ hp (fun _ => univ)
      (fun _ => MeasurableSet.univ) univ (by intro; simp) j]
  have hpos := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)) (List.getElem_mem j.isLt)
  let : IsProbabilityMeasure (pointedBoltzmannLaw q ((A.explore m n).holes[j].length / 2)) :=
    N12.pointedBoltzmannLaw_prob q hpos (partWpt_pos hq hpos) (partWpt_ne_top hq hpos).lt_top
  have hone (i : Fin (A.explore m n).holes.length) :
      boltzmannLaw q ((A.explore m n).holes[i].length / 2) univ = 1 :=
    (ordinary_filling_prob hq A n i).measure_univ
  simp only [measure_univ,hone,ite_self,Finset.prod_const_one,mul_one,mul_assoc]
  rfl

/-- The infinite restart rectangle can test any null-measurable event of
the marked filling, including a further marked history cylinder. -/
theorem measure_infinite_markedDaughter_restart_rectangle_null
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (U : ℕ → Measure BMap) (hU : ∀ k ≥ 1, IsInfiniteBoltzmann q k (U k))
    {ℓ birth slot r n : ℕ} (hℓ : 1 ≤ ℓ)
    {m : BMap} [Finite m.Dart] (hp : m.perimeter = 2*ℓ)
    (j : Fin (layerAlgorithm.explore m n).holes.length)
    {v : BMap} (hv : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore v n))
    (hmark : InfiniteLayerSupport v ∧ infiniteSlot layerAlgorithm v n j.val)
    (hstop : MarkedDaughterStop (fun d => (v.inside d).Infinite) birth slot r n j.val)
    {B : ℕ → Set BMap} (hB : ∀ i, MeasurableSet (B i)) {S : Set BMap}
    (hS : NullMeasurableSet S (U ((layerAlgorithm.explore m n).holes[j].length / 2))) :
    let E (D : ℕ → Set BMap) := {u | u ∈ IndexedFillingEvent (m := m) layerAlgorithm n j D ∧
        MarkedDaughterStop (fun d => (u.inside d).Infinite) birth slot r n j.val}
    U ℓ (E (fun i => if i = j.val then S else B i)) = U ℓ (E (fun _ => univ)) *
      ∏ i : Fin (layerAlgorithm.explore m n).holes.length,
        if i = j then U ((layerAlgorithm.explore m n).holes[i].length / 2) S
        else boltzmannLaw q ((layerAlgorithm.explore m n).holes[i].length / 2) (B i) := by
  intro E
  let L (i : Fin (layerAlgorithm.explore m n).holes.length) :=
    (layerAlgorithm.explore m n).holes[i].length / 2
  let D (R : Set BMap) (i : ℕ) := if i = j.val then R else B i
  let M (R : Set BMap) := U ℓ (E (D R))
  let C := U ℓ (E (fun _ => univ))
  let V (R : Set BMap) := C * ∏ i, if i = j then U (L i) R else boltzmannLaw q (L i) (B i)
  change M S = V S
  have hmono : Monotone M := by
    intro R R' hRR
    apply measure_mono
    rintro u ⟨⟨hs,hi,hf⟩,ht⟩
    refine ⟨⟨hs,hi,?_⟩,ht⟩
    intro i cy hj hcy
    obtain ⟨u',hu',hg⟩ := hf i cy hj hcy
    refine ⟨u',?_,hg⟩
    by_cases h : i = j.val
    · exact by simpa only [D,ite_eq_left h] using hRR (show u' ∈ R from by simpa only [D,ite_eq_left h] using hu')
    · simpa only [D,ite_eq_right h] using hu'
  have he (R : Set BMap) (hR : MeasurableSet R) : M R = V R := by
    have H := measure_infinite_markedDaughter_restart_rectangle hq U hU hℓ hp j hv hmark hstop (D R)
      (fun i => by by_cases hi : i = j.val <;> simp [D,hi,hR,hB])
    change M R = C * _ at H
    rw [H]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i = j
    · subst i
      simp [D,L]
    · have hne : i.val ≠ j.val := fun h => hi (Fin.ext h)
      simp [D,L,hi,hne]
  have hV (R : Set BMap) (hR : R =ᵐ[U (L j)] S) : V R = V S := by
    unfold V
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i = j
    · subst i
      simp only [ite_true,measure_congr hR]
    · simp [hi]
  obtain ⟨R,hRS,hR,heR⟩ := hS.exists_measurable_superset_ae_eq
  obtain ⟨T,hTS,hT,heT⟩ := hS.exists_measurable_subset_ae_eq
  apply le_antisymm
  · exact (hmono hRS).trans_eq ((he R hR).trans (hV R heR))
  · exact ((hV T heT).symm.trans (he T hT).symm).trans_le (hmono hTS)


end GrowthFragmentationMartingales.T68W
