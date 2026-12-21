/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.InfiniteFixedFillings
public import GrowthFragmentationMartingales.Proofs.P63.PointedLaw

public section

open Set Function MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68

variable (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] (n : ℕ)

noncomputable def defaultClass (i : Fin (A.explore m n).holes.length) :
    allMapClasses ((A.explore m n).holes[i].length / 2) :=
  cutClass (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n))
    (List.getElem_mem i.isLt)

/-- One coordinate is fixed at an arbitrary reference class. Its value has no
effect on any event specifying just the other fillings. -/
abbrev SideClasses (j : Fin (A.explore m n).holes.length) :=
  (i : Fin (A.explore m n).holes.length) →
    {a : allMapClasses ((A.explore m n).holes[i].length / 2) //
      i = j → a = defaultClass A n i}

instance (j : Fin (A.explore m n).holes.length) : Countable (SideClasses A n j) := by
  let : ∀ i : Fin (A.explore m n).holes.length, Countable
      (allMapClasses ((A.explore m n).holes[i].length / 2)) := fun i => countable_allMapClasses _
  infer_instance

private abbrev fullTuple {j : Fin (A.explore m n).holes.length}
    (z : SideClasses A n j) : FillingTuple (m := m) A n := fun i => (z i).val

/-- Summing over the other fillings leaves the product of their ordinary
partition functions. -/
theorem sum_sideClasses (q : ℕ → ℝ≥0) (j : Fin (A.explore m n).holes.length) :
    (∑' z : SideClasses A n j, ∏ i ∈ Finset.univ.erase j, (Quotient.out (z i).val.val).weight q) =
      ∏ i : Fin (A.explore m n).holes.length,
        if i = j then 1 else partWfull q ((A.explore m n).holes[i].length / 2) := by
  let k (i : Fin (A.explore m n).holes.length) := (A.explore m n).holes[i].length / 2
  let w (i : Fin (A.explore m n).holes.length)
      (a : {a : allMapClasses (k i) // i = j → a = defaultClass A n i}) : ℝ≥0∞ :=
    if i = j then 1 else (Quotient.out a.val.val).weight q
  have hw (z : SideClasses A n j) :
      (∏ i ∈ Finset.univ.erase j, (Quotient.out (z i).val.val).weight q) =
        ∏ i, w i (z i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => w i (z i)) (Finset.mem_univ j)]
    simp only [w, ite_true, one_mul]
    exact Finset.prod_congr rfl fun i hi => (ite_eq_right (Finset.mem_erase.mp hi).1).symm
  simp only [hw]
  rw [tsum_fin_product]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i = j
  · subst i
    let a : {a : allMapClasses (k j) // j = j → a = defaultClass A n j} :=
      ⟨defaultClass A n j, fun _ => rfl⟩
    let : Unique {a : allMapClasses (k j) // j = j → a = defaultClass A n j} :=
      ⟨⟨a⟩, fun b => Subtype.ext (b.property rfl)⟩
    simp only [w, ite_true, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  · have hk : 0 < k i := hole_halfPerimeter_pos
      (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n))
      (List.getElem_mem i.isLt)
    let E : {a : allMapClasses (k i) // i = j → a = defaultClass A n i} ≃ allMapClasses (k i) :=
      ⟨Subtype.val, fun a => ⟨a, fun h => (hi h).elim⟩, fun _ => rfl, fun _ => rfl⟩
    simp only [w, hi, ite_false]
    rw [partWfull_eq_tsum q hk]
    exact E.tsum_eq (fun a => (Quotient.out a.val).weight q)

private def sector {j : Fin (A.explore m n).holes.length} (z : SideClasses A n j) : Set BMap :=
  FixedFillingEvent A m n {j.val} (tupleRep A n (fullTuple A n z)) ∩
    {u : BMap | Infinite u.Dart}

private theorem finite_interior {u t : BMap} [Finite t.Dart] {c : List u.Dart}
    (h : IsFilling c t.toRootedMap) : (u.toRootedMap.inside c).Finite := by
  obtain ⟨f, hf⟩ := h
  apply (Set.finite_range (fun d => u.leftFace (f d))).subset
  intro g hg
  have hp : u.leftFace g.out ∈ u.toRootedMap.inside c := by
    rwa [show u.leftFace g.out = g from Quotient.out_eq g]
  obtain ⟨a, _, ha⟩ := hf.2.1.surjOn hp
  exact ⟨a, (congrArg u.leftFace ha).trans (Quotient.out_eq g)⟩

private theorem sector_pairwise :
    Pairwise (Disjoint on fun a : Σ j, SideClasses (m := m) A n j => sector A n a.2) := by
  rintro ⟨j, z⟩ ⟨k, y⟩ hne
  refine disjoint_left.mpr fun u hu hv => hne ?_
  have hsame := hu.1.1
  have lookup (i : Fin (A.explore m n).holes.length) :
      ∃ c ∈ (A.explore u n).holes, (A.explore u n).holes[i.val]? = some c := by
    have hi : i.val < (A.explore u n).holes.length := (same_hole_count hsame) ▸ i.isLt
    exact ⟨_, List.getElem_mem hi, List.getElem?_eq_getElem hi⟩
  have hjk : j = k := by
    by_contra hij
    obtain ⟨c, _, hc⟩ := lookup j
    let t := tupleRep A n (fullTuple A n y) j.val
    let : Finite t.Dart := tupleRep_finite A n _ _
    have hfill : IsFilling c t.toRootedMap :=
      hv.1.2 j.val c (fun h => hij (Fin.ext h)) hc
    exact (infinite_inside_of_fixedFillingEvent A n _ (tupleRep_finite A n _) j hu.1 hu.2 c hc)
      (finite_interior hfill)
  subst k
  congr 1
  funext i
  apply Subtype.ext
  by_cases hi : i = j
  · exact ((z i).property hi).trans ((y i).property hi).symm
  · obtain ⟨c, hm, hc⟩ := lookup i
    have hn : i.val ∉ ({j.val} : Set ℕ) := fun h => hi (Fin.ext h)
    have hz := hu.1.2 i.val c hn hc
    have hy := hv.1.2 i.val c hn hc
    rw [tupleRep_fin A n _ i] at hz hy
    have hne := (valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u n)).nonempty c hm
    exact Subtype.ext ((Quotient.out_eq _).symm.trans <|
      (Quotient.sound (filling_unique hne hz hy)).trans (Quotient.out_eq _))

private theorem nullMeasurableSet_sector {j : Fin (A.explore m n).holes.length}
    (z : SideClasses A n j) {q : ℕ → ℝ≥0} {ℓ : ℕ} {μ : Measure BMap}
    (hμ : IsInfiniteBoltzmann q ℓ μ) : NullMeasurableSet (sector A n z) μ := by
  obtain ⟨R, hR⟩ := fixedFillingEvent_ball_invariant A m n {j.val}
    (tupleRep A n (fullTuple A n z)) (tupleRep_finite A n _)
  have he : {u : BMap | Infinite u.Dart} = {u : BMap | Finite u.Dart}ᶜ := by
    ext u
    exact not_finite_iff_infinite.symm
  exact (measurableSet_of_ball_invariant R hR).nullMeasurableSet.inter
    (he.symm ▸ (NullMeasurableSet.of_null (infiniteBoltzmann_finiteDart_null hμ)).compl)

/-- The cylinder on which the indexed hole is infinite and all other fillings
are finite, summed over every choice of finite side fillings. -/
def infiniteMarkedSector (j : Fin (A.explore m n).holes.length) : Set BMap :=
  ⋃ z : SideClasses A n j, sector A n z

theorem measure_infiniteMarkedSector {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hp : m.perimeter = 2 * ℓ) {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ)
    (j : Fin (A.explore m n).holes.length) :
    μ (infiniteMarkedSector A n j) =
      ENNReal.ofReal ((tildeWeight q (A.explore m n)).toReal *
        (hUp ((A.explore m n).holes[j].length / 2) *
          γ ^ (-(((A.explore m n).holes[j].length / 2 : ℕ) : ℤ)) /
          (hUp ℓ * γ ^ (-(ℓ : ℤ))))) *
      ∏ i : Fin (A.explore m n).holes.length,
        if i = j then 1 else partWfull q ((A.explore m n).holes[i].length / 2) := by
  have hd : Pairwise (Disjoint on fun z : SideClasses (m := m) A n j => sector A n z) :=
    fun z y h => sector_pairwise A n (i := ⟨j, z⟩) (j := ⟨j, y⟩)
      (fun he => h (eq_of_heq (Sigma.mk.inj_iff.mp he).2))
  have hk (i : Fin (A.explore m n).holes.length) : 0 < (A.explore m n).holes[i].length / 2 :=
    hole_halfPerimeter_pos (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n))
      (List.getElem_mem i.isLt)
  have hγ := hq.2.2.1
  have hℓ : 0 < ℓ := by have H := perimeter_pos m; omega
  have hae : ∀ᵐ u : BMap ∂μ, Infinite u.Dart :=
    (ae_iff.mpr (by simpa only [not_not] using infiniteBoltzmann_finiteDart_null hμ) :
      ∀ᵐ u : BMap ∂μ, ¬ Finite u.Dart).mono
      (fun _ hu => not_finite_iff_infinite.mp hu)
  rw [infiniteMarkedSector, measure_iUnion₀ (hd.mono fun _ _ h => h.aedisjoint)
    (fun z => nullMeasurableSet_sector A n z hμ)]
  have he (z : SideClasses A n j) :
      μ (sector A n z) =
        μ (FixedFillingEvent A m n {j.val} (tupleRep A n (fullTuple A n z))) := by
    apply measure_congr
    filter_upwards [hae] with u hu
    exact propext ⟨And.left, fun h => ⟨h, hu⟩⟩
  simp only [he, infiniteBoltzmann_fixedFillingEvent hq A n ℓ hp hμ]
  have hpos : 0 ≤ (tildeWeight q (A.explore m n)).toReal *
      (hUp ((A.explore m n).holes[j].length / 2) *
        γ ^ (-(((A.explore m n).holes[j].length / 2 : ℕ) : ℤ)) /
        (hUp ℓ * γ ^ (-(ℓ : ℤ)))) :=
    mul_nonneg ENNReal.toReal_nonneg (div_nonneg
      (mul_nonneg (hUp_pos (hk j)).le (by positivity)) (mul_nonneg (hUp_pos hℓ).le (by positivity)))
  simp only [ENNReal.ofReal_mul hpos]
  have htop (z : SideClasses A n j) :
      (∏ i ∈ Finset.univ.erase j, (Quotient.out (z i).val.val).weight q) ≠ ⊤ := by
    apply ENNReal.prod_ne_top
    intro i _
    apply ne_top_of_le_ne_top (partWfull_ne_top hq (hk i))
    rw [partWfull_eq_tsum q (hk i)]
    exact ENNReal.le_tsum (f := fun a => (Quotient.out a.val).weight q) (z i).val
  simp only [fullTuple, ENNReal.ofReal_toReal (htop _)]
  rw [ENNReal.tsum_mul_left, sum_sideClasses]

private theorem fUp_eq_disk (q : ℕ → ℝ≥0) (γ : ℝ) (k : ℕ) :
    fUp q γ k = (hUp k * γ ^ (-(k : ℤ))) / (partWfull q k).toReal := by
  rw [fUp, zpow_neg, zpow_natCast]
  ring

theorem fUp_positive {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {k : ℕ} (hk : 0 < k) : 0 < fUp q γ k := by
  have hγ := hq.2.2.1
  rw [fUp_eq_disk]
  exact div_pos (mul_pos (hUp_pos hk) (by positivity))
    (ENNReal.toReal_pos (partWfull_pos hq hk).ne' (partWfull_ne_top hq hk))

/-- The selected infinite hole changes the ordinary exploration cylinder
by the ratio of the two harmonic weights. -/
theorem measure_infiniteMarkedSector_eq_ordinary_mul
    {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hp : m.perimeter = 2 * ℓ) {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ)
    (j : Fin (A.explore m n).holes.length) :
    μ (infiniteMarkedSector A n j) =
      ENNReal.ofReal (fUp q γ ((A.explore m n).holes[j].length / 2) / fUp q γ ℓ) *
      boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n)} := by
  let e := A.explore m n
  let L (i : Fin e.holes.length) := e.holes[i].length / 2
  let W := partWfull q
  let C (k : ℕ) := hUp k * γ ^ (-(k : ℤ))
  let t := tildeWeight q e
  have hγ := hq.2.2.1
  have hp0 : 0 < ℓ := by have H := perimeter_pos m; omega
  have hk (i : Fin e.holes.length) : 0 < L i :=
    hole_halfPerimeter_pos (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n))
      (List.getElem_mem i.isLt)
  have hc : 0 < C ℓ := mul_pos (hUp_pos hp0) (by positivity)
  have hW {k : ℕ} (h : 0 < k) : 0 < (W k).toReal :=
    ENNReal.toReal_pos (partWfull_pos hq h).ne' (partWfull_ne_top hq h)
  let S : ℝ≥0∞ := ∏ i : Fin e.holes.length, if i = j then 1 else W (L i)
  have hs : S ≠ ⊤ := by
    refine ENNReal.prod_ne_top fun i _ => ?_
    split_ifs
    · exact ENNReal.one_ne_top
    · exact partWfull_ne_top hq (hk i)
  have hprod : (∏ i : Fin e.holes.length, W (L i)) = W (L j) * S := by
    rw [mul_prod_eq_prod_mul_at j]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i = j <;> simp [h]
  rw [measure_infiniteMarkedSector A n hq hp hμ, boltzmannLaw_explore A n ℓ q hp]
  change ENNReal.ofReal (t.toReal * (C (L j) / C ℓ)) * S =
    ENNReal.ofReal (fUp q γ (L j) / fUp q γ ℓ) * (t / W ℓ * ∏ i, W (L i))
  rw [hprod]
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.div_ne_top (tildeWeight_ne_top q e) (partWfull_pos hq hp0).ne')
        (ENNReal.mul_ne_top (partWfull_ne_top hq (hk j)) hs)))).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (mul_nonneg ENNReal.toReal_nonneg (div_nonneg (mul_nonneg (hUp_pos (hk j)).le (by positivity)) hc.le)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (fUp_positive hq (hk j)).le
      (fUp_positive hq hp0).le)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, fUp_eq_disk]
  change t.toReal * (C (L j) / C ℓ) * S.toReal =
    (C (L j) / (W (L j)).toReal / (C ℓ / (W ℓ).toReal)) *
      (t.toReal / (W ℓ).toReal * ((W (L j)).toReal * S.toReal))
  field_simp [hc.ne', (hW hp0).ne', (hW (hk j)).ne']

private theorem infiniteMarkedSector_subset (j : Fin (A.explore m n).holes.length) :
    infiniteMarkedSector A n j ⊆ {u | (A.explore m n).Same (A.explore u n)} := by
  intro u hu
  obtain ⟨z, hz⟩ := mem_iUnion.mp hu
  exact hz.1.1

/-- Almost every completion of an exploration cylinder belongs to one of the
marked sectors. The disjoint union is determined by the unique infinite hole
and the classes of all finite side fillings. -/
theorem ae_infiniteMarkedSector_cover {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hp : m.perimeter = 2 * ℓ) {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ) :
    (⋃ j : Fin (A.explore m n).holes.length, infiniteMarkedSector A n j) =ᵐ[μ]
      {u | (A.explore m n).Same (A.explore u n)} := by
  let V := ⋃ a : Σ j, SideClasses (m := m) A n j, sector A n a.2
  let E : Set BMap := {u | (A.explore m n).Same (A.explore u n)}
  have hV : V = ⋃ j : Fin (A.explore m n).holes.length, infiniteMarkedSector A n j :=
    iUnion_sigma _
  have hsub : V ⊆ E := by
    rw [hV]
    exact iUnion_subset fun _ => infiniteMarkedSector_subset A n _
  have hnm : NullMeasurableSet V μ :=
    .iUnion fun a => nullMeasurableSet_sector A n a.2 hμ
  have hℓ : 0 < ℓ := by have H := perimeter_pos m; omega
  have hk (i : Fin (A.explore m n).holes.length) : 0 < (A.explore m n).holes[i].length / 2 :=
    hole_halfPerimeter_pos (frontier_of_reachable (perimeter_pos m) (explore_reachable A m n))
      (List.getElem_mem i.isLt)
  have hm : μ V = μ E := by
    rw [measure_iUnion₀ ((sector_pairwise (m := m) A n).mono fun _ _ h => h.aedisjoint)
      (fun a => nullMeasurableSet_sector A n a.2 hμ), ENNReal.tsum_sigma', tsum_fintype]
    have hj (j : Fin (A.explore m n).holes.length) :
        (∑' z : SideClasses A n j, μ (sector A n z)) = μ (infiniteMarkedSector A n j) := by
      symm
      rw [infiniteMarkedSector, measure_iUnion₀ _ (fun z => nullMeasurableSet_sector A n z hμ)]
      intro z y h
      exact (sector_pairwise (m := m) A n (i := ⟨j, z⟩) (j := ⟨j, y⟩)
        (fun he => h (eq_of_heq (Sigma.mk.inj_iff.mp he).2))).aedisjoint
    simp only [hj]
    simp only [measure_infiniteMarkedSector_eq_ordinary_mul A n hq hp hμ]
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
      (fun j _ => div_nonneg (fUp_positive hq (hk j)).le (fUp_positive hq hℓ).le),
      ← Finset.sum_div]
    exact (infiniteBoltzmann_explore hq A n ℓ hp hμ).symm
  let : IsProbabilityMeasure μ := hμ.1
  rw [← hV]
  exact ae_eq_of_subset_of_measure_ge hsub hm.ge hnm (measure_ne_top μ _)

/-- The actual cylinder event specifying the index of the infinite hole. -/
@[expose] def infiniteMarkedCylinder (j : Fin (A.explore m n).holes.length) : Set BMap :=
  {u | (A.explore m n).Same (A.explore u n) ∧
    ∀ c, (A.explore u n).holes[j.val]? = some c → (u.toRootedMap.inside c).Infinite}

private theorem sector_side_finite {j i : Fin (A.explore m n).holes.length} (hne : i ≠ j)
    {z : SideClasses (m := m) A n j} {u : BMap} (hu : u ∈ sector A n z)
    {c : List u.Dart} (hc : (A.explore u n).holes[i.val]? = some c) :
    (u.toRootedMap.inside c).Finite := by
  let : Finite (tupleRep A n (fullTuple A n z) i.val).Dart := tupleRep_finite A n _ _
  exact finite_interior (hu.1.2 i.val c (fun h => hne (Fin.ext h)) hc)

theorem ae_infiniteMarkedCylinder_eq_sector {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hp : m.perimeter = 2 * ℓ) {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ)
    (j : Fin (A.explore m n).holes.length) :
    infiniteMarkedCylinder A n j =ᵐ[μ] infiniteMarkedSector A n j := by
  filter_upwards [ae_infiniteMarkedSector_cover A n hq hp hμ] with u hu
  apply propext
  constructor
  · intro hm
    have H := (Iff.of_eq hu).mpr hm.1
    obtain ⟨i, hi⟩ := mem_iUnion.mp H
    obtain ⟨z, hz⟩ := mem_iUnion.mp hi
    have he : j = i := by
      by_contra hji
      have hlt : j.val < (A.explore u n).holes.length := (same_hole_count hm.1) ▸ j.isLt
      have hc := List.getElem?_eq_getElem (l := (A.explore u n).holes) hlt
      exact hm.2 _ hc (sector_side_finite A n hji hz hc)
    exact he.symm ▸ hi
  · intro hm
    obtain ⟨z, hz⟩ := mem_iUnion.mp hm
    exact ⟨hz.1.1, infinite_inside_of_fixedFillingEvent A n _ (tupleRep_finite A n _) j hz.1 hz.2⟩

/-- After summing all other fillings, the actual infinite-mark cylinder has
the ordinary cylinder mass times the ratio of the two harmonic weights. -/
theorem measure_infiniteMarkedCylinder {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hp : m.perimeter = 2 * ℓ) {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ)
    (j : Fin (A.explore m n).holes.length) :
    μ (infiniteMarkedCylinder A n j) =
      ENNReal.ofReal (fUp q γ ((A.explore m n).holes[j].length / 2) / fUp q γ ℓ) *
      boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n)} :=
  (measure_congr (ae_infiniteMarkedCylinder_eq_sector A n hq hp hμ j)).trans
    (measure_infiniteMarkedSector_eq_ordinary_mul A n hq hp hμ j)

theorem nullMeasurableSet_infiniteMarkedCylinder {q : ℕ → ℝ≥0}
    {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hp : m.perimeter = 2 * ℓ)
    {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ)
    (j : Fin (A.explore m n).holes.length) :
    NullMeasurableSet (infiniteMarkedCylinder A n j) μ :=
  (NullMeasurableSet.iUnion fun z => nullMeasurableSet_sector A n z hμ).congr
    (ae_infiniteMarkedCylinder_eq_sector A n hq hp hμ j).symm

/-- On a finite history cylinder, the infinite Boltzmann law has at most
one infinite frontier filling almost surely. -/
theorem ae_unique_infinite_hole {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hp : m.perimeter = 2 * ℓ) {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ) :
    ∀ᵐ u : BMap ∂μ, (A.explore m n).Same (A.explore u n) →
      ∀ a ∈ (A.explore u n).holes, (u.toRootedMap.inside a).Infinite →
        ∀ b ∈ (A.explore u n).holes, (u.toRootedMap.inside b).Infinite → a = b := by
  filter_upwards [ae_infiniteMarkedSector_cover A n hq hp hμ] with u hu hs a ha hia b hb hib
  have H := (Iff.of_eq hu).mpr hs
  obtain ⟨j, hj⟩ := mem_iUnion.mp H
  obtain ⟨z, hz⟩ := mem_iUnion.mp hj
  have hh (a : List u.Dart) (ha : a ∈ (A.explore u n).holes) (hi : (u.toRootedMap.inside a).Infinite) :
      (A.explore u n).holes[j.val]? = some a := by
    obtain ⟨i, hi'⟩ := List.mem_iff_get.mp ha
    let k : Fin (A.explore m n).holes.length :=
      ⟨i.val, (same_hole_count hs).symm ▸ i.isLt⟩
    have hget : (A.explore u n).holes[k.val]? = some a :=
      (List.getElem?_eq_getElem i.isLt).trans (congrArg some hi')
    have hk : k = j := by
      by_contra hn
      exact hi (sector_side_finite A n hn hz hget)
    rwa [hk] at hget
  exact Option.some.inj ((hh a ha hia).symm.trans (hh b hb hib))

end GrowthFragmentationMartingales.T68
