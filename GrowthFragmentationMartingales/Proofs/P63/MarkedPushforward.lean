/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.InfiniteMixedFillings

@[expose] public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles UIPT
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.P63

/-- The selected hole of a matching exploration, in the reference order. -/
noncomputable def matchingHole (A : EdgePeelingAlgorithm) {m u : BMap} (n : ℕ)
    (h : (A.explore m n).Same (A.explore u n)) (j : Fin (A.explore m n).holes.length) :
    List u.Dart :=
  (A.explore u n).holes[j.val]'((same_hole_count h) ▸ j.isLt)

theorem matchingHole_lookup (A : EdgePeelingAlgorithm) {m u : BMap} (n : ℕ)
    (h : (A.explore m n).Same (A.explore u n)) (j : Fin (A.explore m n).holes.length) :
    (A.explore u n).holes[j.val]? = some (matchingHole A n h j) :=
  List.getElem?_eq_getElem ((same_hole_count h) ▸ j.isLt)

theorem matchingHole_mem (A : EdgePeelingAlgorithm) {m u : BMap} (n : ℕ)
    (h : (A.explore m n).Same (A.explore u n)) (j : Fin (A.explore m n).holes.length) :
    matchingHole A n h j ∈ (A.explore u n).holes :=
  List.mem_of_getElem? (matchingHole_lookup A n h j)

theorem measurableSet_hasFiniteApproximants : MeasurableSet {u : BMap | HasFiniteApproximants u} := by
  have he : {u : BMap | HasFiniteApproximants u} =
      ⋂ r : ℕ, {u : BMap | ∃ v : BMap, Finite v.Dart ∧
        u.toRootedMap.AgreeUpTo r v.toRootedMap} := by
    ext u
    simp only [Set.mem_ofPred, Set.mem_iInter, HasFiniteApproximants]
  rw [he]
  apply MeasurableSet.iInter
  intro r
  apply measurableSet_of_ball_invariant r
  intro u v huv
  exact ⟨fun ⟨w, hw, huw⟩ => ⟨w, hw,
    (agreeUpTo_equivalence r).trans ((agreeUpTo_equivalence r).symm huv) huw⟩,
    fun ⟨w, hw, hvw⟩ => ⟨w, hw, (agreeUpTo_equivalence r).trans huv hvw⟩⟩

theorem measurableSet_fixedFillingEvent (A : EdgePeelingAlgorithm) (m : BMap) [Finite m.Dart]
    (n : ℕ) (J : Set ℕ) (D : ℕ → BMap) (hD : ∀ i, Finite (D i).Dart) :
    MeasurableSet (FixedFillingEvent A m n J D) := by
  obtain ⟨r, hr⟩ := fixedFillingEvent_ball_invariant A m n J D hD
  exact measurableSet_of_ball_invariant r hr

/-- Tests which are local on the common support give measurable sets
after intersection with that support. -/
theorem measurableSet_inter_approx_of_local {S : Set BMap} (r : ℕ)
    (hS : ∀ u v : BMap, HasFiniteApproximants u → HasFiniteApproximants v →
      u.toRootedMap.AgreeUpTo r v.toRootedMap → (u ∈ S ↔ v ∈ S)) :
    MeasurableSet (S ∩ {u : BMap | HasFiniteApproximants u}) := by
  let T : Set BMap := {u | ∃ v ∈ S, HasFiniteApproximants v ∧ u.toRootedMap.AgreeUpTo r v.toRootedMap}
  have hm : MeasurableSet T := by
    apply measurableSet_of_ball_invariant r
    intro u v huv
    exact ⟨fun ⟨w, hw, ha, huw⟩ => ⟨w, hw, ha,
      (agreeUpTo_equivalence r).trans ((agreeUpTo_equivalence r).symm huv) huw⟩,
      fun ⟨w, hw, ha, hvw⟩ => ⟨w, hw, ha, (agreeUpTo_equivalence r).trans huv hvw⟩⟩
  have he : S ∩ {u : BMap | HasFiniteApproximants u} = T ∩ {u : BMap | HasFiniteApproximants u} := by
    ext u
    exact ⟨fun ⟨hs, ha⟩ => ⟨⟨u, hs, ha, (agreeUpTo_equivalence r).refl _⟩, ha⟩,
      fun ⟨⟨v, hv, ha, huv⟩, hu⟩ => ⟨(hS u v hu ha huv).mpr hv, hu⟩⟩
  rw [he]
  exact hm.inter measurableSet_hasFiniteApproximants

variable (A : EdgePeelingAlgorithm) (m : BMap) [Finite m.Dart] (n : ℕ)
variable (j : Fin (A.explore m n).holes.length) (D : ℕ → BMap)

abbrev FixedGood : Set BMap :=
  FixedFillingEvent A m n {j.val} D ∩ {u : BMap | HasFiniteApproximants u}

/-- The canonical marked filling on a fixed-side event, extended by the
reference map outside the event and the common support. -/
noncomputable def markedFilling (u : BMap) : BMap :=
  if h : u ∈ FixedGood A m n j D then
    (explore_cutGeometry A n h.1.1 h.2).filling (matchingHole_mem A n h.1.1 j)
  else m

theorem markedFilling_spec {u : BMap} (h : u ∈ FixedGood A m n j D) :
    IsFilling (matchingHole A n h.1.1 j) (markedFilling A m n j D u).toRootedMap := by
  unfold markedFilling
  rw [dite_eq_left h]
  exact (explore_cutGeometry A n h.1.1 h.2).isFilling _

private theorem mixed_iff_mem_marked {u : BMap} (h : u ∈ FixedGood A m n j D)
    {B : Set BMap} (hB : MeasurableSet B) :
    u ∈ MixedFillingEvent A m n j D B ↔ markedFilling A m n j D u ∈ B := by
  have hf := markedFilling_spec A m n j D h
  have hl := matchingHole_lookup A n h.1.1 j
  constructor
  · rintro ⟨_, c, hc, t, ht, htfill⟩
    have he : c = matchingHole A n h.1.1 j := Option.some.inj (hc.symm.trans hl)
    have hne := (explore_cutGeometry A n h.1.1 h.2).frontier.valid.nonempty _
      (matchingHole_mem A n h.1.1 j)
    exact (measurable_isoInvariant hB (filling_unique hne (he ▸ htfill) hf)).mp ht
  · intro hm
    exact ⟨h.1, _, hl, _, hm, hf⟩

theorem measurable_markedFilling (hD : ∀ i, Finite (D i).Dart) :
    Measurable (markedFilling A m n j D) := by
  apply measurable_generateFrom
  rintro _ ⟨r, t, rfl⟩
  let B := mapCylinder r t
  let S := MixedFillingEvent A m n j D B
  have hB : MeasurableSet B := MeasurableSpace.measurableSet_generateFrom ⟨r, t, rfl⟩
  have binv (u v : BMap) (h : u.toRootedMap.AgreeUpTo r v.toRootedMap) : u ∈ B ↔ v ∈ B :=
    ⟨fun hu => (agreeUpTo_equivalence r).trans hu h,
      fun hv => (agreeUpTo_equivalence r).trans hv ((agreeUpTo_equivalence r).symm h)⟩
  obtain ⟨R, hR⟩ := mixedFillingEvent_ball_invariant A m n j D hD B binv
  have hm := measurableSet_inter_approx_of_local R hR
  have hg : MeasurableSet (FixedGood A m n j D) :=
    (measurableSet_fixedFillingEvent A m n {j.val} D hD).inter measurableSet_hasFiniteApproximants
  have he : markedFilling A m n j D ⁻¹' B =
      (S ∩ {u : BMap | HasFiniteApproximants u}) ∪
        (if m ∈ B then (FixedGood A m n j D)ᶜ else ∅) := by
    ext u
    by_cases h : u ∈ FixedGood A m n j D
    · have h' : (u ∈ S ∧ HasFiniteApproximants u) ↔ markedFilling A m n j D u ∈ B :=
        ⟨fun hu => (mixed_iff_mem_marked A m n j D h hB).mp hu.1,
          fun hu => ⟨(mixed_iff_mem_marked A m n j D h hB).mpr hu, h.2⟩⟩
      change _ ↔ (u ∈ S ∧ HasFiniteApproximants u) ∨ _
      rw [h']
      by_cases hm' : m ∈ B <;> simp [h, hm']
    · have h' : ¬ (u ∈ S ∧ HasFiniteApproximants u) := fun hu => h ⟨hu.1.1, hu.2⟩
      change markedFilling A m n j D u ∈ B ↔ (u ∈ S ∧ HasFiniteApproximants u) ∨ _
      rw [markedFilling, dite_eq_right h]
      by_cases hm' : m ∈ B <;> simp [h, h', hm']
  change MeasurableSet (markedFilling A m n j D ⁻¹' B)
  rw [he]
  exact hm.union (by split_ifs; exacts [hg.compl, MeasurableSet.empty])

theorem measurableSet_mixed_inter_approx (hD : ∀ i, Finite (D i).Dart)
    {B : Set BMap} (hB : MeasurableSet B) :
    MeasurableSet (MixedFillingEvent A m n j D B ∩ {u : BMap | HasFiniteApproximants u}) := by
  have he : MixedFillingEvent A m n j D B ∩ {u : BMap | HasFiniteApproximants u} =
      FixedGood A m n j D ∩ (markedFilling A m n j D ⁻¹' B) := by
    ext u
    constructor
    · rintro ⟨hm, ha⟩
      have hh : u ∈ FixedGood A m n j D := ⟨hm.1, ha⟩
      exact ⟨hh, (mixed_iff_mem_marked A m n j D hh hB).mp hm⟩
    · rintro ⟨hh, hm⟩
      exact ⟨(mixed_iff_mem_marked A m n j D hh hB).mpr hm, hh.2⟩
  rw [he]
  exact ((measurableSet_fixedFillingEvent A m n {j.val} D hD).inter
    measurableSet_hasFiniteApproximants).inter (measurable_markedFilling A m n j D hD hB)

theorem map_markedFilling_apply {q : ℕ → ℝ≥0} {ℓ : ℕ} {μ : Measure BMap}
    (hμ : IsInfiniteBoltzmann q ℓ μ) (hD : ∀ i, Finite (D i).Dart) {B : Set BMap}
    (hB : MeasurableSet B) :
    ((μ.restrict (FixedFillingEvent A m n {j.val} D)).map (markedFilling A m n j D)) B =
      μ (MixedFillingEvent A m n j D B) := by
  have hm := measurable_markedFilling A m n j D hD
  rw [Measure.map_apply hm hB, Measure.restrict_apply (hm hB)]
  apply measure_congr
  filter_upwards [ae_hasFiniteApproximants hμ] with u hu
  apply propext
  constructor
  · rintro ⟨hpre, hfix⟩
    exact (mixed_iff_mem_marked A m n j D ⟨hfix, hu⟩ hB).mpr hpre
  · intro h
    exact ⟨(mixed_iff_mem_marked A m n j D ⟨h.1, hu⟩ hB).mp h, h.1⟩

/-- Rooted ball cylinders form a π-system. -/
theorem mapCylinder_isPiSystem : IsPiSystem {S : Set BMap | ∃ r t, S = mapCylinder r t} := by
  intro S hS T hT H
  obtain ⟨r, a, rfl⟩ := hS
  obtain ⟨s, b, rfl⟩ := hT
  obtain ⟨u, ha, hb⟩ := H
  refine ⟨max r s, u, ?_⟩
  ext v
  constructor
  · rintro ⟨hv, hv'⟩
    rcases le_total r s with hrs | hsr
    · rw [max_eq_right hrs]
      exact (agreeUpTo_equivalence s).trans ((agreeUpTo_equivalence s).symm hb) hv'
    · rw [max_eq_left hsr]
      exact (agreeUpTo_equivalence r).trans ((agreeUpTo_equivalence r).symm ha) hv
  · intro hv
    exact ⟨(agreeUpTo_equivalence r).trans ha (agreeUpTo_mono (le_max_left r s) hv),
      (agreeUpTo_equivalence s).trans hb (agreeUpTo_mono (le_max_right r s) hv)⟩

/-- The pushforward on the fixed-side event is the marked Boltzmann
limit scaled by the mass of that event. -/
theorem infiniteBoltzmann_markedFilling_map {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (ℓ : ℕ) (hp : m.perimeter = 2 * ℓ) {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ)
    (z : FillingTuple (m := m) A n)
    {ν : Measure BMap} (hν : IsInfiniteBoltzmann q ((A.explore m n).holes[j].length / 2) ν) :
    ((μ.restrict (FixedFillingEvent A m n {j.val} (tupleRep A n z))).map
      (markedFilling A m n j (tupleRep A n z))) =
      μ (FixedFillingEvent A m n {j.val} (tupleRep A n z)) • ν := by
  let D := tupleRep A n z
  let S := FixedFillingEvent A m n {j.val} D
  let F := markedFilling A m n j D
  let : IsProbabilityMeasure μ := hμ.1
  let : IsProbabilityMeasure ν := hν.1
  let : IsFiniteMeasure ((μ.restrict S).map F) := inferInstance
  change (μ.restrict S).map F = μ S • ν
  apply ext_of_generate_finite (m0 := BMap.instMeasurableSpace)
    {B : Set BMap | ∃ r t, B = mapCylinder r t} rfl mapCylinder_isPiSystem
  · rintro B ⟨r, t, rfl⟩
    calc
      _ = μ (MixedFillingEvent A m n j D (mapCylinder r t)) :=
        map_markedFilling_apply A m n j D hμ (tupleRep_finite A n z)
          (MeasurableSpace.measurableSet_generateFrom ⟨r, t, rfl⟩)
      _ = μ S * ν (mapCylinder r t) :=
        infiniteBoltzmann_mixedFillingEvent_cylinder hq A n ℓ hp hμ z j hν r t
      _ = _ := by rw [Measure.smul_apply, smul_eq_mul]
  ·
    rw [Measure.map_apply (measurable_markedFilling A m n j D (tupleRep_finite A n z)) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]

/-- Cylinder tests extend to arbitrary measurable marked filling events. -/
theorem infiniteBoltzmann_mixedFillingEvent {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (ℓ : ℕ) (hp : m.perimeter = 2 * ℓ) {μ : Measure BMap} (hμ : IsInfiniteBoltzmann q ℓ μ)
    (z : FillingTuple (m := m) A n)
    {ν : Measure BMap} (hν : IsInfiniteBoltzmann q ((A.explore m n).holes[j].length / 2) ν)
    {B : Set BMap} (hB : MeasurableSet B) :
    μ (MixedFillingEvent A m n j (tupleRep A n z) B) =
      μ (FixedFillingEvent A m n {j.val} (tupleRep A n z)) * ν B := by
  rw [← map_markedFilling_apply A m n j _ hμ (tupleRep_finite A n z) hB,
    infiniteBoltzmann_markedFilling_map A m n j hq ℓ hp hμ z hν, Measure.smul_apply, smul_eq_mul]

end GrowthFragmentationMartingales.P63
