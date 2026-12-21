/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.PointedMass
public import GrowthFragmentationMartingales.Proofs.P63.InfiniteNoHoles
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

public section

open MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.Counting
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P64

/-- A property that holds on every charged representative holds almost surely. -/
theorem ae_boltzmannLaw_of_forall_classes {q : ℕ → ℝ≥0} {ℓ : ℕ} {p : BMap → Prop}
    (h : ∀ x : allMapClasses ℓ, p (Quotient.out x.val))
    (hs : MeasurableSet {m | p m}) : ∀ᵐ m ∂boltzmannLaw q ℓ, p m := by
  rw [ae_iff]
  change boltzmannLaw q ℓ {m | p m}ᶜ = 0
  rw [boltzmannLaw, Measure.sum_apply _ hs.compl, ENNReal.tsum_eq_zero]
  intro x
  rw [Measure.smul_apply, Measure.dirac_apply' _ hs.compl]
  simp [h x]

theorem ae_finiteDart_boltzmannLaw (q : ℕ → ℝ≥0) (ℓ : ℕ) :
    ∀ᵐ m ∂boltzmannLaw q ℓ, Finite m.Dart :=
  ae_boltzmannLaw_of_forall_classes P63.allMapClasses_out_finite P63.measurableSet_finiteDart

/-- The finite law is carried by the isomorphism classes with positive weight. -/
theorem ae_exists_positive_class (q : ℕ → ℝ≥0) (ℓ : ℕ) :
    ∀ᵐ m ∂boltzmannLaw q ℓ, ∃ x : allMapClasses ℓ,
      0 < (Quotient.out x.val).weight q ∧ (Quotient.out x.val).Iso m := by
  let : Countable (allMapClasses ℓ) := P63.countable_allMapClasses ℓ
  let C := {x : allMapClasses ℓ // 0 < (Quotient.out x.val).weight q}
  let U := ⋃ x : C, {m : BMap | (Quotient.out x.val.val).Iso m}
  have hU : MeasurableSet U := by
    refine MeasurableSet.iUnion fun x => ?_
    let : Finite (Quotient.out x.val.val).Dart := P63.allMapClasses_out_finite x.val
    exact P63.measurable_finiteIsoClass _
  have hmem : ∀ᵐ m ∂boltzmannLaw q ℓ, m ∈ U := by
    rw [ae_iff]
    change boltzmannLaw q ℓ Uᶜ = 0
    rw [boltzmannLaw, Measure.sum_apply _ hU.compl, ENNReal.tsum_eq_zero]
    intro x
    rw [Measure.smul_apply, Measure.dirac_apply' _ hU.compl]
    by_cases hw : 0 < (Quotient.out x.val).weight q
    · have h : Quotient.out x.val ∈ U := mem_iUnion.mpr
        ⟨⟨x, hw⟩, BMap.isoSetoid.refl _⟩
      simp [h]
    · have he : (Quotient.out x.val).weight q = 0 := le_antisymm (le_of_not_gt hw) bot_le
      simp [he]
  filter_upwards [hmem] with _ hm
  obtain ⟨x, hx⟩ := mem_iUnion.mp hm
  exact ⟨x.val, x.property, hx⟩

/-- The perimeter and finiteness of maps sampled from the finite law. -/
theorem ae_finiteDart_perimeter_boltzmannLaw (q : ℕ → ℝ≥0) (ℓ : ℕ) :
    ∀ᵐ m ∂boltzmannLaw q ℓ, Finite m.Dart ∧ m.perimeter = 2 * ℓ := by
  filter_upwards [ae_exists_positive_class q ℓ] with m ⟨x, _, hxm⟩
  obtain ⟨k, hk⟩ := mem_iUnion.mp x.property
  exact (P61.mapClass_constraints_of_iso hxm
    (P61.mapClass_out_constraints (⟨x.val, hk⟩ : mapClasses ℓ k))).imp_right And.left

/-- Measurability of the vertex count for the local σ-algebra. -/
theorem measurable_card_vertex : Measurable (fun m : BMap => Nat.card m.Vertex) := by
  classical
  have zero_of_infinite (m : BMap) (hm : ¬ Finite m.Dart) : Nat.card m.Vertex = 0 := by
    have : Infinite m.Vertex := by
      apply not_finite_iff_infinite.mp
      intro hf
      let : Finite m.Vertex := hf
      apply hm
      suffices (Set.univ : Set m.Dart).Finite from Set.finite_univ_iff.mp this
      have he : (univ : Set m.Dart) = ⋃ v : m.Vertex, {d | m.vertex.SameCycle v.out d} := by
        ext d
        refine ⟨fun _ => ?_, fun _ => mem_univ _⟩
        exact mem_iUnion.mpr ⟨m.origin d, Quotient.exact (Quotient.out_eq (m.origin d))⟩
      rw [he]
      exact Set.finite_iUnion fun v => m.locallyFinite v.out
    exact Nat.card_eq_zero_of_infinite
  let X := Σ k : ℕ, allMapClasses k
  let : ∀ k, Countable (allMapClasses k) := P63.countable_allMapClasses
  let m₀ (x : X) := Quotient.out x.2.val
  have hcard {x : X} {m : BMap} (h : (m₀ x).Iso m) :
      Nat.card (m₀ x).Vertex = Nat.card m.Vertex := by
    obtain ⟨f, hr, hf⟩ := h
    let e : MapIso (m₀ x).toRootedMap m.toRootedMap :=
      ⟨f, hr, fun d => (hf d).1, fun d => (hf d).2⟩
    exact Nat.card_congr e.vertices
  apply measurable_to_countable'
  intro n
  let T (x : X) : Set BMap := {m | (m₀ x).Iso m}
  have hT (x : X) : MeasurableSet (T x) := by
    let : Finite (m₀ x).Dart := P63.allMapClasses_out_finite x.2
    exact P63.measurable_finiteIsoClass (m₀ x)
  let U := ⋃ x : {x : X // Nat.card (m₀ x).Vertex = n}, T x.val
  have hU : MeasurableSet U := MeasurableSet.iUnion fun x => hT x.val
  have hmem (m : BMap) :
      m ∈ U ↔ Finite m.Dart ∧ Nat.card m.Vertex = n := by
    constructor
    · intro hm
      obtain ⟨x, hx⟩ := mem_iUnion.mp hm
      have hd : m ∈ ⋃ x : X, T x := mem_iUnion.mpr ⟨x.val, hx⟩
      rw [← P63.finiteDart_eq_iUnion] at hd
      exact ⟨hd, (hcard hx).symm.trans x.property⟩
    · rintro ⟨hm, hn⟩
      have hd : m ∈ ⋃ x : X, T x := by rw [← P63.finiteDart_eq_iUnion]; exact hm
      obtain ⟨x, hx⟩ := mem_iUnion.mp hd
      exact mem_iUnion.mpr ⟨⟨x, (hcard hx).trans hn⟩, hx⟩
  have he : (fun m : BMap => Nat.card m.Vertex) ⁻¹' {n} =
      U ∪ (if n = 0 then {m : BMap | Finite m.Dart}ᶜ else ∅) := by
    ext m
    by_cases hm : Finite m.Dart
    · simp [hmem, hm]
    · simp only [mem_preimage, mem_singleton_iff, zero_of_infinite m hm, mem_union, hmem,
        hm, false_and, false_or]
      by_cases hn : n = 0 <;> simp [hn, hm, eq_comm]
  rw [he]
  refine hU.union ?_
  split_ifs
  · exact P63.measurableSet_finiteDart.compl
  · exact MeasurableSet.empty

/-- A volume observable integrates by summing the weights of the finite classes. -/
theorem lintegral_volume_observable (q : ℕ → ℝ≥0) (g : ℕ → ℝ≥0∞) {ℓ : ℕ} {S : Set BMap}
    (hS : MeasurableSet S) :
    ∫⁻ m in S, g (Nat.card m.Vertex) ∂boltzmannLaw q ℓ =
      (∑' x : {x : allMapClasses ℓ // Quotient.out x.val ∈ S},
        g (Nat.card (Quotient.out x.val.val).Vertex) *
          (Quotient.out x.val.val).weight q) / partWfull q ℓ := by
  classical
  have hm : Measurable (fun m : BMap => g (Nat.card m.Vertex)) :=
    (measurable_of_countable g).comp measurable_card_vertex
  rw [boltzmannLaw, Measure.restrict_sum _ hS, lintegral_sum_measure, div_eq_mul_inv,
    ← ENNReal.tsum_mul_right]
  let w (x : allMapClasses ℓ) :=
    g (Nat.card (Quotient.out x.val).Vertex) * (Quotient.out x.val).weight q *
      (partWfull q ℓ)⁻¹
  let T : Set (allMapClasses ℓ) := {x | Quotient.out x.val ∈ S}
  change _ = ∑' x : T, w x.val
  rw [tsum_subtype T w]
  apply tsum_congr
  intro x
  rw [setLIntegral_smul_measure, restrict_dirac' hS]
  by_cases hx : Quotient.out x.val ∈ S
  · rw [ite_eq_left hx, lintegral_dirac' _ hm, indicator_of_mem (show x ∈ T from hx), smul_eq_mul, div_eq_mul_inv]
    dsimp only [w]
    ac_rfl
  · rw [ite_eq_right hx, lintegral_zero_measure, smul_zero, indicator_of_notMem (show x ∉ T from hx)]

/-- The vertex-count integral on a measurable event is its unnormalized pointed mass. -/
theorem lintegral_card_vertex (q : ℕ → ℝ≥0) {ℓ : ℕ} {S : Set BMap}
    (hS : MeasurableSet S) :
    ∫⁻ m in S, (Nat.card m.Vertex : ℝ≥0∞) ∂boltzmannLaw q ℓ =
      (∑' x : {x : allMapClasses ℓ // Quotient.out x.val ∈ S},
        (Nat.card (Quotient.out x.val.val).Vertex : ℝ≥0∞) *
          (Quotient.out x.val.val).weight q) / partWfull q ℓ :=
  lintegral_volume_observable q (fun k : ℕ => (k : ℝ≥0∞)) hS

/-- The pointed law is the vertex-size bias of the finite Boltzmann law, in event-integral form. -/
theorem lintegral_card_vertex_eq_pointed {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) {S : Set BMap}
    (hS : MeasurableSet S) :
    ∫⁻ m in S, (Nat.card m.Vertex : ℝ≥0∞) ∂boltzmannLaw q ℓ =
      ENNReal.ofReal (fDown q γ ℓ) * pointedBoltzmannLaw q ℓ {p | p.map ∈ S} := by
  rw [lintegral_card_vertex q hS, P63.pointedBoltzmannLaw_apply_map, P63.ofReal_fDown_eq hq hℓ]
  let a := ∑' x : {x : allMapClasses ℓ // Quotient.out x.val ∈ S},
    (Nat.card (Quotient.out x.val.val).Vertex : ℝ≥0∞) * (Quotient.out x.val.val).weight q
  change a / partWfull q ℓ = partWpt q ℓ / partWfull q ℓ * (a / partWpt q ℓ)
  simp only [div_eq_mul_inv]
  calc
    _ = a * (partWfull q ℓ)⁻¹ * (partWpt q ℓ * (partWpt q ℓ)⁻¹) := by
      rw [ENNReal.mul_inv_cancel (P63.partWpt_pos hq hℓ).ne' (P63.partWpt_ne_top hq hℓ), mul_one]
    _ = _ := by ac_rfl

/-- The mean number of vertices is finite. -/
theorem integrable_card_vertex {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) :
    Integrable (fun m : BMap => (Nat.card m.Vertex : ℝ)) (boltzmannLaw q ℓ) := by
  refine ⟨((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    measurable_card_vertex).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _)]
  simp only [ENNReal.ofReal_natCast]
  rw [← Measure.restrict_univ (μ := boltzmannLaw q ℓ), lintegral_card_vertex q MeasurableSet.univ]
  have hw : (∑' x : {x : allMapClasses ℓ // Quotient.out x.val ∈ univ},
        (Nat.card (Quotient.out x.val.val).Vertex : ℝ≥0∞) * (Quotient.out x.val.val).weight q) =
      partWpt q ℓ := by
    rw [P63.partWpt_eq_tsum q hℓ]
    exact (Equiv.Set.univ (allMapClasses ℓ)).tsum_eq (fun x =>
      (Nat.card (Quotient.out x.val).Vertex : ℝ≥0∞) * (Quotient.out x.val).weight q)
  rw [hw, ← P63.ofReal_fDown_eq hq hℓ]
  exact ENNReal.ofReal_lt_top

end GrowthFragmentationMartingales.P64
