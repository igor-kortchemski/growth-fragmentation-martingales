/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.Cylinders
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.N26

open N20

/-- Cylinder masses of a finite boundary measure are consistent under passage to children. -/
theorem measure_leafCylinder_eq_tsum (ν : Measure (ℕ → ℕ)) (u : Ulam) :
    ν (leafCylinder u) = ∑' j : ℕ, ν (leafCylinder (j :: u)) := by
  have hu : leafCylinder u = ⋃ j : ℕ, leafCylinder (j :: u) := by
    ext ℓ
    simp only [mem_iUnion, mem_leafCylinder_cons]
    exact ⟨fun h => ⟨ℓ u.length, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
  nth_rw 1 [hu]
  refine measure_iUnion ?_ (fun j => measurableSet_leafCylinder (j :: u))
  intro j k hjk
  exact Set.disjoint_left.mpr fun ℓ hj hk => hjk
    ((mem_leafCylinder_cons.mp hj).1.symm.trans (mem_leafCylinder_cons.mp hk).1)

private theorem cylinder_eq_iUnion_leafCylinder (I : Finset ℕ) (S : Set (I → ℕ)) :
    ∃ (ι : Type) (_ : Countable ι) (u : ι → Ulam),
      I.restrict ⁻¹' S = ⋃ i, leafCylinder (u i) ∧
        Pairwise (fun i j => Disjoint (leafCylinder (u i)) (leafCylinder (u j))) := by
  classical
  let n := I.sup id + 1
  let U : Set {u : Ulam // u.length = n} :=
    {u | ∃ ℓ ∈ I.restrict ⁻¹' S, leafAncestor ℓ n = u.1}
  have he : I.restrict ⁻¹' S = ⋃ u : U, leafCylinder u.val.val := by
    ext ℓ
    constructor
    · intro hℓ
      exact mem_iUnion.mpr ⟨⟨⟨leafAncestor ℓ n, leafAncestor_length ℓ n⟩, ℓ, hℓ, rfl⟩, by
        simp [leafCylinder]⟩
    · intro hℓ
      obtain ⟨u, hu⟩ := mem_iUnion.mp hℓ
      obtain ⟨ℓ', hℓ', hu'⟩ := u.property
      have heq : leafAncestor ℓ n = leafAncestor ℓ' n := by
        simpa only [leafCylinder, mem_ofPred_eq, u.val.property, hu'] using hu
      have hr : I.restrict ℓ = I.restrict ℓ' := by
        funext i
        exact leafAncestor_eq_iff.mp heq ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
      simpa only [mem_preimage, hr] using hℓ'
  have hd : Pairwise (fun u v : U => Disjoint (leafCylinder u.val.val) (leafCylinder v.val.val)) := by
    intro u v huv
    refine Set.disjoint_left.mpr fun ℓ hu hv => huv (Subtype.ext (Subtype.ext ?_))
    change leafAncestor ℓ u.val.val.length = u.val.val at hu
    change leafAncestor ℓ v.val.val.length = v.val.val at hv
    rw [u.val.property] at hu
    rw [v.val.property] at hv
    exact hu.symm.trans hv
  exact ⟨U, inferInstance, fun u => u.val.val, he, hd⟩

private theorem leafCylinder_nil : leafCylinder [] = univ := by
  ext ℓ
  simp [leafCylinder, leafAncestor]

/-- Finite boundary measures are determined by their masses on the cylinders of tree addresses. -/
theorem measure_ext_leafCylinder {A B : Measure (ℕ → ℕ)} [IsFiniteMeasure A]
    (h : ∀ u, A (leafCylinder u) = B (leafCylinder u)) : A = B := by
  refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders ?_ (leafCylinder_nil ▸ h [])
  intro s hs
  obtain ⟨I, S, _, rfl⟩ := (mem_measurableCylinders s).mp hs
  obtain ⟨ι, _, u, hu, hd⟩ := cylinder_eq_iUnion_leafCylinder I S
  change A (I.restrict ⁻¹' S) = B (I.restrict ⁻¹' S)
  rw [hu, measure_iUnion hd (fun i => measurableSet_leafCylinder (u i)),
    measure_iUnion hd (fun i => measurableSet_leafCylinder (u i))]
  exact tsum_congr fun i => h (u i)

/-- A measurable family of consistent masses gives a measurable family of measures once
finite extension has been established for individual trees. -/
theorem exists_measurable_boundaryMeasure_of_exists {Ω : Type*} [MeasurableSpace Ω]
    (m : Ω → Ulam → ℝ≥0∞) (hm : ∀ u, Measurable (fun w => m w u))
    (extend : ∀ a : Ulam → ℝ≥0∞, (∀ u, a u ≠ ⊤) → (∀ u, a u = ∑' j : ℕ, a (j :: u)) →
      ∃ ν : Measure (ℕ → ℕ), ∀ u, ν (leafCylinder u) = a u) :
    ∃ A : Ω → Measure (ℕ → ℕ), Measurable A ∧ ∀ w,
      (∀ u, m w u ≠ ⊤) → (∀ u, m w u = ∑' j : ℕ, m w (j :: u)) →
        ∀ u, A w (leafCylinder u) = m w u := by
  classical
  let G : Set Ω := {w | (∀ u, m w u ≠ ⊤) ∧ ∀ u, m w u = ∑' j : ℕ, m w (j :: u)}
  have hG : MeasurableSet G := by
    have he : G = (⋂ u, {w | m w u = ⊤}ᶜ) ∩
        ⋂ u, {w | m w u = ∑' j : ℕ, m w (j :: u)} := by ext w; simp [G]
    rw [he]
    exact (MeasurableSet.iInter fun u => (measurableSet_eq_fun (hm u) measurable_const).compl).inter
      (MeasurableSet.iInter fun u => measurableSet_eq_fun (hm u) (Measurable.tsum (fun j : ℕ => hm (j :: u))))
  let A (w : Ω) : Measure (ℕ → ℕ) := if h : w ∈ G then (extend (m w) h.1 h.2).choose else 0
  have hA (w : Ω) (u : Ulam) : A w (leafCylinder u) = G.indicator (fun v => m v u) w := by
    by_cases hw : w ∈ G
    · simpa only [A, dite_eq_left hw, indicator_of_mem hw] using (extend (m w) hw.1 hw.2).choose_spec u
    · simp [A, hw]
  have (w : Ω) : IsFiniteMeasure (A w) := by
    refine ⟨?_⟩
    rw [← leafCylinder_nil, hA]
    by_cases hw : w ∈ G
    · rw [indicator_of_mem hw]
      exact (hw.1 []).lt_top
    · simp [hw]
  refine ⟨A, ?_, ?_⟩
  · refine Measurable.measure_of_isPiSystem generateFrom_measurableCylinders.symm
      isPiSystem_measurableCylinders ?_ ?_
    · intro s hs
      obtain ⟨I, S, _, rfl⟩ := (mem_measurableCylinders s).mp hs
      obtain ⟨ι, _, u, he, hd⟩ := cylinder_eq_iUnion_leafCylinder I S
      change Measurable (fun w => A w (I.restrict ⁻¹' S))
      simp_rw [he, measure_iUnion hd (fun i => measurableSet_leafCylinder (u i)), hA]
      exact Measurable.tsum fun i => (hm (u i)).indicator hG
    · simp_rw [← leafCylinder_nil, hA]
      exact (hm []).indicator hG
  · intro w hfin hcon u
    have hw : w ∈ G := ⟨hfin, hcon⟩
    rw [hA, indicator_of_mem hw]

end GrowthFragmentationMartingales.N26
