/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.TiltedCylinder

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

variable {Ω : Type*} [MeasurableSpace Ω] {c : Characteristics} {α x : ℝ}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} {μ : Measure Ω}

private theorem measurable_select_ancestor {E : Type*} [MeasurableSpace E]
    {F : Ulam → Ω → E} (hF : ∀ u, Measurable (F u)) (n : ℕ) :
    Measurable (fun p : Ω × (ℕ → ℕ) => F (leafAncestor p.2 n) p.1) := by
  intro S hS
  have he : (fun p : Ω × (ℕ → ℕ) => F (leafAncestor p.2 n) p.1) ⁻¹' S =
      ⋃ u : Ulam, Prod.snd ⁻¹' {ℓ | leafAncestor ℓ n = u} ∩ Prod.fst ⁻¹' (F u ⁻¹' S) := by
    ext p
    simp
  rw [he]
  exact MeasurableSet.iUnion fun u =>
    (measurable_snd (measurableSet_leafCylinder n u)).inter (measurable_fst (hF u hS))

/-- The selected leaf's lifetime is a measurable supremum of ancestral birth times. -/
theorem measurable_leafBirthTime (h : IsCellDriving c ξ ζ μ) :
    Measurable (fun p : Ω × (ℕ → ℕ) => leafBirthTime α x (ξ p.1) (ζ p.1) p.2) :=
  Measurable.iSup fun n => measurable_select_ancestor (measurable_birthTime h) n

/-- The tagged path is measurable on the evaluation sigma-field. -/
theorem measurable_taggedPath (h : IsCellDriving c ξ ζ μ) :
    Measurable (fun p : Ω × (ℕ → ℕ) => taggedPath α x (ξ p.1) (ζ p.1) p.2) := by
  apply Measurable.of_eval
  intro t
  let W := Ω × (ℕ → ℕ)
  let b (n : ℕ) (p : W) := birthTime α x (ξ p.1) (ζ p.1) (leafAncestor p.2 n)
  let L (p : W) := leafBirthTime α x (ξ p.1) (ζ p.1) p.2
  let J (n : ℕ) := {p : W | b n p ≤ t ∧ (t : ℝ≥0∞) < b (n + 1) p}
  let D := {p : W | L p ≤ t}
  let F (n : ℕ) (p : W) := (cellAt α x (ξ p.1) (ζ p.1) (leafAncestor p.2 n) t, n)
  have hb (n : ℕ) : Measurable (b n) := measurable_select_ancestor (measurable_birthTime h) n
  have hJ (n : ℕ) : MeasurableSet (J n) :=
    (measurableSet_le (hb n) measurable_const).inter
      (measurableSet_lt measurable_const (hb (n + 1)))
  have hD : MeasurableSet D := measurableSet_le (measurable_leafBirthTime h) measurable_const
  have hF (n : ℕ) : Measurable (F n) :=
    (measurable_select_ancestor (fun u => N6.measurable_cellAt h α x u t) n).prodMk measurable_const
  intro S hS
  let E := {p : W | p ∈ D ∧ (0, 0) ∈ S}
  have hE : MeasurableSet E := by
    by_cases hz : (0, 0) ∈ S
    · simpa [E, hz] using hD
    · simp [E, hz]
  have he : (fun p : W => taggedPath α x (ξ p.1) (ζ p.1) p.2 t) ⁻¹' S =
      E ∪ ⋃ n, J n ∩ F n ⁻¹' S := by
    ext p
    have hzero (hp : p ∈ D) : taggedPath α x (ξ p.1) (ζ p.1) p.2 t = (0, 0) :=
      ite_eq_right (not_lt_of_ge hp)
    constructor
    · intro hp
      by_cases hpt : p ∈ D
      · exact Or.inl ⟨hpt, hzero hpt ▸ hp⟩
      · have ht : (t : ℝ≥0∞) < L p := lt_of_not_ge hpt
        obtain ⟨n, hn, hn'⟩ := exists_birthInterval_of_lt_leafBirthTime ht
        right
        apply mem_iUnion.mpr
        refine ⟨n, ⟨hn, hn'⟩, ?_⟩
        change taggedPath α x (ξ p.1) (ζ p.1) p.2 t ∈ S at hp
        change (cellAt α x (ξ p.1) (ζ p.1) (leafAncestor p.2 n) t, n) ∈ S
        rw [← taggedPath_eq_of_birthInterval hn hn']
        exact hp
    · rintro (⟨hp, hz⟩ | hp)
      · change taggedPath α x (ξ p.1) (ζ p.1) p.2 t ∈ S
        rwa [hzero hp]
      · obtain ⟨n, hn, hFn⟩ := mem_iUnion.mp hp
        change taggedPath α x (ξ p.1) (ζ p.1) p.2 t ∈ S
        rw [taggedPath_eq_of_birthInterval hn.1 hn.2]
        exact hFn
  rw [he]
  exact hE.union (MeasurableSet.iUnion fun n => (hJ n).inter (hF n hS))

end GrowthFragmentationMartingales.N21
