/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.RestartIdentification
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

/-- On a countably encoded stopped history, the single-cylinder
products for rectangular filling tests imply the conditional
row law for all measurable filling tests. -/
theorem restartCond_of_countableCylinders
    {W A E I : Type*} [Fintype I] [MeasurableSpace W] [MeasurableSpace A]
    [Countable A] [MeasurableSingletonClass A] [MeasurableSpace E]
    (μ : Measure W) [IsFiniteMeasure μ]
    {H : W → A} (hH : Measurable H) {Y : W → I → E} (hY : Measurable Y)
    (Q : A → I → Measure E) [∀ a i, IsProbabilityMeasure (Q a i)]
    (hcyl : ∀ a (T : I → Set E), (∀ i, MeasurableSet (T i)) →
      μ {w | H w = a ∧ Y w ∈ Set.pi univ T} = μ (H ⁻¹' {a}) * ∏ i, Q a i (T i)) :
    ∀ (S : Set A) (T : Set (I → E)), MeasurableSet S → MeasurableSet T →
      μ {w | H w ∈ S ∧ Y w ∈ T} = ∫⁻ a in S, Measure.pi (Q a) T ∂(μ.map H) := by
  have ha (a : A) (T : Set (I → E)) (ht : MeasurableSet T) :
      μ {w | H w = a ∧ Y w ∈ T} = μ (H ⁻¹' {a}) * Measure.pi (Q a) T := by
    let C := H ⁻¹' {a}
    let mass := μ C
    let ρ := (μ.restrict C).map Y
    have H (U : Set (I → E)) (hu : MeasurableSet U) :
        ρ U = μ {w | H w = a ∧ Y w ∈ U} := by
      rw [Measure.map_apply hY hu, Measure.restrict_apply (hY hu)]
      congr 1
      ext w
      exact and_comm
    have he : ρ = mass • Measure.pi (Q a) := by
      by_cases h0 : mass = 0
      · have hz : μ.restrict C = 0 := Measure.restrict_eq_zero.mpr h0
        simp [ρ, h0, hz]
      · have htop : mass ≠ ⊤ := measure_ne_top _ _
        have hn : Measure.pi (Q a) = mass⁻¹ • ρ := by
          apply Measure.pi_eq
          intro U hU
          rw [Measure.smul_apply, smul_eq_mul, H _ (MeasurableSet.pi countable_univ fun i _ => hU i),
            hcyl a U hU, ← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
        rw [hn, smul_smul, ENNReal.mul_inv_cancel h0 htop, one_smul]
    rw [← H T ht, he, Measure.smul_apply, smul_eq_mul]
  intro S T _ hT
  let C (a : S) := {w | H w = a.val ∧ Y w ∈ T}
  have he : {w | H w ∈ S ∧ Y w ∈ T} = ⋃ a : S, C a := by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨hw, hy⟩ => ⟨⟨H w, hw⟩, rfl, hy⟩, fun ⟨a, hw, hy⟩ => ⟨hw.symm ▸ a.property, hy⟩⟩
  have hd : Pairwise (fun a b => Disjoint (C a) (C b)) := fun a b hab =>
    Set.disjoint_left.mpr fun w hw hw' => hab (Subtype.ext (hw.1.symm.trans hw'.1))
  have hm (a : S) : MeasurableSet (C a) :=
    (hH (measurableSet_singleton a.val)).inter (hY hT)
  rw [he, measure_iUnion hd hm, lintegral_countable _ (Set.to_countable S)]
  apply tsum_congr
  intro a
  rw [ha a.val T hT, Measure.map_apply hH (measurableSet_singleton a.val), mul_comm]

/-- Seeded restart extensions reproduce cylinder tests when the
revealed history is encoded on a countable space. -/
theorem measurePreserving_appendRestartRow_of_cylinders
    {W A E I : Type*} [Fintype I] [MeasurableSpace W] [MeasurableSpace A] [MeasurableSpace E]
    [Countable A] [MeasurableSingletonClass A]
    {V : I → Type*} [∀ i, MeasurableSpace (V i)]
    (μ : Measure W) [IsProbabilityMeasure μ] (σ : ∀ i, Measure (V i)) [∀ i, IsProbabilityMeasure (σ i)]
    {H : W → A} (hH : Measurable H) {Y : W → I → E} (hY : Measurable Y)
    {p : A → I → ℕ} (hp : Measurable p) (Q : I → ℕ → Measure E)
    [∀ i k, IsProbabilityMeasure (Q i k)] (X : ∀ i, ℕ → V i → E)
    (hX : ∀ i k, MeasurePreserving (X i k) (σ i) (Q i k))
    (hcyl : ∀ a (T : I → Set E), (∀ i, MeasurableSet (T i)) →
      μ {w | H w = a ∧ Y w ∈ Set.pi univ T} = μ (H ⁻¹' {a}) * ∏ i, Q i (p a i) (T i)) :
    MeasurePreserving (appendRestartRow p X) ((μ.map H).prod (Measure.pi σ))
      (μ.map (fun w => (H w, Y w))) :=
  measurePreserving_appendRestartRow μ σ hH hY hp Q X hX
    (restartCond_of_countableCylinders μ hH hY (fun a i => Q i (p a i)) hcyl)

end GrowthFragmentationMartingales.T68R
