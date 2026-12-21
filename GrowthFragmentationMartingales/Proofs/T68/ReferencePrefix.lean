/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.OrientedPath
public import Mathlib.Probability.Independence.Basic

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.T68

theorem ofReference_discovery_iff (z : ℤ × Bool) (k : ℕ) :
    OrientedStep.ofReference z = .discovery k ↔ z.1 = k := by
  obtain ⟨j, b⟩ := z
  cases j <;> simp [OrientedStep.ofReference]

theorem ofReference_gluing_iff (z : ℤ × Bool) (j : ℕ) (b : Bool) :
    OrientedStep.ofReference z = .gluing j b ↔ z = (Int.negSucc j, b) := by
  obtain ⟨k, a⟩ := z
  cases k with
  | ofNat k => simp [OrientedStep.ofReference]
  | negSucc k =>
    have h : (-1 - Int.negSucc k).toNat = k := by omega
    simp [OrientedStep.ofReference, h]

/-- Fair orientations combine at discoveries and remain distinct at gluings. -/
theorem reference_letter_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℤ × Bool} (hZ : Measurable Z) {q : ℕ → ℝ≥0} {γ : ℝ}
    (hν : ∀ k, 0 ≤ stepLaw q γ k)
    (hAtom : ∀ k b, μ (Z ⁻¹' {(k, b)}) = ENNReal.ofReal (stepLaw q γ k / 2))
    (s : OrientedStep) : μ {w | OrientedStep.ofReference (Z w) = s} =
      ENNReal.ofReal (s.rate q γ) := by
  cases s with
  | discovery k =>
    have he : {w | OrientedStep.ofReference (Z w) = .discovery k} =
        Z ⁻¹' {((k : ℤ), false)} ∪ Z ⁻¹' {((k : ℤ), true)} := by
      ext w
      rw [mem_ofPred_eq, ofReference_discovery_iff]
      rcases h : Z w with ⟨j, b⟩
      cases b <;> simp [h]
    have hd : Disjoint (Z ⁻¹' {((k : ℤ), false)}) (Z ⁻¹' {((k : ℤ), true)}) :=
      disjoint_left.mpr (fun _ hw hw' => by
        have h := (mem_singleton_iff.mp hw).symm.trans (mem_singleton_iff.mp hw')
        exact Bool.noConfusion (congrArg Prod.snd h))
    rw [he, measure_union hd (hZ (measurableSet_singleton _)), hAtom, hAtom,
      ← ENNReal.ofReal_add (div_nonneg (hν k) (by norm_num)) (div_nonneg (hν k) (by norm_num)),
      OrientedStep.rate, add_halves]
  | gluing j b =>
    have he : {w | OrientedStep.ofReference (Z w) = .gluing j b} = Z ⁻¹' {(Int.negSucc j, b)} := by
      ext w
      exact ofReference_gluing_iff _ _ _
    rw [he, hAtom, OrientedStep.rate]

/-- The probability of an oriented reference prefix is a product of the
categorical masses, with no artificial bit attached to a discovery. -/
theorem reference_prefix_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Z : ℕ → Ω → ℤ × Bool) (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    {q : ℕ → ℝ≥0} {γ : ℝ} (hν : ∀ k, 0 ≤ stepLaw q γ k)
    (hAtom : ∀ i k b, μ (Z i ⁻¹' {(k, b)}) = ENNReal.ofReal (stepLaw q γ k / 2))
    {n : ℕ} (word : Fin n → OrientedStep) :
    μ {w | ∀ i : Fin n, OrientedStep.ofReference (Z i w) = word i} =
      ∏ i : Fin n, ENNReal.ofReal ((word i).rate q γ) := by
  let f (i : Fin n) : Set (ℤ × Bool) := {z | OrientedStep.ofReference z = word i}
  have he : {w | ∀ i : Fin n, OrientedStep.ofReference (Z i w) = word i} =
      ⋂ i ∈ (Finset.univ : Finset (Fin n)), Z i ⁻¹' f i := by
    ext w
    simp [f]
  have hi := hind.precomp (g := fun i : Fin n => i.val) Fin.val_injective
  rw [he, hi.measure_inter_preimage_eq_mul _ (fun i _ => (f i).to_countable.measurableSet)]
  exact Finset.prod_congr rfl fun i _ => reference_letter_mass (hZ i) hν (hAtom i) (word i)

end GrowthFragmentationMartingales.T68
