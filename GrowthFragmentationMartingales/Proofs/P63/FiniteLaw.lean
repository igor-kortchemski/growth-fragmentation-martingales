/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P61.MapWeights

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P63

/-- Write a measurable Boltzmann event as a normalized sum over its finite isomorphism classes. -/
theorem boltzmannLaw_apply (q : ℕ → ℝ≥0) (ℓ : ℕ) {S : Set BMap} (hS : MeasurableSet S) :
    boltzmannLaw q ℓ S =
      (∑' x : {x : allMapClasses ℓ // Quotient.out x.val ∈ S},
        (Quotient.out x.val.val).weight q) / partWfull q ℓ := by
  classical
  rw [boltzmannLaw, Measure.sum_apply _ hS, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  let T : Set (allMapClasses ℓ) := {x | Quotient.out x.val ∈ S}
  let w (x : allMapClasses ℓ) := (Quotient.out x.val).weight q * (partWfull q ℓ)⁻¹
  calc
    _ = ∑' x : allMapClasses ℓ, T.indicator w x := by
      apply tsum_congr
      intro x
      rw [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul, div_eq_mul_inv]
      by_cases hx : Quotient.out x.val ∈ S
      · simp [hx, T, w]
      · simp [hx, T]
    _ = ∑' x : T, w x.val := (tsum_subtype T w).symm

theorem class_size_unique {ℓ n k : ℕ} {x : Quotient BMap.isoSetoid}
    (hn : x ∈ mapClasses ℓ n) (hk : x ∈ mapClasses ℓ k) : n = k := by
  have hn' := (P61.mapClass_out_constraints ⟨x, hn⟩).2.2
  have hk' := (P61.mapClass_out_constraints ⟨x, hk⟩).2.2
  exact hn'.symm.trans hk'

/-- A finite class belongs to exactly one vertex-count stratum. -/
noncomputable def mapClassesSigmaEquiv (ℓ : ℕ) :
    (Σ n : ℕ, mapClasses ℓ n) ≃ allMapClasses ℓ := by
  classical
  let F : (Σ n : ℕ, mapClasses ℓ n) → allMapClasses ℓ := fun x =>
    ⟨x.2.val, mem_iUnion.mpr ⟨x.1, x.2.property⟩⟩
  have hF : Function.Bijective F := by
    constructor
    · intro a b h
      have hab : a.2.val = b.2.val := congrArg Subtype.val h
      have hsize := class_size_unique a.2.property (show a.2.val ∈ mapClasses ℓ b.1 by
        rw [hab]
        exact b.2.property)
      obtain ⟨n, x⟩ := a
      obtain ⟨k, y⟩ := b
      dsimp only at hsize
      subst k
      exact congrArg (Sigma.mk n) (Subtype.ext hab)
    · intro a
      obtain ⟨n, hn⟩ := mem_iUnion.mp a.property
      exact ⟨⟨n, a.val, hn⟩, rfl⟩
  exact Equiv.ofBijective F hF

theorem mapClassesSigmaEquiv_val (ℓ : ℕ) (x : Σ n : ℕ, mapClasses ℓ n) :
    (mapClassesSigmaEquiv ℓ x).val = x.2.val := rfl

/-- The partition function sums over the same class type as the finite Boltzmann law
at positive perimeter. -/
theorem partWfull_eq_tsum (q : ℕ → ℝ≥0) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    partWfull q ℓ = ∑' x : allMapClasses ℓ, (Quotient.out x.val).weight q := by
  rw [partWfull, ite_eq_right hℓ.ne', ← (mapClassesSigmaEquiv ℓ).tsum_eq, ENNReal.tsum_sigma']
  rfl

/-- Summing a finite product over a product of class types factors coordinatewise. -/
theorem tsum_fin_product {k : ℕ} {α : Fin k → Type*} (w : ∀ i, α i → ℝ≥0∞) :
    (∑' x : ∀ i, α i, ∏ i, w i (x i)) = ∏ i, ∑' a : α i, w i a := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have : Unique (∀ i : Fin 0, α i) :=
      ⟨⟨fun i => Fin.elim0 i⟩, fun _ => funext (fun i => Fin.elim0 i)⟩
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul]
  | succ k ih =>
    rw [← (Fin.consEquiv α).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rw [ih]

/-- A weight-preserving equivalence with a product of filling classes
evaluates the normalized weight of the exploration fibre. -/
theorem normalized_weight_of_fillingEquiv (q : ℕ → ℝ≥0) {ℓ k : ℕ} {S : Set BMap}
    (L : Fin k → ℕ) (hL : ∀ i, 0 < L i)
    (w₀ : ℝ≥0∞)
    (E : {x : allMapClasses ℓ // Quotient.out x.val ∈ S} ≃
      ((i : Fin k) → allMapClasses (L i)))
    (hw : ∀ x, (Quotient.out x.val.val).weight q =
      w₀ * ∏ i, (Quotient.out ((E x) i).val).weight q) :
    (∑' x : {x : allMapClasses ℓ // Quotient.out x.val ∈ S},
        (Quotient.out x.val.val).weight q) / partWfull q ℓ =
      w₀ / partWfull q ℓ * ∏ i, partWfull q (L i) := by
  simp only [hw, ENNReal.tsum_mul_left]
  rw [E.tsum_eq (fun y => ∏ i, (Quotient.out (y i).val).weight q)]
  have hprod :
      (∑' y : ∀ i, allMapClasses (L i), ∏ i, (Quotient.out (y i).val).weight q) =
        ∏ i, partWfull q (L i) := by
    simpa only [partWfull_eq_tsum q (hL _)] using
      (tsum_fin_product (α := fun i => allMapClasses (L i))
        (fun _ x => (Quotient.out x.val).weight q))
  rw [hprod]
  simp only [div_eq_mul_inv]
  ac_rfl

/-- The finite probability identity in eq:peellaw1 follows from a measurable
fibre equivalence that preserves the product weight. -/
theorem boltzmannLaw_of_fillingEquiv (q : ℕ → ℝ≥0) {ℓ k : ℕ} {S : Set BMap}
    (hS : MeasurableSet S) (L : Fin k → ℕ) (hL : ∀ i, 0 < L i)
    (w₀ : ℝ≥0∞)
    (E : {x : allMapClasses ℓ // Quotient.out x.val ∈ S} ≃
      ((i : Fin k) → allMapClasses (L i)))
    (hw : ∀ x, (Quotient.out x.val.val).weight q =
      w₀ * ∏ i, (Quotient.out ((E x) i).val).weight q) :
    boltzmannLaw q ℓ S = w₀ / partWfull q ℓ * ∏ i, partWfull q (L i) := by
  rw [boltzmannLaw_apply q ℓ hS]
  exact normalized_weight_of_fillingEquiv q L hL w₀ E hw

end GrowthFragmentationMartingales.P63
