/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.FiniteNormalization
public import GrowthFragmentationMartingales.Proofs.P63.InfiniteNoHoles
public import GrowthFragmentationMartingales.Proofs.P64.Volume

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68R

/-- A finite collection of prescribed ordinary peeling histories. Each
child is a test of the actual filling at one ordered hole of its parent. -/
inductive OrdinaryRestartTree : ℕ → Type 1 where
  | leaf (ℓ : ℕ) (B : Set BMap) (hB : MeasurableSet B) : OrdinaryRestartTree ℓ
  | node {ℓ : ℕ} (A : EdgePeelingAlgorithm) (n : ℕ) (m : BMap)
      (hm : Finite m.Dart) (hp : m.perimeter = 2 * ℓ)
      (children : ∀ i : Fin (A.explore m n).holes.length,
        OrdinaryRestartTree ((A.explore m n).holes[i].length / 2)) :
      OrdinaryRestartTree ℓ

namespace OrdinaryRestartTree

/-- Restricting an isomorphism-invariant test to finite maps gives a
measurable set by enumerating the finite rooted isomorphism classes. -/
private theorem measurable_finite_event {S : Set BMap} (hS : FiniteIsoInvariant S) :
    MeasurableSet {m : BMap | Finite m.Dart ∧ m ∈ S} := by
  let : ∀ k, Countable (allMapClasses k) := countable_allMapClasses
  have he : {m : BMap | Finite m.Dart ∧ m ∈ S} =
      ⋃ x : {x : Σ k : ℕ, allMapClasses k // Quotient.out x.2.val ∈ S},
        {m : BMap | (Quotient.out x.val.2.val).Iso m} := by
    ext m
    constructor
    · rintro ⟨hm, hs⟩
      have hf : m ∈ {m : BMap | Finite m.Dart} := hm
      rw [finiteDart_eq_iUnion] at hf
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hf
      exact Set.mem_iUnion.mpr ⟨⟨x, (hS (allMapClasses_out_finite x.2) hx).mpr hs⟩, hx⟩
    · intro h
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp h
      obtain ⟨F⟩ := nonempty_mapIso hx
      exact ⟨@Finite.of_equiv _ _ (allMapClasses_out_finite x.val.2) F.darts,
        (hS (allMapClasses_out_finite x.val.2) hx).mp x.property⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro x
  let : Finite (Quotient.out x.val.2.val).Dart := allMapClasses_out_finite x.val.2
  exact measurable_finiteIsoClass _

/-- The event tests nested fillings in the given map, using the ordered
holes of each realized history to select the next fillings. -/
noncomputable def event {ℓ : ℕ} : OrdinaryRestartTree ℓ → Set BMap
  | .leaf _ B _ => B
  | .node A n m _ _ children =>
      let B (i : ℕ) := if hi : i < (A.explore m n).holes.length then
        (children ⟨i, hi⟩).event else univ
      {u | Finite u.Dart ∧ (A.explore m n).Same (A.explore u n) ∧
        HolesFilledIn (A.explore u n) B ∅}

theorem measurableSet_event {ℓ : ℕ} (tree : OrdinaryRestartTree ℓ) :
    MeasurableSet tree.event := by
  cases tree with
  | leaf _ _ hB => exact hB
  | node A n m hm hp children =>
    exact measurable_finite_event (joint_finiteIsoInvariant A n _ ∅)

/-- The product obtained by restarting at the half-perimeter of each hole. -/
noncomputable def mass (q : ℕ → NNReal) {ℓ : ℕ} : OrdinaryRestartTree ℓ → ℝ≥0∞
  | .leaf ℓ B _ => boltzmannLaw q ℓ B
  | @OrdinaryRestartTree.node ℓ A n m _ _ children =>
      boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n)} *
        ∏ i, (children i).mass q

/-- The ordinary filling identity iterates to every finite tree of
prescribed peeling histories and tests of the terminal fillings. -/
theorem measure_event {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (tree : OrdinaryRestartTree ℓ) :
    boltzmannLaw q ℓ tree.event = tree.mass q := by
  induction tree with
  | leaf => rfl
  | @node ℓ A n m hm hp children ih =>
    let B (i : ℕ) := if hi : i < (A.explore m n).holes.length then
      (children ⟨i, hi⟩).event else univ
    have hB (i : ℕ) : MeasurableSet (B i) := by
      unfold B
      split
      · exact measurableSet_event _
      · exact MeasurableSet.univ
    calc
      _ = boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n) ∧
          HolesFilledIn (A.explore u n) B ∅} := by
        apply measure_congr
        filter_upwards [P64.ae_finiteDart_boltzmannLaw q ℓ] with u hu
        exact propext (and_iff_right hu)
      _ = _ := by
        rw [boltzmannLaw_explore_fillings hq A n ℓ hp B hB]
        change _ = boltzmannLaw q ℓ {u | (A.explore m n).Same (A.explore u n)} *
          ∏ i, (children i).mass q
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        simpa [B, i.isLt] using ih i

end OrdinaryRestartTree
end GrowthFragmentationMartingales.T68R
