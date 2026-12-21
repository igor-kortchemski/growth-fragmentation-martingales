/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Area.Boundary

public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace GrowthFragmentationMartingales.N26

open N20 Kernel Preorder

private noncomputable def childProb (m : Ulam → ℝ≥0∞) (u : Ulam) (j : ℕ) : ℝ≥0∞ :=
  if m u = 0 then if j = 0 then 1 else 0 else m (j :: u) / m u

private theorem childProb_sum {m : Ulam → ℝ≥0∞} (hfin : ∀ u, m u ≠ ⊤)
    (hcon : ∀ u, m u = ∑' j : ℕ, m (j :: u)) (u : Ulam) :
    ∑' j, childProb m u j = 1 := by
  by_cases hu : m u = 0
  · simp [childProb, hu]
  · simp only [childProb, ite_eq_right hu, div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, ← hcon u, ENNReal.mul_inv_cancel hu (hfin u)]

private theorem childProb_mul {m : Ulam → ℝ≥0∞} (hfin : ∀ u, m u ≠ ⊤)
    (hcon : ∀ u, m u = ∑' j : ℕ, m (j :: u)) (u : Ulam) (j : ℕ) :
    childProb m u j * m u = m (j :: u) := by
  by_cases hu : m u = 0
  · have hj : m (j :: u) ≤ m u := by
      rw [hcon u]
      exact ENNReal.le_tsum (f := fun k : ℕ => m (k :: u)) j
    simp [hu, le_zero_iff.mp (hu ▸ hj)]
  · rw [childProb, ite_eq_right hu, div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hu (hfin u), mul_one]

private def historyAddress (n : ℕ) (r : Finset.Iic n → ℕ) : Ulam :=
  (List.ofFn fun i : Fin n => r ⟨i.val + 1, Finset.mem_Iic.mpr i.isLt⟩).reverse

private def tailLeaf (r : ℕ → ℕ) (i : ℕ) : ℕ := r (i + 1)

private theorem measurable_tailLeaf : Measurable tailLeaf :=
  Measurable.of_eval fun i => measurable_pi_apply (i + 1)

private noncomputable def transition (m : Ulam → ℝ≥0∞) (n : ℕ) :
    Kernel (Finset.Iic n → ℕ) ℕ :=
  ⟨fun r => Measure.count.withDensity (childProb m (historyAddress n r)), measurable_of_countable _⟩

private theorem transition_markov {m : Ulam → ℝ≥0∞} (hfin : ∀ u, m u ≠ ⊤)
    (hcon : ∀ u, m u = ∑' j : ℕ, m (j :: u)) (n : ℕ) : IsMarkovKernel (transition m n) := by
  refine ⟨fun r => ⟨?_⟩⟩
  change Measure.count.withDensity (childProb m (historyAddress n r)) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count]
  exact childProb_sum hfin hcon _

private noncomputable def cylinderTest (a : ℝ≥0∞) (u : Ulam) : (ℕ → ℕ) → ℝ≥0∞ :=
  (tailLeaf ⁻¹' leafCylinder u).indicator (fun _ => a)

private theorem measurable_cylinderTest (a : ℝ≥0∞) (u : Ulam) : Measurable (cylinderTest a u) :=
  measurable_const.indicator (measurable_tailLeaf (measurableSet_leafCylinder u))

private theorem cylinderTest_dependsOn (a : ℝ≥0∞) (u : Ulam) :
    DependsOn (cylinderTest a u) (Set.Iic u.length) := by
  classical
  intro r s hrs
  have he : leafAncestor (tailLeaf r) u.length = leafAncestor (tailLeaf s) u.length :=
    leafAncestor_eq_iff.mpr fun i => hrs (i.val + 1) i.isLt
  simp only [cylinderTest, indicator_apply, mem_preimage, leafCylinder, mem_ofPred_eq, he]

private theorem cylinderTest_update (a : ℝ≥0∞) (u : Ulam) (j k : ℕ) (r : ℕ → ℕ) :
    cylinderTest a (j :: u) (update r (u.length + 1) k) =
      if k = j then cylinderTest a u r else 0 := by
  classical
  have he : leafAncestor (tailLeaf (update r (u.length + 1) k)) u.length =
      leafAncestor (tailLeaf r) u.length := by
    apply leafAncestor_eq_iff.mpr
    intro i
    change update r (u.length + 1) k (i.val + 1) = r (i.val + 1)
    have hi : i.val + 1 ≠ u.length + 1 := by have := i.isLt; omega
    exact update_of_ne hi k r
  simp only [cylinderTest, indicator_apply, mem_preimage, mem_leafCylinder_cons]
  change (if update r (u.length + 1) k (u.length + 1) = j ∧ _ then a else 0) = _
  simp only [update_self, leafCylinder, mem_ofPred_eq, he]
  by_cases h : k = j <;> by_cases hu : leafAncestor (tailLeaf r) u.length = u <;> simp [h, hu]

private theorem lmarginal_cylinderTest_succ {m : Ulam → ℝ≥0∞}
    [∀ n, IsMarkovKernel (transition m n)] (a : ℝ≥0∞) (u : Ulam) (j : ℕ) :
    lmarginalPartialTraj (transition m) u.length (u.length + 1) (cylinderTest a (j :: u)) =
      fun r => childProb m u j * cylinderTest a u r := by
  funext r
  rw [lmarginalPartialTraj_succ (κ := transition m) _ (measurable_cylinderTest a (j :: u))]
  simp_rw [cylinderTest_update]
  change (∫⁻ k, (if k = j then cylinderTest a u r else 0)
    ∂Measure.count.withDensity (childProb m (historyAddress u.length (frestrictLe u.length r)))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _) (measurable_of_countable _), lintegral_count]
  rw [tsum_eq_single j]
  · by_cases hr : tailLeaf r ∈ leafCylinder u
    · have he : historyAddress u.length (frestrictLe u.length r) = u := hr
      simp [he]
    · simp [cylinderTest, hr]
  · intro k hk
    simp [hk]

private theorem lmarginal_cylinderTest {m : Ulam → ℝ≥0∞} (hfin : ∀ u, m u ≠ ⊤)
    (hcon : ∀ u, m u = ∑' j : ℕ, m (j :: u)) (u : Ulam) (r : ℕ → ℕ) :
    lmarginalPartialTraj (transition m) 0 u.length (cylinderTest (m []) u) r = m u := by
  classical
  have := transition_markov hfin hcon
  induction u with
  | nil =>
    simp only [List.length_nil]
    rw [lmarginalPartialTraj_le _ (Nat.zero_le _) (measurable_cylinderTest _ _)]
    simp [cylinderTest, leafCylinder, leafAncestor]
  | cons j u ih =>
    simp only [List.length_cons]
    rw [← lmarginalPartialTraj_self (Nat.zero_le u.length) (Nat.le_succ _) (measurable_cylinderTest _ _),
      show _ = _ from lmarginal_cylinderTest_succ (m := m) (m []) u j]
    change (∫⁻ z, childProb m u j * cylinderTest (m []) u (updateFinset r _ z)
      ∂partialTraj (transition m) 0 u.length (frestrictLe 0 r)) = _
    let f (z : Finset.Iic u.length → ℕ) := cylinderTest (m []) u (updateFinset r _ z)
    have hf : Measurable f := (measurable_cylinderTest _ _).comp measurable_updateFinset
    calc
      _ = childProb m u j * ∫⁻ z, f z ∂partialTraj (transition m) 0 u.length (frestrictLe 0 r) :=
        lintegral_const_mul _ hf
      _ = m (j :: u) := (congrArg (childProb m u j * ·) ih).trans (childProb_mul hfin hcon u j)

/-- Extend finite consistent masses to the leaves using the conditional daughter probabilities. -/
theorem exists_boundaryMeasure (m : Ulam → ℝ≥0∞) (hfin : ∀ u, m u ≠ ⊤)
    (hcon : ∀ u, m u = ∑' j : ℕ, m (j :: u)) :
    ∃ ν : Measure (ℕ → ℕ), ∀ u, ν (leafCylinder u) = m u := by
  classical
  have := transition_markov hfin hcon
  let r : ℕ → ℕ := fun _ => 0
  let P := traj (X := fun _ => ℕ) (transition m) 0 (frestrictLe 0 r)
  refine ⟨m [] • P.map tailLeaf, fun u => ?_⟩
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply measurable_tailLeaf (measurableSet_leafCylinder u)]
  rw [← MeasureTheory.setLIntegral_const, ← lintegral_indicator (measurable_tailLeaf (measurableSet_leafCylinder u))]
  change (∫⁻ s, cylinderTest (m []) u s ∂P) = m u
  have he (s : ℕ → ℕ) : cylinderTest (m []) u s =
      cylinderTest (m []) u (updateFinset r (Finset.Iic u.length) (frestrictLe u.length s)) := by
    apply cylinderTest_dependsOn
    intro i hi
    exact (show updateFinset r (Finset.Iic u.length) (frestrictLe u.length s) i = s i by
      rw [updateFinset, dite_eq_left (Finset.mem_Iic.mpr (Set.mem_Iic.mp hi))]; rfl).symm
  rw [lintegral_congr he]
  let f (z : Finset.Iic u.length → ℕ) := cylinderTest (m []) u (updateFinset r _ z)
  have hf : Measurable f := (measurable_cylinderTest _ _).comp measurable_updateFinset
  calc
    _ = ∫⁻ z, f z ∂P.map (frestrictLe u.length) := (lintegral_map hf (measurable_frestrictLe _)).symm
    _ = m u := by
      have hmap : P.map (frestrictLe u.length) =
          partialTraj (transition m) 0 u.length (frestrictLe 0 r) :=
        traj_map_frestrictLe_apply (X := fun _ => ℕ) (κ := transition m) 0 u.length (frestrictLe 0 r)
      rw [hmap]
      exact lmarginal_cylinderTest hfin hcon u r

/-- Extend a measurable family of consistent cylinder masses on its measurable set of validity. -/
theorem exists_measurable_boundaryMeasure {Ω : Type*} [MeasurableSpace Ω]
    (m : Ω → Ulam → ℝ≥0∞) (hm : ∀ u, Measurable (fun w => m w u)) :
    ∃ A : Ω → Measure (ℕ → ℕ), Measurable A ∧ ∀ w,
      (∀ u, m w u ≠ ⊤) → (∀ u, m w u = ∑' j : ℕ, m w (j :: u)) →
        ∀ u, A w (leafCylinder u) = m w u :=
  exists_measurable_boundaryMeasure_of_exists m hm exists_boundaryMeasure

end GrowthFragmentationMartingales.N26
