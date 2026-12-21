/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.CutIntegral
public import GrowthFragmentationMartingales.Proofs.L32.CutProducts

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N6

theorem cutPrefixRank_injOn {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (t : ℝ≥0) (d : KilledDriver) (hf : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤) :
    InjOn (cutPrefixRank (α := α) hx t d)
      {j | negJumpTime (cutPrefix (α := α) hx t d) j ≤ (t : ℝ≥0∞)} := by
  obtain ⟨e, he⟩ := exists_equiv_cutPrefix hx hq t d hf
  intro i hi j hj hij
  let i' : {j : ℕ // negJumpTime (cutPrefix (α := α) hx t d) j ≤ (t : ℝ≥0∞)} := ⟨i, hi⟩
  let j' : {j : ℕ // negJumpTime (cutPrefix (α := α) hx t d) j ≤ (t : ℝ≥0∞)} := ⟨j, hj⟩
  have heq : e i' = e j' := Subtype.ext ((he i').2.2.trans (hij.trans (he j').2.2.symm))
  exact congrArg Subtype.val (e.injective heq)

theorem cutWindowRank_injOn {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (t : ℝ≥0) (d : KilledDriver) (hf : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤) :
    let f := motherPath α x d
    let g := cutPrefix (α := α) hx t d
    let P (j : ℕ) := negJumpTime g j ≤ (t : ℝ≥0∞)
    let L (j : ℕ) := 0 < f t ∧ negJumpTime (restartedMother α x t d) j ≠ ⊤
    InjOn (Sum.elim (cutPrefixRank (α := α) hx t d) (futureRank α x t d))
      {i | Sum.elim P L i} := by
  classical
  dsimp only
  by_cases hlive : 0 < motherPath α x d t
  · have hP (j : ℕ) (hj : negJumpTime (cutPrefix (α := α) hx t d) j ≤ (t : ℝ≥0∞)) :
        pastRankSelected (α := α) hx t d j := by
      obtain ⟨e, he⟩ := exists_equiv_cutPrefix hx hq t d hf
      let i : {j : ℕ // negJumpTime (cutPrefix (α := α) hx t d) j ≤ (t : ℝ≥0∞)} := ⟨j, hj⟩
      have hh := (he i).1
      change negJumpTime (motherPath α x d) (e i) = negJumpTime (cutPrefix (α := α) hx t d) j at hh
      have hg : cutPrefix (α := α) hx t d = (stoppedMother (α := α) hx t d).1 := by
        rw [cutPrefix, ite_eq_left hlive]
      have ht := hh.trans (congrArg (fun p => negJumpTime p j) hg)
      exact ⟨ht ▸ ne_top_of_le_ne_top ENNReal.coe_ne_top (e i).2, e i, ht⟩
    rw [show cutPrefixRank (α := α) hx t d = pastRank (α := α) hx t d by
      funext j; rw [cutPrefixRank, ite_eq_left hlive]]
    apply (cutDaughterRank_injOn (α := α) hx t d).mono
    intro i hi
    cases i with
    | inl j => exact hP j hi
    | inr j => exact (futureRank_selected_of_realized hx hq d hlive hf hi.2).1
  · intro i hi j hj hij
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (cutPrefixRank_injOn hx hq t d hf hi hj hij)
      | inr j => exact (hlive hj.1).elim
    | inr i => exact (hlive hi.1).elim

/-- On each fixed mother driver, the prefix and restart rows can be taken from
independent arrays while retaining the whole past and the next cutoff. -/
theorem lintegral_actualCutRows {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (t : ℝ≥0) (d : KilledDriver) (hf : jumpPowerSum (motherPath α x d) q ⊤ ≠ ⊤)
    (ν : Measure DrivingArray) [IsProbabilityMeasure ν] (n : ℕ)
    (H : CutObservation t → ℝ≥0∞) (hH : Measurable H) :
    let f := motherPath α x d
    let g := cutPrefix (α := α) hx t d
    let N := Measure.infinitePi fun _ : ℕ => ν
    (∫⁻ D, H ((fun s : Iic t => assemblePopulation α (negJumpTime f) (negJumpSize f) D (f s) s),
      truncateGenerations (n + 1) (fun v =>
        assemblePopulation α (negJumpTime f) (negJumpSize f) D (f (t + v)) (t + v))) ∂N) =
      ∫⁻ Dnew, ∫⁻ Dold,
        H (joinCutRows (negJumpTime g) (fun s => f s)
          (cutRootFuture α n (f t) (motherRestartDriver α x t d) Dnew)
          (fun j => actualCutRow α (cutRowSize g j) t (negJumpTime g j).toNNReal n (Dold j))) ∂N ∂N := by
  classical
  let f := motherPath α x d
  let g := cutPrefix (α := α) hx t d
  let N := Measure.infinitePi fun _ : ℕ => ν
  let S : Set CutDaughter := {i | Sum.elim (fun j => negJumpTime g j ≤ (t : ℝ≥0∞))
    (fun j => 0 < f t ∧ negJumpTime (restartedMother α x t d) j ≠ ⊤) i}
  let r := Sum.elim (cutPrefixRank (α := α) hx t d) (futureRank α x t d)
  let F (A : CutDaughter → DrivingArray) :=
    H (joinCutRows (negJumpTime g) (fun s => f s)
      (cutRootFuture α n (f t) (motherRestartDriver α x t d) (fun j => A (.inr j)))
      (fun j => actualCutRow α (cutRowSize g j) t (negJumpTime g j).toNNReal n (A (.inl j))))
  have hF : Measurable F := hH.comp (measurable_joinCutRows (fun _ => measurable_const)
    measurable_const (measurable_cutRootFuture measurable_const measurable_const
      (fun j => measurable_pi_apply (Sum.inr j : CutDaughter)) α n) (fun j =>
        measurable_actualCutRow measurable_const measurable_const (measurable_pi_apply (Sum.inl j : CutDaughter)) α t n))
  have hc : ∀ A B, EqOn A B S → F A = F B := by
    intro A B h
    apply congrArg H
    have hC : cutRootFuture α n (f t) (motherRestartDriver α x t d) (fun j => A (.inr j)) =
        cutRootFuture α n (f t) (motherRestartDriver α x t d) (fun j => B (.inr j)) := by
      unfold cutRootFuture
      by_cases hlive : 0 < f t
      · rw [ite_eq_left hlive, ite_eq_left hlive]
        apply congrArg (truncateGenerations (n + 1))
        funext s
        unfold assemblePopulation
        congr 1
        apply Measure.sum_congr
        intro j
        let b := negJumpTime (restartedMother α x t d) j
        let z := negJumpSize (restartedMother α x t d) j
        change daughterContribution α b z (A (.inr j)) s = daughterContribution α b z (B (.inr j)) s
        by_cases hj : negJumpTime (restartedMother α x t d) j ≠ ⊤
        · rw [h (show Sum.inr j ∈ S from ⟨hlive, hj⟩)]
        · have hb : b = ⊤ := not_ne_iff.mp hj
          simp only [daughterContribution, hb, top_le_iff, ENNReal.coe_ne_top, ite_false]
      · rw [ite_eq_right hlive, ite_eq_right hlive]
    rw [hC]
    apply Prod.ext <;> funext s <;> simp only [joinCutRows] <;> congr 1 <;>
      apply Measure.sum_congr <;> intro j <;> by_cases hj : negJumpTime g j ≤ (t : ℝ≥0∞)
    all_goals first
    | rw [ite_eq_left hj, ite_eq_left hj, h (show Sum.inl j ∈ S from hj)]
    | rw [ite_eq_right hj, ite_eq_right hj]
  have hzip := measurePreserving_sumRows (I := ℕ) (J := ℕ) ν ν
  change _ = ∫⁻ Dnew, ∫⁻ Dold, F (Sum.elim Dold Dnew) ∂N ∂N
  calc
    _ = ∫⁻ D : ℕ → DrivingArray, F (D ∘ r) ∂N := by
      apply lintegral_congr
      intro D
      apply congrArg H
      exact Prod.ext (funext fun s => assemblePopulation_past_cutRows hx hq t d hf D n s)
        (funext fun s => assemblePopulation_future_cutRows hx hq t d hf D n s)
    _ = ∫⁻ A : CutDaughter → DrivingArray, F A ∂Measure.infinitePi (fun _ => ν) :=
      lintegral_reindex_rows ν r S (cutWindowRank_injOn hx hq t d hf) F hF hc
    _ = ∫⁻ Dnew, ∫⁻ Dold, F (Sum.elim Dold Dnew) ∂N ∂N := by
      have h := hzip.lintegral_comp hF
      have he : Sum.elim (fun _ : ℕ => ν) (fun _ : ℕ => ν) = fun _ => ν := by
        funext i; cases i <;> rfl
      rw [he] at h
      rw [← h]
      exact lintegral_prod_symm _ (hF.comp hzip.measurable).aemeasurable

end GrowthFragmentationMartingales.N6
