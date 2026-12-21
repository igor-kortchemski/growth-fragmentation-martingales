/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.ReflectionRanks
public import GrowthFragmentationMartingales.Proofs.L32.TemporalDecomposition
public import GrowthFragmentationMartingales.Proofs.L32.CutIntegral

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.C67

open N6

private theorem sum_reflection_prefix {f g : Path} {a : ℝ≥0} {k : ℕ}
    (hk : IsRankedNegJump f k a)
    (e : {j : ℕ // negJumpTime g j ≠ ⊤} ≃ {j : ℕ // negJumpTime f j < (a : ℝ≥0∞)})
    (he : ∀ j, negJumpTime f (e j) = negJumpTime g j ∧ negJumpSize f (e j) = negJumpSize g j)
    (R : ℕ → ℕ) (hR : ∀ j (hj : negJumpTime g j ≠ ⊤), R j = (e ⟨j, hj⟩ : ℕ))
    (D : ℕ → DrivingArray) (t : ℝ≥0) :
    (Measure.sum fun j : ℕ => open Classical in
      if negJumpTime f j ≤ (a : ℝ≥0∞) then
        daughterContribution 0 (negJumpTime f j) (negJumpSize f j) (D j) t else 0) =
      (Measure.sum fun j : ℕ =>
        daughterContribution 0 (negJumpTime g j) (negJumpSize g j) (D (R j)) t) +
      daughterContribution 0 (a : ℝ≥0∞) (negJump f a) (D k) t := by
  classical
  let B (j : ℕ) := daughterContribution 0 (negJumpTime f j) (negJumpSize f j) (D j) t
  let C (j : ℕ) := daughterContribution 0 (negJumpTime g j) (negJumpSize g j) (D (R j)) t
  let I := {j : ℕ | negJumpTime f j < (a : ℝ≥0∞)}
  let J := {j : ℕ | negJumpTime g j ≠ ⊤}
  have h₁ : (Measure.sum fun j : ℕ => if negJumpTime f j ≤ (a : ℝ≥0∞) then B j else 0) =
      (Measure.sum fun j : I => B j) + B k := by
    ext A hA
    simp only [Measure.add_apply, Measure.sum_apply _ hA]
    rw [tsum_subtype I (fun j => B j A)]
    have hsingle : (∑' j : ℕ, (if j = k then B j A else 0)) = B k A :=
      tsum_eq_single k (fun j hj => ite_eq_right hj) |>.trans (ite_eq_left rfl)
    rw [← hsingle, ← ENNReal.tsum_add]
    apply tsum_congr
    intro j
    by_cases hj : j = k
    · subst j
      simp [I, negJumpTime_of_rank hk]
    · have hne : negJumpTime f j ≠ (a : ℝ≥0∞) := by
        intro h
        apply hj
        apply rank_eq_of_time_eq (h ▸ ENNReal.coe_ne_top)
        exact h.trans (negJumpTime_of_rank hk).symm
      by_cases hlt : j ∈ I
      · rw [indicator_of_mem hlt, ite_eq_right hj, add_zero, ite_eq_left (show j ∈ I from hlt).le]
      · have hgt : ¬ negJumpTime f j ≤ (a : ℝ≥0∞) :=
          fun h => hlt (lt_of_le_of_ne h hne)
        simp [hlt, hgt, hj]
  have h₂ : (Measure.sum fun j : I => B j) = Measure.sum C := by
    ext A hA
    simp only [Measure.sum_apply _ hA]
    have heq : (∑' j : J, B (e j) A) = ∑' j : I, B j A :=
      e.tsum_eq (fun j => B j A)
    rw [← heq]
    have hh : (∑' j : J, C j A) = ∑' j, C j A := by
      rw [tsum_subtype J (fun j => C j A)]
      apply tsum_congr
      intro j
      by_cases hj : j ∈ J
      · rw [indicator_of_mem hj]
      · rw [indicator_of_notMem hj]
        have htop : negJumpTime g j = ⊤ := by simpa [J] using hj
        simp [C, daughterContribution, htop, ENNReal.coe_ne_top]
    rw [← hh]
    apply tsum_congr
    intro j
    simp only [B, C, (he j).1, (he j).2, hR j.1 j.2]
    rfl
  change _ = Measure.sum C + _
  rw [h₁, h₂]
  congr 1
  simp only [B, negJumpTime_of_rank hk, negJumpSize_of_rank hk]

set_option maxHeartbeats 600000 in
/-- At the marked split, a population observation uses three disjoint sets
of independent rows: the daughters in the shared prefix, the daughter
born at the cut, and the daughters of the restarted mother. -/
theorem lintegral_assemble_after_reflection {x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (d : KilledDriver) {a : ℝ≥0} (ha : 0 < motherPath 0 x d a)
    (hfin : jumpPowerSum (motherPath 0 x d) q ⊤ ≠ ⊤)
    (g : Path) (hprefix : ∀ s, negJump g s = if s < a then negJump (motherPath 0 x d) s else 0)
    (hj : 0 < negJump (motherPath 0 x d) a)
    (ν : Measure DrivingArray) [IsProbabilityMeasure ν] (s : ℝ≥0)
    {H : Measure (ℝ × ℕ) → ℝ≥0∞} (hH : Measurable H) :
    let f := motherPath 0 x d
    let h := restartedMother 0 x a d
    (∫⁻ D : ℕ → DrivingArray,
      H (assemblePopulation 0 (negJumpTime f) (negJumpSize f) D (f (a + s)) (a + s))
        ∂Measure.infinitePi (fun _ => ν)) =
      ∫⁻ D : Option CutDaughter → DrivingArray,
        H (assemblePopulation 0 (negJumpTime h) (negJumpSize h) (fun j => D (some (.inr j))) (h s) s +
          (Measure.sum fun j : ℕ => daughterContribution 0
            (negJumpTime g j) (negJumpSize g j) (D (some (.inl j))) (a + s)) +
          daughterContribution 0 (a : ℝ≥0∞) (negJump f a) (D none) (a + s))
        ∂Measure.infinitePi (fun _ => ν) := by
  classical
  intro f h
  obtain ⟨k, hk⟩ := exists_rank_of_jumpPowerSum_ne_top hq hfin hj
  obtain ⟨e, he⟩ := exists_equiv_preReflection_ranks hq hfin hprefix
  let R (j : ℕ) := if hj : negJumpTime g j ≠ ⊤ then (e ⟨j, hj⟩ : ℕ) else 0
  have hR (j : ℕ) (hj : negJumpTime g j ≠ ⊤) : R j = (e ⟨j, hj⟩ : ℕ) := dite_eq_left hj
  let r (i : Option CutDaughter) := i.elim k (Sum.elim R (futureRank 0 x a d))
  let S : Set (Option CutDaughter) := {i | i.elim True
    (Sum.elim (fun j => negJumpTime g j ≠ ⊤) (fun j => negJumpTime h j ≠ ⊤))}
  have hlt (j : ℕ) (hj : negJumpTime g j ≠ ⊤) : negJumpTime f (R j) < (a : ℝ≥0∞) := by
    rw [hR j hj]
    exact (e ⟨j, hj⟩).2
  have hL (j : ℕ) (hj : negJumpTime h j ≠ ⊤) := (futureRank_selected_of_realized hx hq d ha hfin hj).1
  have hgt (j : ℕ) (hj : negJumpTime h j ≠ ⊤) :=
    futureRank_gt_cut (hL j hj)
  have htk : negJumpTime f k = (a : ℝ≥0∞) := negJumpTime_of_rank hk
  have hinj : InjOn r S := by
    intro i hi j hj hij
    rcases i with _ | (i | i) <;> rcases j with _ | (j | j)
    · rfl
    · have hEq : R j = k := hij.symm
      exact ((hlt j hj).ne ((congrArg (negJumpTime f) hEq).trans htk)).elim
    · have hEq : futureRank 0 x a d j = k := hij.symm
      exact ((hgt j hj).ne ((congrArg (negJumpTime f) hEq).trans htk).symm).elim
    · have hEq : R i = k := hij
      exact ((hlt i hi).ne ((congrArg (negJumpTime f) hEq).trans htk)).elim
    · change R i = R j at hij
      rw [hR i hi, hR j hj] at hij
      exact congrArg (fun p : {j // negJumpTime g j ≠ ⊤} => some (Sum.inl p.1))
        (e.injective (Subtype.ext hij))
    · have heq : R i = futureRank 0 x a d j := hij
      exact ((hlt i hi).not_ge (heq ▸ (hgt j hj).le)).elim
    · have hEq : futureRank 0 x a d i = k := hij
      exact ((hgt i hi).ne ((congrArg (negJumpTime f) hEq).trans htk).symm).elim
    · have heq : futureRank 0 x a d i = R j := hij
      exact ((hlt j hj).not_ge (heq ▸ (hgt i hi).le)).elim
    · have heq : futureRank 0 x a d i = futureRank 0 x a d j := hij
      have hh := (futureRank_spec (hL i hi)).symm.trans (heq ▸ futureRank_spec (hL j hj))
      have hh' : i = j := rank_eq_of_time_eq hi ((ENNReal.add_right_inj ENNReal.coe_ne_top).mp hh)
      rw [hh']
  let C (D : Option CutDaughter → DrivingArray) :=
    assemblePopulation 0 (negJumpTime h) (negJumpSize h) (fun j => D (some (.inr j))) (h s) s +
      (Measure.sum fun j : ℕ => daughterContribution 0
        (negJumpTime g j) (negJumpSize g j) (D (some (.inl j))) (a + s)) +
      daughterContribution 0 (a : ℝ≥0∞) (negJump f a) (D none) (a + s)
  let F (D : Option CutDaughter → DrivingArray) := H (C D)
  have hm (j : Option CutDaughter) :
      Measurable (fun D : Option CutDaughter → DrivingArray => D j) := measurable_pi_apply j
  have hNew : Measurable (fun D : Option CutDaughter → DrivingArray =>
      assemblePopulation 0 (negJumpTime h) (negJumpSize h) (fun j => D (some (.inr j))) (h s) s) :=
    measurable_assemblePopulation (b := fun _ => negJumpTime h) (z := fun _ => negJumpSize h)
      (r := fun _ => h s) (s := fun _ => s)
      (fun _ => measurable_const) (fun _ => measurable_const)
      (fun j => hm (some (.inr j))) measurable_const measurable_const 0
  have hOldRow (j : ℕ) : Measurable (fun D : Option CutDaughter → DrivingArray =>
      daughterContribution 0 (negJumpTime g j) (negJumpSize g j) (D (some (.inl j))) (a + s)) :=
    measurable_daughterContribution measurable_const measurable_const
      (hm (some (.inl j))) measurable_const 0
  have hOld : Measurable (fun D : Option CutDaughter → DrivingArray =>
      Measure.sum fun j : ℕ =>
        daughterContribution 0 (negJumpTime g j) (negJumpSize g j) (D (some (.inl j))) (a + s)) := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    simp only [Measure.sum_apply _ hB]
    exact Measurable.tsum fun j => (Measure.measurable_coe hB).comp (hOldRow j)
  have hMark : Measurable (fun D : Option CutDaughter → DrivingArray =>
      daughterContribution 0 (a : ℝ≥0∞) (negJump f a) (D none) (a + s)) :=
    measurable_daughterContribution measurable_const measurable_const (hm none) measurable_const 0
  have hC : Measurable C := (hNew.add hOld).add hMark
  have hF : Measurable F := hH.comp hC
  have hcongr (A B : Option CutDaughter → DrivingArray) (hAB : EqOn A B S) : F A = F B := by
    change H (C A) = H (C B)
    apply congrArg H
    have hmark : A none = B none := hAB (show none ∈ S from trivial)
    unfold C
    rw [hmark]
    congr 1
    congr 1
    · unfold assemblePopulation
      congr 1
      apply Measure.sum_congr
      intro j
      by_cases hj : negJumpTime h j = ⊤
      · simp [daughterContribution, hj, ENNReal.coe_ne_top]
      · dsimp only
        rw [hAB (show some (.inr j) ∈ S from hj)]
    · apply Measure.sum_congr
      intro j
      by_cases hj : negJumpTime g j = ⊤
      · simp [daughterContribution, hj, ENNReal.coe_ne_top]
      · rw [hAB (show some (.inl j) ∈ S from hj)]
  have heq (D : ℕ → DrivingArray) :
      assemblePopulation 0 (negJumpTime f) (negJumpSize f) D (f (a + s)) (a + s) = C (D ∘ r) := by
    have hcut := assemblePopulation_after_cut hx hq d ha hfin D s
    dsimp only at hcut
    rw [sum_reflection_prefix hk e he R hR] at hcut
    exact hcut.trans (add_assoc _ _ _).symm
  simp_rw [heq]
  exact lintegral_reindex_rows ν r S hinj F hF hcongr

/-- Before the marked split, a population observation uses only the
residual mother and the ordinary births in the common prefix. -/
theorem lintegral_assemble_before_reflection {f g : Path}
    {q : ℝ} (hq : 0 ≤ q) (hfin : jumpPowerSum f q ⊤ ≠ ⊤)
    {a t : ℝ≥0} (ht : t < a)
    (hprefix : ∀ s, negJump g s = if s < a then negJump f s else 0)
    (hj : 0 < negJump f a) (heval : f t = g t)
    (ν : Measure DrivingArray) [IsProbabilityMeasure ν]
    {H : Measure (ℝ × ℕ) → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ D : ℕ → DrivingArray,
      H (assemblePopulation 0 (negJumpTime f) (negJumpSize f) D (f t) t)
        ∂Measure.infinitePi (fun _ => ν)) =
      ∫⁻ D : ℕ → DrivingArray,
        H (assemblePopulation 0 (negJumpTime g) (negJumpSize g) D (g t) t)
        ∂Measure.infinitePi (fun _ => ν) := by
  classical
  obtain ⟨k, hk⟩ := exists_rank_of_jumpPowerSum_ne_top hq hfin hj
  obtain ⟨e, he⟩ := exists_equiv_preReflection_ranks hq hfin hprefix
  let R (j : ℕ) := if hj : negJumpTime g j ≠ ⊤ then (e ⟨j, hj⟩ : ℕ) else 0
  have hR (j : ℕ) (hj : negJumpTime g j ≠ ⊤) : R j = (e ⟨j, hj⟩ : ℕ) := dite_eq_left hj
  let S : Set ℕ := {j | negJumpTime g j ≠ ⊤}
  have hinj : InjOn R S := by
    intro i hi j hj hij
    rw [hR i hi, hR j hj] at hij
    exact congrArg Subtype.val (e.injective (Subtype.ext hij))
  let C (D : ℕ → DrivingArray) :=
    assemblePopulation 0 (negJumpTime g) (negJumpSize g) D (g t) t
  let F (D : ℕ → DrivingArray) := H (C D)
  have hC : Measurable C := measurable_assemblePopulation (b := fun _ => negJumpTime g)
    (z := fun _ => negJumpSize g) (r := fun _ => g t) (s := fun _ => t)
    (fun _ => measurable_const) (fun _ => measurable_const) (fun j => measurable_pi_apply j)
    measurable_const measurable_const 0
  have hF : Measurable F := hH.comp hC
  have hcongr (A B : ℕ → DrivingArray) (hAB : EqOn A B S) : F A = F B := by
    apply congrArg H
    unfold C assemblePopulation
    congr 1
    apply Measure.sum_congr
    intro j
    by_cases hj : negJumpTime g j = ⊤
    · simp [daughterContribution, hj, ENNReal.coe_ne_top]
    · rw [hAB (show j ∈ S from hj)]
  have heq (D : ℕ → DrivingArray) :
      assemblePopulation 0 (negJumpTime f) (negJumpSize f) D (f t) t = C (D ∘ R) := by
    unfold C assemblePopulation
    rw [heval]
    congr 1
    have hh := sum_reflection_prefix hk e he R hR D t
    have hmark : daughterContribution 0 (a : ℝ≥0∞) (negJump f a) (D k) t = 0 := by
      exact ite_eq_right (not_le_of_gt (ENNReal.coe_lt_coe.mpr ht))
    rw [hmark, add_zero] at hh
    dsimp only [Function.comp_apply]
    rw [← hh]
    apply Measure.sum_congr
    intro j
    by_cases hj : negJumpTime f j ≤ (a : ℝ≥0∞)
    · rw [ite_eq_left hj]
    · have hnot : ¬ negJumpTime f j ≤ (t : ℝ≥0∞) := fun h =>
        hj (h.trans (ENNReal.coe_le_coe.mpr ht.le))
      simp [hj, daughterContribution, hnot]
  simp_rw [heq]
  exact lintegral_reindex_rows ν R S hinj F hF hcongr

end GrowthFragmentationMartingales.C67
