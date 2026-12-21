/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.DriverLLN.MarginalLaw

/-!
# The finite-grid Ottaviani bound
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Topology
open BGW.Probability.RealWalk

namespace GrowthFragmentationMartingales.DriverLLN

variable (c : Characteristics) {Ω : Type*} [MeasurableSpace Ω]
  (η : Ω → Path) {ζ : Ω → ℝ≥0∞} (μ : Measure Ω) [IsProbabilityMeasure μ]

private noncomputable def gridVec (η : Ω → Path) (m : ℕ) (ω : Ω) (k : ℕ) : ℝ :=
  η ω (gridTime m (k + 1)) - η ω (gridTime m k)

omit [IsProbabilityMeasure μ] in
private lemma gridVec_partialSum (η : Ω → Path) {ζ : Ω → ℝ≥0∞}
    (h : IsDriver c η ζ μ) (m k : ℕ) (ω : Ω) :
    partialSum (gridVec η m ω) k = η ω (gridTime m k) := by
  induction k with
  | zero => simp [partialSum, gridTime_zero, h.zero]
  | succ k ih =>
    rw [partialSum, Finset.sum_range_succ, ← partialSum, ih, gridVec]
    ring

private lemma identDistrib_gridVec (h : IsDriver c η ζ μ) (hkill : c.killing = 0)
    {r : ℝ} (hr : 0 < r) (hfin : ∀ q ∈ Ioo (0 : ℝ) r, c.Psi q ≠ ⊤)
    {_m : ℕ} (hm : 0 < _m) :
    IdentDistrib (fun (ω : Ω) (k : ℕ) => gridVec η _m ω k) (fun x (k : ℕ) => x k) μ
      (iidLaw (marginalLaw η μ (1 / _m)) : Measure (ℕ → ℝ)) := by
  have hdi (k : ℕ) : IdentDistrib (gridVec η _m · k) (fun ω : ℕ → ℝ => ω k) μ
      (iidLaw (marginalLaw η μ (1 / _m)) : Measure (ℕ → ℝ)) := by
    have hi := identDistrib_increment c η ζ μ h hkill hr hfin
      (s := gridTime _m k) (t := gridTime _m (k + 1))
      (gridTime_monotone _m (Nat.le_succ k))
    refine ⟨((h.measurable (gridTime _m (k + 1))).sub (h.measurable (gridTime _m k))).aemeasurable,
      (measurable_pi_apply k).aemeasurable, ?_⟩
    rw [map_coord]
    change μ.map (fun ω => η ω (gridTime _m (k + 1)) - η ω (gridTime _m k)) =
      μ.map (fun ω => η ω (1 / _m))
    rw [hi.map_eq]
    congr 1
    rw [gridTime_step hm]
  apply IdentDistrib.pi hdi
  · exact h.indep.nat (gridTime_monotone _m)
  · exact iIndepFun_coord _

private lemma grid_measureReal_eq_maxTail (h : IsDriver c η ζ μ) (hkill : c.killing = 0)
    {r : ℝ} (hr : 0 < r) (hfin : ∀ q ∈ Ioo (0 : ℝ) r, c.Psi q ≠ ⊤)
    {_m : ℕ} (hm : 0 < _m) (u : ℝ) :
    μ.real {ω | ∃ k ≤ _m, u < |η ω (gridTime _m k)|} =
      maxTail (marginalLaw η μ (1 / _m)) _m u := by
  have hi := identDistrib_gridVec c η μ h hkill hr hfin hm
  have heq : {ω | ∃ k ≤ _m, u < |η ω (gridTime _m k)|} =
      (fun (ω : Ω) (k : ℕ) => gridVec η _m ω k) ⁻¹' maxExceed _m u := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, maxExceed]
    apply exists_congr
    intro k
    apply and_congr_right
    intro hk
    rw [gridVec_partialSum (c := c) (η := η) (ζ := ζ) (μ := μ) h]
  calc
    μ.real {ω | ∃ k ≤ _m, u < |η ω (gridTime _m k)|} =
        μ.real ((fun (ω : Ω) (k : ℕ) => gridVec η _m ω k) ⁻¹' maxExceed _m u) :=
      measureReal_congr (ae_of_all _ fun ω => by simp only [heq])
    _ = (iidLaw (marginalLaw η μ (1 / _m)) : Measure (ℕ → ℝ)).real (maxExceed _m u) :=
      by
        have hid : (fun (x : ℕ → ℝ) (k : ℕ) => x k) ⁻¹' maxExceed _m u =
            maxExceed _m u := by
          ext x
          rfl
        simpa only [measureReal_def, hid] using
          congrArg ENNReal.toReal (hi.measure_mem_eq (measurableSet_maxExceed _m u))
    _ = maxTail (marginalLaw η μ (1 / _m)) _m u := rfl

private lemma marginalLaw_real_tail (h : IsDriver c η ζ μ) (t : ℝ≥0) (u : ℝ) :
    (marginalLaw η μ t : Measure ℝ).real {x | u < |x|} = μ.real {ω | u < |η ω t|} := by
  change (μ.map (fun ω => η ω t)).real {x | u < |x|} = _
  rw [map_measureReal_apply (h.measurable t)
    (measurableSet_lt measurable_const (by fun_prop))]
  rfl

private lemma marginalLaw_real_safe (h : IsDriver c η ζ μ) (t : ℝ≥0) (u : ℝ) :
    (marginalLaw η μ t : Measure ℝ).real {x | |x| ≤ u} = μ.real {ω | |η ω t| ≤ u} := by
  change (μ.map (fun ω => η ω t)).real {x | |x| ≤ u} = _
  rw [map_measureReal_apply (h.measurable t)
    (measurableSet_le (by fun_prop) measurable_const)]
  rfl

/-- Ottaviani's inequality on every positive finite time grid. -/
theorem grid_maxTail_le_two (h : IsDriver c η ζ μ) (hkill : c.killing = 0)
    {r : ℝ} (hr : 0 < r) (hfin : ∀ q ∈ Ioo (0 : ℝ) r, c.Psi q ≠ ⊤)
    {_m : ℕ} (hm : 0 < _m) {R : ℝ}
    (hsafe : ∀ j ≤ _m, (1 / 2 : ℝ) ≤ μ.real {ω | |η ω (gridTime _m j)| ≤ R}) :
    μ.real {ω | ∃ k ≤ _m, 2 * R < |η ω (gridTime _m k)|} ≤
      2 * μ.real {ω | R < |η ω 1|} := by
  have hzero : (marginalLaw η μ 0 : Measure ℝ) = Measure.dirac 0 := marginalLaw_zero η μ c h
  have hadd := marginalLaw_add η μ c h hkill hr hfin
  have hsum (j : ℕ) : (sumLaw (marginalLaw η μ (1 / _m)) j : Measure ℝ) =
      (marginalLaw η μ (j • (1 / _m)) : Measure ℝ) := by
    induction j with
    | zero => simpa using (sumLaw_zero (marginalLaw η μ (1 / _m))).trans hzero.symm
    | succ j ih =>
      rw [sumLaw_succ, ih, succ_nsmul]
      exact (hadd _ _).symm
  have hstep (j : ℕ) : j • (1 / _m : ℝ≥0) = gridTime _m j := by
    simp [gridTime, nsmul_eq_mul, div_eq_mul_inv, mul_comm]
  have hsafe' (j : ℕ) (hj : j ≤ _m) :
      (1 / 2 : ℝ) ≤ (sumLaw (marginalLaw η μ (1 / _m)) j : Measure ℝ).real {x | |x| ≤ R} := by
    rw [hsum, hstep, marginalLaw_real_safe (c := c) (η := η) (ζ := ζ) (μ := μ) h]
    exact hsafe j hj
  have hmax := maximal_le_two_mul_tail (marginalLaw η μ (1 / _m)) _m R hsafe'
  have hterminal : (sumLaw (marginalLaw η μ (1 / _m)) _m : Measure ℝ).real {x | R < |x|} =
      μ.real {ω | R < |η ω 1|} := by
    rw [hsum, hstep]
    rw [show gridTime _m _m = 1 from by
      unfold gridTime
      exact div_self (by exact_mod_cast hm.ne')]
    exact marginalLaw_real_tail (c := c) (η := η) (ζ := ζ) (μ := μ) h 1 R
  rw [grid_measureReal_eq_maxTail c η μ h hkill hr hfin hm, ← hterminal]
  exact hmax

end GrowthFragmentationMartingales.DriverLLN
