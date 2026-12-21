/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.DriverLLN.PathLaw
public import BGW.Probability.RealWalkMaximal
public import BGW.Probability.Levy.CompactCadlagLawAuxSemigroup

/-!
# Marginal convolution semigroup and a dyadic maximal estimate
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Topology
open BGW.Probability.RealWalk

namespace GrowthFragmentationMartingales.DriverLLN

variable {Ω : Type*} [MeasurableSpace Ω] (η : Ω → Path) (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The probability law of a fixed-time driver marginal. -/
noncomputable def marginalLaw (η : Ω → Path) (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℝ≥0) :
    ProbabilityMeasure ℝ :=
  ⟨μ.map (fun ω => η ω t), inferInstance⟩

/-- Uniform times on a grid with `m` steps of duration `1/m`. -/
noncomputable def gridTime (m : ℕ) (k : ℕ) : ℝ≥0 := (k : ℝ≥0) / m

lemma gridTime_monotone (m : ℕ) : Monotone (gridTime m) := by
  intro k l hkl
  exact div_le_div_of_nonneg_right (by exact_mod_cast hkl) (by positivity)

lemma gridTime_zero (m : ℕ) : gridTime m 0 = 0 := by simp [gridTime]

lemma gridTime_step {m : ℕ} (hm : 0 < m) (k : ℕ) :
    gridTime m (k + 1) - gridTime m k = 1 / m := by
  apply NNReal.eq
  rw [NNReal.coe_sub (gridTime_monotone m (Nat.le_succ k))]
  simp only [gridTime]
  push_cast
  field_simp
  simp

lemma gridTime_le_one {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) : gridTime m j ≤ 1 := by
  apply (div_le_iff₀ (show 0 < (m : ℝ≥0) by exact_mod_cast hm)).mpr
  simpa using hj

/-- The time-zero law is the point mass at zero. -/
theorem marginalLaw_zero (c : Characteristics) {ζ : Ω → ℝ≥0∞} (h : IsDriver c η ζ μ) :
    (marginalLaw η μ 0 : Measure ℝ) = Measure.dirac 0 := by
  change μ.map (fun ω => η ω 0) = _
  rw [show (fun ω => η ω 0) = fun _ => (0 : ℝ) from funext h.zero]
  simp

/-- The fixed-time marginal laws form a convolution semigroup. -/
theorem marginalLaw_add (c : Characteristics) {ζ : Ω → ℝ≥0∞} (h : IsDriver c η ζ μ)
    (hkill : c.killing = 0) {r : ℝ} (hr : 0 < r)
    (hfin : ∀ q ∈ Ioo (0 : ℝ) r, c.Psi q ≠ ⊤) (s t : ℝ≥0) :
    (marginalLaw η μ (s + t) : Measure ℝ) =
      ((marginalLaw η μ s : Measure ℝ).prod (marginalLaw η μ t : Measure ℝ)).map
        (fun p => p.1 + p.2) := by
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  let P : Ω → ℝ × ℝ := fun ω => (η ω s, η ω (s + t) - η ω s)
  have hP_meas : Measurable P := (h.measurable s).prodMk ((h.measurable (s + t)).sub (h.measurable s))
  have hsecond : IdentDistrib (fun ω => η ω (s + t) - η ω s) (fun ω => η ω t) μ μ := by
    simpa using identDistrib_increment c η ζ μ h hkill hr hfin
      (s := s) (t := s + t) (by simp)
  have hP_indep : IndepFun (fun ω => η ω s) (fun ω => η ω (s + t) - η ω s) μ :=
    h.indep.indepFun_eval_sub (by simp) (by simp) (ae_of_all _ h.zero)
  have hP_map : μ.map P = (marginalLaw η μ s : Measure ℝ).prod (marginalLaw η μ t : Measure ℝ) := by
    change μ.map (fun ω => (η ω s, ((fun ω => η ω (s + t)) - (fun ω => η ω s)) ω)) = _
    have hfactor : μ.map (fun ω => (η ω s, ((fun ω => η ω (s + t)) - (fun ω => η ω s)) ω)) =
        (μ.map (fun ω => η ω s)).prod (μ.map (fun ω => η ω (s + t) - η ω s)) :=
      hP_indep.map_prod_eq_prod_map_map (h.measurable s).aemeasurable
        ((h.measurable (s + t)).sub (h.measurable s)).aemeasurable
    rw [hfactor, hsecond.map_eq]
    rfl
  calc
    (marginalLaw η μ (s + t) : Measure ℝ) = μ.map (fun ω => η ω (s + t)) := rfl
    _ = μ.map ((fun p : ℝ × ℝ => p.1 + p.2) ∘ P) := by
      congr 1
      funext ω
      simp only [Function.comp_apply, P]
      ring
    _ = (μ.map P).map (fun p => p.1 + p.2) :=
      (Measure.map_map measurable_add hP_meas).symm
    _ = ((marginalLaw η μ s : Measure ℝ).prod (marginalLaw η μ t : Measure ℝ)).map
        (fun p => p.1 + p.2) := by rw [hP_map]

end GrowthFragmentationMartingales.DriverLLN
