/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

namespace GrowthFragmentationMartingales.N1

/-- A pointwise characteristic-function limit continuous at zero is a weak limit. -/
theorem exists_weakLimit_of_charFun {P : ℕ → ProbabilityMeasure ℝ} {a : ℝ → ℂ}
    (ha : ContinuousAt a 0)
    (h : ∀ u, Tendsto (fun n => charFun (P n : Measure ℝ) u) atTop (𝓝 (a u))) :
    ∃ Q : ProbabilityMeasure ℝ, (∀ u, charFun (Q : Measure ℝ) u = a u) ∧
      Tendsto P atTop (𝓝 Q) := by
  have htight := isTightMeasureSet_of_tendsto_charFun (μ := fun n => (P n : Measure ℝ)) ha h
  have hcompact : IsCompact (closure (range P)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert htight using 1
    ext μ
    simp [Set.mem_range, eq_comm]
  obtain ⟨Q, -, φ, hφ, hQ⟩ := hcompact.isSeqCompact
    (fun n => subset_closure (mem_range_self n))
  have hchar (u : ℝ) : charFun (Q : Measure ℝ) u = a u :=
    tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hQ u)
      ((h u).comp hφ.tendsto_atTop)
  exact ⟨Q, hchar, ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    (fun u => hchar u ▸ h u)⟩

/-- The characteristic function of an exponentially tilted law. -/
theorem charFun_tilted (μ : Measure ℝ) (q u : ℝ) :
    charFun (μ.tilted (fun x => q * x)) u =
      complexMGF id μ ((q : ℂ) + (u : ℂ) * Complex.I) / (mgf id μ q : ℂ) := by
  rw [← complexMGF_id_mul_I]
  change (∫ x, Complex.exp ((u : ℂ) * Complex.I * x)
    ∂(μ.tilted (fun x => q * id x))) = _
  rw [integral_tilted_mul_eq_mgf (X := id) (t := q)]
  simp only [Complex.real_smul, id_eq, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_mul]
  simp_rw [div_mul_eq_mul_div, ← Complex.exp_add, ← add_mul, div_eq_mul_inv]
  rw [integral_mul_const]
  rfl

private noncomputable def boundedClip (f : ℝ → ℝ) (hf : Continuous f)
    (h₀ : ∀ x, 0 ≤ f x) (R : ℝ) (hR : 0 ≤ R) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => min (f x) R, hf.min continuous_const⟩ R
    (fun x y => by
      change dist (min (f x) R) (min (f y) R) ≤ R
      rw [Real.dist_eq, abs_le]
      have h₁ := le_min (h₀ x) hR
      have h₂ := le_min (h₀ y) hR
      have h₃ := min_le_right (f x) R
      have h₄ := min_le_right (f y) R
      constructor <;> linarith)

/-- When the laws and their exponential tilts have weak limits, the limit of their
normalizations equals the exponential moment of the limiting law. -/
theorem mgf_of_tendsto_tilted {P Q : ℕ → ProbabilityMeasure ℝ} {P₀ Q₀ : ProbabilityMeasure ℝ}
    (q m : ℝ) (hm : 0 < m)
    (hP : Tendsto P atTop (𝓝 P₀)) (hQ : Tendsto Q atTop (𝓝 Q₀))
    (hQeq : ∀ n, (Q n : Measure ℝ) = (P n : Measure ℝ).tilted (fun x => q * x))
    (hmom : Tendsto (fun n => mgf id (P n : Measure ℝ) q) atTop (𝓝 m))
    (hint : ∀ n, Integrable (fun x : ℝ => Real.exp (q * x)) (P n : Measure ℝ)) :
    mgf id (P₀ : Measure ℝ) q = m := by
  let e (x : ℝ) := Real.exp (q * x)
  have he : Continuous e := by dsimp [e]; fun_prop
  have hepos (x : ℝ) : 0 < e x := Real.exp_pos _
  let f (k : ℕ) := boundedClip e he (fun x => (hepos x).le) k (Nat.cast_nonneg k)
  let g (k : ℕ) := boundedClip (fun x => (k : ℝ) / e x)
    (continuous_const.div he fun x => (hepos x).ne')
    (fun x => div_nonneg (Nat.cast_nonneg _) (hepos x).le) 1 zero_le_one
  have htest (n k : ℕ) :
      ∫ x, f k x ∂(P n : Measure ℝ) =
        mgf id (P n : Measure ℝ) q * ∫ x, g k x ∂(Q n : Measure ℝ) := by
    let a := mgf id (P n : Measure ℝ) q
    have ha : a ≠ 0 := (mgf_pos (hint n)).ne'
    rw [hQeq]
    change _ = _ * ∫ x, g k x ∂((P n : Measure ℝ).tilted (fun x => q * id x))
    rw [integral_tilted_mul_eq_mgf (X := id) (t := q), ← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change min (e x) (k : ℝ) = a * ((e x / a) * min ((k : ℝ) / e x) 1)
    rw [show a * (e x / a * min ((k : ℝ) / e x) 1) =
      min ((k : ℝ) / e x) 1 * e x by field_simp]
    rw [min_mul_of_nonneg _ _ (hepos x).le, div_mul_cancel₀ _ (hepos x).ne', one_mul, min_comm]
  have hlim (k : ℕ) :
      ∫ x, f k x ∂(P₀ : Measure ℝ) = m * ∫ x, g k x ∂(Q₀ : Measure ℝ) :=
    tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP (f k))
      ((hmom.mul (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ (g k))).congr'
        (Eventually.of_forall fun n => (htest n k).symm))
  have hg (x : ℝ) : Tendsto (fun k : ℕ => g k x) atTop (𝓝 1) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (e x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have hke : e x ≤ (k : ℝ) := hN.trans (by exact_mod_cast hk)
    exact (min_eq_right ((le_div_iff₀ (hepos x)).2 (by simpa using hke))).symm
  have hgint : Tendsto (fun k => ∫ x, g k x ∂(Q₀ : Measure ℝ)) atTop (𝓝 1) := by
    convert tendsto_integral_of_dominated_convergence (μ := (Q₀ : Measure ℝ)) (fun _ => 1)
      (fun k => (g k).continuous.aestronglyMeasurable) (integrable_const 1)
      (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ hg) using 1
    · simp
    · change ‖min ((k : ℝ) / e x) 1‖ ≤ 1
      rw [Real.norm_of_nonneg (le_min (by positivity) zero_le_one)]
      exact min_le_right _ _
  have hfint : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (f k x) ∂(P₀ : Measure ℝ)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (e x) ∂(P₀ : Measure ℝ))) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun k => (ENNReal.continuous_ofReal.comp (f k).continuous).measurable.aemeasurable
    · refine ae_of_all _ fun x a b hab => ENNReal.ofReal_le_ofReal ?_
      exact min_le_min le_rfl (by exact_mod_cast hab)
    · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (e x)
      filter_upwards [eventually_ge_atTop N] with k hk
      have hke : e x ≤ (k : ℝ) := hN.trans (by exact_mod_cast hk)
      change ENNReal.ofReal (e x) = ENNReal.ofReal (min (e x) (k : ℝ))
      rw [min_eq_left hke]
  have hfEq (k : ℕ) :
      (∫⁻ x, ENNReal.ofReal (f k x) ∂(P₀ : Measure ℝ)) =
        ENNReal.ofReal (m * ∫ x, g k x ∂(Q₀ : Measure ℝ)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((f k).integrable _)
      (ae_of_all _ fun x => le_min (hepos x).le (Nat.cast_nonneg k)), hlim]
  have hfinal := tendsto_nhds_unique hfint
    ((ENNReal.tendsto_ofReal (hgint.const_mul m)).congr'
      (Eventually.of_forall fun k => (hfEq k).symm))
  change (∫ x, e x ∂(P₀ : Measure ℝ)) = m
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (hepos x).le)
    he.aestronglyMeasurable, hfinal, mul_one, ENNReal.toReal_ofReal hm.le]

end GrowthFragmentationMartingales.N1
