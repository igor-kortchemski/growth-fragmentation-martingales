/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.AreaSmoothingLaw
public import GrowthFragmentationMartingales.Proofs.C67.Smoothing
public import GrowthFragmentationMartingales.Proofs.Area.LowerLimit
public import BGW.StableTrees.SupremumPotentialUniqueness
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace GrowthFragmentationMartingales.C67

/-- Laplace transform for a law of finite nonnegative area. -/
noncomputable def areaLaplace (ν : Measure ℝ≥0∞) (t : ℝ) : ℝ :=
  ∫ x, Real.exp (-t * x.toReal) ∂ν

private theorem integrable_areaLaplace (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x : ℝ≥0∞ => Real.exp (-t * x.toReal)) ν := by
  apply (integrable_const (1 : ℝ)).mono'
    ((measurable_const.mul ENNReal.measurable_toReal).exp.aestronglyMeasurable)
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) ENNReal.toReal_nonneg

theorem areaLaplace_mem_Icc (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    {t : ℝ} (ht : 0 ≤ t) : areaLaplace ν t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg (fun _ => (Real.exp_pos _).le), ?_⟩
  have h := integral_mono (integrable_areaLaplace ν ht) (integrable_const (1 : ℝ))
    (fun x => Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) ENNReal.toReal_nonneg))
  simpa [areaLaplace] using h

/-- At the origin, the right derivative of the Laplace transform is the
negative first moment, under only finiteness of that moment. -/
theorem tendsto_areaLaplace_mean (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    (hν : (∫⁻ x, x ∂ν) ≠ ⊤) :
    Tendsto (fun t => (1 - areaLaplace ν t) / t) (𝓝[>] (0 : ℝ))
      (𝓝 ((∫⁻ x, x ∂ν).toReal)) := by
  let f (t : ℝ) (x : ℝ≥0∞) := (1 - Real.exp (-t * x.toReal)) / t
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ x ∂ν, ‖f t x‖ ≤ x.toReal := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    refine ae_of_all _ fun x => ?_
    have he : Real.exp (-t * x.toReal) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr ht.le) ENNReal.toReal_nonneg)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr he) ht.le),
      div_le_iff₀ ht]
    have h := Real.add_one_le_exp (-t * x.toReal)
    linarith
  have hInt : Integrable ENNReal.toReal ν :=
    integrable_toReal_of_lintegral_ne_top measurable_id.aemeasurable hν
  have hpt : ∀ᵐ x ∂ν, Tendsto (fun t => f t x) (𝓝[>] 0) (𝓝 x.toReal) := by
    refine ae_of_all _ fun x => ?_
    have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t * x.toReal)) x.toReal 0 := by
      have hh := ((hasDerivAt_id (0 : ℝ)).neg.mul_const x.toReal).exp
      simpa using hh.const_sub 1
    simpa [f, neg_mul, slope, div_eq_inv_mul] using hd.tendsto_slope_zero_right
  have h := tendsto_integral_filter_of_dominated_convergence ENNReal.toReal
    (Eventually.of_forall fun t : ℝ =>
      ((measurable_const.sub (measurable_const.mul ENNReal.measurable_toReal).exp).div_const t
        ).aestronglyMeasurable) hb hInt hpt
  have hmean := integral_toReal (f := fun x : ℝ≥0∞ => x) measurable_id.aemeasurable
    (ae_lt_top measurable_id hν)
  rw [hmean] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  change (∫ x, (1 - Real.exp (-t * ENNReal.toReal x)) / t ∂ν) = _
  rw [integral_div, integral_sub (integrable_const (1 : ℝ)) (integrable_areaLaplace ν ht.le)]
  simp [areaLaplace]

/-- Difference of two Laplace transforms whose first moments agree. -/
noncomputable def areaLaplaceDiscrepancy (ν ν' : Measure ℝ≥0∞) (t : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal |areaLaplace ν t.toReal - areaLaplace ν' t.toReal|

theorem areaLaplaceDiscrepancy_le_one {ν ν' : Measure ℝ≥0∞}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] (t : ℝ≥0∞) :
    areaLaplaceDiscrepancy ν ν' t ≤ 1 := by
  rw [areaLaplaceDiscrepancy, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have h := areaLaplace_mem_Icc ν (ENNReal.toReal_nonneg (a := t))
  have h' := areaLaplace_mem_Icc ν' (ENNReal.toReal_nonneg (a := t))
  exact abs_le.mpr ⟨by linarith [h.1, h'.2], by linarith [h.2, h'.1]⟩

theorem areaLaplaceDiscrepancy_sublinear {ν ν' : Measure ℝ≥0∞}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hν : (∫⁻ x, x ∂ν) ≠ ⊤)
    (hmean : (∫⁻ x, x ∂ν) = ∫⁻ x, x ∂ν')
    (e : ℝ≥0∞) (he : 0 < e) :
    ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ⊤ ∧ ∀ t ≤ d, areaLaplaceDiscrepancy ν ν' t ≤ e * t := by
  have h := (tendsto_areaLaplace_mean ν hν).sub
    (tendsto_areaLaplace_mean ν' (hmean ▸ hν))
  rw [hmean, sub_self] at h
  have hh : Tendsto (fun t : ℝ => |areaLaplace ν t - areaLaplace ν' t| / t)
      (𝓝[>] 0) (𝓝 0) := by
    have hh := h.abs
    rw [abs_zero] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [← sub_div, abs_div, abs_of_pos ht, abs_sub_comm (areaLaplace ν t)]
    congr 2
    ring
  let a := (min e 1).toReal
  have hmin : min e 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have ha : 0 < a := ENNReal.toReal_pos (lt_min he zero_lt_one).ne' hmin
  obtain ⟨b, hb, hbd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hh.eventually (Iio_mem_nhds ha))
  refine ⟨ENNReal.ofReal (b / 2), ENNReal.ofReal_pos.mpr (half_pos hb), ENNReal.ofReal_ne_top, ?_⟩
  intro t ht
  by_cases hz : t = 0
  · subst t
    simp [areaLaplaceDiscrepancy, areaLaplace]
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
  have htpos := ENNReal.toReal_pos hz hfin
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  rw [ENNReal.toReal_ofReal (half_pos hb).le] at htr
  have h1 := hbd (show t.toReal ∈ Ioo 0 b from ⟨htpos, by linarith⟩)
  have h2 := (div_lt_iff₀ htpos).mp h1
  unfold areaLaplaceDiscrepancy
  refine (ENNReal.ofReal_le_ofReal h2.le).trans ?_
  rw [ENNReal.ofReal_mul ha.le, ENNReal.ofReal_toReal hmin, ENNReal.ofReal_toReal hfin]
  exact mul_le_mul_left (min_le_left _ _) _

/-- Equality of the Laplace transforms at finite parameters identifies the
probability law of finite area. -/
theorem eq_of_areaLaplaceDiscrepancy_eq_zero {ν ν' : Measure ℝ≥0∞}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hν : (∫⁻ x, x ∂ν) ≠ ⊤) (hν' : (∫⁻ x, x ∂ν') ≠ ⊤)
    (hD : ∀ t ≠ ⊤, areaLaplaceDiscrepancy ν ν' t = 0) : ν = ν' := by
  have he : ν.map ENNReal.toReal = ν'.map ENNReal.toReal := by
    have hs (μ : Measure ℝ≥0∞) : μ.map ENNReal.toReal (Iio 0) = 0 := by
      rw [Measure.map_apply ENNReal.measurable_toReal measurableSet_Iio]
      simp [show ENNReal.toReal ⁻¹' Iio (0 : ℝ) = ∅ by
        ext x; simp [ENNReal.toReal_nonneg]]
    apply BGW.StableTrees.finiteMeasure_eq_of_laplace_on_nonneg (hs ν) (hs ν')
    intro q hq
    rw [integral_map ENNReal.measurable_toReal.aemeasurable (by fun_prop),
      integral_map ENNReal.measurable_toReal.aemeasurable (by fun_prop)]
    have hh := ENNReal.ofReal_eq_zero.mp (hD (ENNReal.ofReal q) ENNReal.ofReal_ne_top)
    rw [ENNReal.toReal_ofReal hq.le] at hh
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)
  have hinv (μ : Measure ℝ≥0∞) (hμ : (∫⁻ x, x ∂μ) ≠ ⊤) :
      (μ.map ENNReal.toReal).map ENNReal.ofReal = μ := by
    rw [Measure.map_map ENNReal.measurable_ofReal ENNReal.measurable_toReal]
    exact (Measure.map_congr ((ae_lt_top measurable_id hμ).mono
      fun _ hx => ENNReal.ofReal_toReal hx.ne)).trans Measure.map_id
  rw [← hinv ν hν, ← hinv ν' hν', he]

private theorem abs_prod_sub_prod_le (S : Finset ℕ) {a b : ℕ → ℝ}
    (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) (hb : ∀ j, b j ∈ Icc (0 : ℝ) 1) :
    |(∏ j ∈ S, a j) - ∏ j ∈ S, b j| ≤ ∑ j ∈ S, |a j - b j| := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons j S hj ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons]
    let A := ∏ l ∈ S, a l
    let B := ∏ l ∈ S, b l
    have hA : A ∈ Icc (0 : ℝ) 1 :=
      ⟨Finset.prod_nonneg fun l _ => (ha l).1, Finset.prod_le_one₀
        (fun l _ => (ha l).1) (fun l _ => (ha l).2)⟩
    change |a j * A - b j * B| ≤ _
    rw [show a j * A - b j * B = A * (a j - b j) + b j * (A - B) by ring]
    calc
      _ ≤ |A * (a j - b j)| + |b j * (A - B)| := abs_add_le _ _
      _ ≤ |a j - b j| + |A - B| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hA.1, abs_of_nonneg (hb j).1]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hA.2)
          (mul_le_of_le_one_left (abs_nonneg _) (hb j).2)
      _ ≤ _ := add_le_add_right ih _

private theorem measurable_areaLaplace (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] :
    Measurable (areaLaplace ν) := by
  have hm : Measurable (fun z : ℝ × ℝ≥0∞ => Real.exp (-z.1 * z.2.toReal)) :=
    ((measurable_fst.neg).mul (ENNReal.measurable_toReal.comp measurable_snd)).exp
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

open ProbabilityTheory in
private theorem integral_exp_weighted_partialSum (ν : Measure ℝ≥0∞)
    [IsProbabilityMeasure ν] (hν : (∫⁻ v, v ∂ν) ≠ ⊤)
    (w : ℕ → ℝ≥0∞) (hw : ∀ j, w j ≠ ⊤) (t : ℝ) (S : Finset ℕ) :
    (∫ z : ℕ → ℝ≥0∞, Real.exp (-t * (∑ j ∈ S, w j * z j).toReal)
      ∂Measure.infinitePi (fun _ => ν)) = ∏ j ∈ S, areaLaplace ν (t * (w j).toReal) := by
  let η := Measure.infinitePi (fun _ : ℕ => ν)
  have he (j : ℕ) : η.map (fun z => z j) = ν := Measure.infinitePi_map_eval _ _
  have hz (j : ℕ) : ∀ᵐ z ∂η, z j < ⊤ := by
    have h : ∀ᵐ v ∂η.map (fun z => z j), v ∈ Iio (⊤ : ℝ≥0∞) := by
      rw [he j]
      exact ae_lt_top measurable_id hν
    exact (ae_map_iff (measurable_pi_apply j).aemeasurable measurableSet_Iio).mp h
  have hfun (j : ℕ) : Measurable (fun v : ℝ≥0∞ => Real.exp (-(t * (w j).toReal) * v.toReal)) :=
    (measurable_const.mul ENNReal.measurable_toReal).exp
  have hInd := iIndepFun_infinitePi (P := fun _ : ℕ => ν) hfun
  have hIndS := iIndepFun.precomp (g := fun j : S => j.val) Subtype.val_injective hInd
  have h := hIndS.integral_fun_prod_eq_prod_integral (fun j =>
    ((hfun j).comp (measurable_pi_apply j.val)).aestronglyMeasurable)
  calc
    _ = ∫ z : ℕ → ℝ≥0∞, ∏ j ∈ S, Real.exp (-(t * (w j).toReal) * (z j).toReal) ∂η := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr hz] with z hZ
      rw [ENNReal.toReal_sum (fun j _ => ENNReal.mul_ne_top (hw j) (hZ j).ne),
        Finset.mul_sum, Real.exp_sum]
      apply Finset.prod_congr rfl
      intro j _
      rw [ENNReal.toReal_mul]
      congr 1
      ring
    _ = _ := by
      change (∫ z, ∏ j ∈ S.attach, Real.exp (-(t * (w j.val).toReal) *
        (z j.val).toReal) ∂η) =
        (∏ j ∈ S.attach, ∫ z, Real.exp (-(t * (w j.val).toReal) * (z j.val).toReal) ∂η) at h
      calc
        _ = ∫ z : ℕ → ℝ≥0∞, ∏ j ∈ S.attach,
            Real.exp (-(t * (w j.val).toReal) * (z j.val).toReal) ∂η := by
          apply integral_congr_ae
          exact ae_of_all _ fun z => (Finset.prod_attach S
            (fun j => Real.exp (-(t * (w j).toReal) * (z j).toReal))).symm
        _ = ∏ j ∈ S.attach, ∫ z, Real.exp (-(t * (w j.val).toReal) * (z j.val).toReal) ∂η := h
        _ = ∏ j ∈ S, ∫ z, Real.exp (-(t * (w j).toReal) * (z j).toReal) ∂η :=
          Finset.prod_attach S (fun j => ∫ z : ℕ → ℝ≥0∞,
            Real.exp (-(t * (w j).toReal) * (z j).toReal) ∂η)
        _ = _ := by
          apply Finset.prod_congr rfl
          intro j _
          have hm := integral_map (μ := η) (φ := fun z : ℕ → ℝ≥0∞ => z j)
            (f := fun v : ℝ≥0∞ => Real.exp (-(t * (w j).toReal) * v.toReal))
            (measurable_pi_apply j).aemeasurable (hfun j).aestronglyMeasurable
          rw [he j] at hm
          exact hm.symm

private noncomputable def truncatedAreaLaplace {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → ℕ → ℝ≥0∞) (ν : Measure ℝ≥0∞) (t : ℝ) (n : ℕ) : ℝ :=
  ∫ w, ∏ j ∈ Finset.range n, areaLaplace ν (t * (W w j).toReal) ∂μ

private theorem tendsto_truncatedAreaLaplace {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {W : Ω → ℕ → ℝ≥0∞} (hW : ∀ j, Measurable fun w => W w j)
    (hmean : (∫⁻ w, ∑' j, W w j ∂μ) ≠ ⊤)
    (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] (hν : (∫⁻ v, v ∂ν) ≠ ⊤)
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (truncatedAreaLaplace μ W ν t) atTop (𝓝 (areaLaplace (areaSmoothingLaw μ W ν) t)) := by
  let η := Measure.infinitePi (fun _ : ℕ => ν)
  let F (z : Ω × (ℕ → ℝ≥0∞)) (j : ℕ) := W z.1 j * z.2 j
  have hm (j : ℕ) : Measurable fun z => F z j :=
    ((hW j).comp measurable_fst).mul ((measurable_pi_apply j).comp measurable_snd)
  let E (v : ℝ≥0∞) := Real.exp (-t * v.toReal)
  have hE : Measurable E := (measurable_const.mul ENNReal.measurable_toReal).exp
  have hB (v : ℝ≥0∞) : ‖E v‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) ENNReal.toReal_nonneg
  have hsum : Measurable (fun z => ∑' j, F z j) := Measurable.tsum hm
  have htop : (∫⁻ z, ∑' j, F z j ∂μ.prod η) ≠ ⊤ := by
    have he := lintegral_areaSmoothingLaw_id μ hW ν
    rw [areaSmoothingLaw, lintegral_map (f := fun x : ℝ≥0∞ => x) measurable_id hsum] at he
    exact he.trans_ne (ENNReal.mul_ne_top hmean hν)
  have hpoint : ∀ᵐ z ∂μ.prod η,
      Tendsto (fun n => E (∑ j ∈ Finset.range n, F z j)) atTop (𝓝 (E (∑' j, F z j))) := by
    filter_upwards [ae_lt_top hsum htop] with z hz
    have h := (ENNReal.tendsto_toReal hz.ne).comp (ENNReal.tendsto_nat_tsum (F z))
    exact Real.continuous_exp.continuousAt.tendsto.comp (h.const_mul (-t))
  have hl := tendsto_integral_of_dominated_convergence (μ := μ.prod η) (fun _ => (1 : ℝ))
    (fun n => (hE.comp (Finset.measurable_sum _ fun j _ => hm j)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun z => hB _) hpoint
  rw [← integral_map hsum.aemeasurable hE.aestronglyMeasurable] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  have hf : Integrable (fun z => E (∑ j ∈ Finset.range n, F z j)) (μ.prod η) :=
    (integrable_const (1 : ℝ)).mono'
      (hE.comp (Finset.measurable_sum _ fun j _ => hm j)).aestronglyMeasurable
      (ae_of_all _ fun _ => hB _)
  change (∫ z, E (∑ j ∈ Finset.range n, F z j) ∂μ.prod η) = _
  rw [integral_prod _ hf]
  apply integral_congr_ae
  filter_upwards [ae_lt_top (Measurable.tsum hW) hmean] with w hw
  exact integral_exp_weighted_partialSum ν hν (W w)
    (fun j => ((ENNReal.le_tsum j).trans_lt hw).ne) t (Finset.range n)

/-- For two fixed points, the absolute Laplace difference is bounded by the
expected sum of the differences evaluated at the daughter weights. -/
theorem areaLaplaceDiscrepancy_smoothing_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {W : Ω → ℕ → ℝ≥0∞} (hW : ∀ j, Measurable fun w => W w j)
    (hmean : (∫⁻ w, ∑' j, W w j ∂μ) ≠ ⊤)
    {ν ν' : Measure ℝ≥0∞} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hν : (∫⁻ v, v ∂ν) ≠ ⊤) (hν' : (∫⁻ v, v ∂ν') ≠ ⊤)
    (hfix : areaSmoothingLaw μ W ν = ν) (hfix' : areaSmoothingLaw μ W ν' = ν')
    (t : ℝ≥0∞) :
    areaLaplaceDiscrepancy ν ν' t ≤ ∫⁻ w, ∑' j, areaLaplaceDiscrepancy ν ν' (t * W w j) ∂μ := by
  let s := t.toReal
  let P (τ : Measure ℝ≥0∞) (n : ℕ) (w : Ω) :=
    ∏ j ∈ Finset.range n, areaLaplace τ (s * (W w j).toReal)
  have hi (τ : Measure ℝ≥0∞) [IsProbabilityMeasure τ] (n : ℕ) : Integrable (P τ n) μ := by
    have hm : Measurable (P τ n) := Finset.measurable_prod _ fun j _ =>
      (measurable_areaLaplace τ).comp ((ENNReal.measurable_toReal.comp (hW j)).const_mul s)
    apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    refine ae_of_all _ fun w => ?_
    have hp (j : ℕ) := areaLaplace_mem_Icc τ
      (mul_nonneg (ENNReal.toReal_nonneg (a := t)) (ENNReal.toReal_nonneg (a := W w j)))
    change ‖∏ j ∈ Finset.range n, areaLaplace τ (s * (W w j).toReal)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => (hp j).1)]
    exact Finset.prod_le_one₀ (fun j _ => (hp j).1) (fun j _ => (hp j).2)
  have hl := tendsto_truncatedAreaLaplace μ hW hmean ν hν s ENNReal.toReal_nonneg
  have hl' := tendsto_truncatedAreaLaplace μ hW hmean ν' hν' s ENNReal.toReal_nonneg
  rw [hfix] at hl
  rw [hfix'] at hl'
  have htend := continuous_enorm.continuousAt.tendsto.comp (hl.sub hl')
  rw [Real.enorm_eq_ofReal_abs] at htend
  apply le_of_tendsto' htend
  intro n
  change ‖(∫ w, P ν n w ∂μ) - (∫ w, P ν' n w ∂μ)‖ₑ ≤ _
  rw [← integral_sub (hi ν n) (hi ν' n)]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => ?_)
  rw [Real.enorm_eq_ofReal_abs]
  have hb (τ : Measure ℝ≥0∞) [IsProbabilityMeasure τ] (j : ℕ) :=
    areaLaplace_mem_Icc τ (mul_nonneg (ENNReal.toReal_nonneg (a := t))
      (ENNReal.toReal_nonneg (a := W w j)))
  refine (ENNReal.ofReal_le_ofReal (abs_prod_sub_prod_le (Finset.range n) (hb ν) (hb ν'))).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  simpa only [areaLaplaceDiscrepancy, ENNReal.toReal_mul, s] using
    (ENNReal.sum_le_tsum (f := fun j => areaLaplaceDiscrepancy ν ν' (t * W w j))
      (Finset.range n))

/-- The area smoothing transform has at most one fixed probability law of
mean one when the daughter weights have a strictly contracting power moment. -/
theorem areaSmoothingLaw_eq_of_fixed_points {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {W : Ω → ℕ → ℝ≥0∞} (hW : ∀ j, Measurable fun w => W w j)
    (hmean : (∫⁻ w, ∑' j, W w j ∂μ) = 1)
    {p : ℝ} (hp : 0 < p) (hpower : (∫⁻ w, ∑' j, W w j ^ p ∂μ) < 1)
    {ν ν' : Measure ℝ≥0∞} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hν : (∫⁻ v, v ∂ν) = 1) (hν' : (∫⁻ v, v ∂ν') = 1)
    (hfix : areaSmoothingLaw μ W ν = ν) (hfix' : areaSmoothingLaw μ W ν' = ν') :
    ν = ν' := by
  have hfin := hν.trans_ne ENNReal.one_ne_top
  have hfin' := hν'.trans_ne ENNReal.one_ne_top
  refine eq_of_areaLaplaceDiscrepancy_eq_zero hfin hfin' fun t ht => ?_
  exact smoothing_discrepancy_eq_zero hW hp hpower hmean rfl
    areaLaplaceDiscrepancy_le_one
    (areaLaplaceDiscrepancy_sublinear hfin (hν.trans hν'.symm))
    (areaLaplaceDiscrepancy_smoothing_le μ hW (hmean.trans_ne ENNReal.one_ne_top)
      hfin hfin' hfix hfix') ht

/-- The stopped-volume tail bound suffices to identify the intrinsic area law. -/
theorem area_law_of_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {θ : ℝ} (hθ : 1 / 2 < θ)
    (hκ : ∀ q ∈ Ioo θ (2 * θ + 1), c.kappa q = (kappaTheta θ q : EReal))
    {ρ : Measure ℝ} (hρ : IsPositiveStable (1 / (θ + 1 / 2)) ρ) (α : ℝ) :
    let W (w : Ω) (j : ℕ) := N19.birthWeight (ξ := ξ) (ζ := ζ) α 1 (θ + 1 / 2) w [j]
    let G (w : Ω) := genLimit α 1 (ξ w) (ζ w) (θ + 1 / 2)
    (∀ r : ℝ≥0∞, areaSmoothingLaw μ W (stableAreaLaw ρ) (Ioi r) ≤
      stableAreaLaw ρ (Ioi r)) →
    μ.map G = stableAreaLaw ρ := by
  intro W G htail
  let := (h.isDriver []).isProbabilityMeasure
  have hG : Measurable G := N26.measurable_genLimit h α 1 (θ + 1 / 2)
  let : IsProbabilityMeasure (μ.map G) := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (stableAreaLaw ρ) := ⟨stableAreaLaw_univ (one_div_pos.mpr (by linarith : 0 < θ + 1 / 2)) hρ⟩
  obtain ⟨hW, hmean, ⟨p, hp, hpow⟩, hS, hA, hg⟩ := area_smoothing_targets_of_tail h hθ hκ hρ α htail
  refine areaSmoothingLaw_eq_of_fixed_points μ hW hmean (zero_lt_one.trans hp) hpow ?_
    (lintegral_stableAreaLaw_id hρ) hA hS
  rwa [lintegral_map (f := fun x : ℝ≥0∞ => x) measurable_id hG]

/-- The measure identity for area implies the integral form in Corollary 6.7 (cor:area). -/
theorem lintegral_genLimit_of_area_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) (α ω : ℝ) {ρ : Measure ℝ}
    (hlaw : μ.map (fun w => genLimit α 1 (ξ w) (ζ w) ω) = stableAreaLaw ρ)
    {g : ℝ≥0∞ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ w, g (genLimit α 1 (ξ w) (ζ w) ω) ∂μ) =
      ∫⁻ x, g (ENNReal.ofReal x) * ENNReal.ofReal (1 / x) ∂ρ := by
  rw [← lintegral_map hg (N26.measurable_genLimit h α 1 ω), hlaw]
  exact lintegral_stableAreaLaw ρ hg

end GrowthFragmentationMartingales.C67
