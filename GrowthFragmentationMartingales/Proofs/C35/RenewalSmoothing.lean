/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C35.SignedKeyRenewal
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

namespace GrowthFragmentationMartingales.N22

open BGW.Probability

/-- The nonnegative one-sided exponential used to smooth the renewal defect. -/
noncomputable def smoothingKernel (x : ℝ) : ℝ :=
  if 0 ≤ x then Real.exp (-x) else 0

theorem measurable_smoothingKernel : Measurable smoothingKernel :=
  (measurable_id.neg.exp).ite (measurableSet_le measurable_const measurable_id) measurable_const

theorem smoothingKernel_nonneg (x : ℝ) : 0 ≤ smoothingKernel x := by
  unfold smoothingKernel
  split_ifs
  · exact Real.exp_nonneg _
  · exact le_rfl

theorem smoothingKernel_le_one (x : ℝ) : smoothingKernel x ≤ 1 := by
  unfold smoothingKernel
  split_ifs with h
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)
  · exact zero_le_one

private theorem smoothingKernel_mesh_bounds {h : ℝ} (hh : 0 < h) :
    let q := ENNReal.ofReal (Real.exp (-h))
    ENNReal.ofReal h * q * (1 - q)⁻¹ ≤ lowerMeshSum smoothingKernel h ∧
      lowerMeshSum smoothingKernel h ≤ upperMeshSum smoothingKernel h ∧
      upperMeshSum smoothingKernel h ≤ ENNReal.ofReal h * (1 - q)⁻¹ := by
  intro q
  let I (k : ℕ) := Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h)
  let w (x : ℝ) := ENNReal.ofReal (smoothingKernel x)
  have hlo (k : ℕ) {x : ℝ} (hx : x ∈ I k) : q ^ (k + 1) ≤ w x := by
    have hx0 : 0 ≤ x := (mul_nonneg (Nat.cast_nonneg _) hh.le).trans hx.1
    dsimp only [w, q]
    rw [smoothingKernel, ite_eq_left hx0, ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
    apply ENNReal.ofReal_mono
    rw [Real.exp_le_exp, Nat.cast_succ]
    linarith [hx.2]
  have hhi (k : ℕ) {x : ℝ} (hx : x ∈ I k) : w x ≤ q ^ k := by
    have hx0 : 0 ≤ x := (mul_nonneg (Nat.cast_nonneg _) hh.le).trans hx.1
    dsimp only [w, q]
    rw [smoothingKernel, ite_eq_left hx0, ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
    apply ENNReal.ofReal_mono
    rw [Real.exp_le_exp]
    linarith [hx.1]
  have hmem (k : ℕ) : (k : ℝ) * h ∈ I k := ⟨le_rfl, by change (k : ℝ) * h < ((k : ℝ) + 1) * h; linarith⟩
  have ha : (∑' k : ℕ, q ^ (k + 1)) = q * (1 - q)⁻¹ := by
    simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hl : (∑' k : ℕ, q ^ (k + 1)) ≤ ∑' k : ℕ, ⨅ x ∈ I k, w x := by
    exact ENNReal.tsum_le_tsum (fun k => le_iInf₂ fun x hx => hlo k hx)
  have hm : (∑' k : ℕ, ⨅ x ∈ I k, w x) ≤ ∑' k : ℕ, ⨆ x ∈ I k, w x := by
    apply ENNReal.tsum_le_tsum
    intro k
    calc
      _ ≤ w ((k : ℝ) * h) := iInf₂_le ((k : ℝ) * h) (hmem k)
      _ ≤ _ := le_iSup₂ (f := fun x (_ : x ∈ I k) => w x) ((k : ℝ) * h) (hmem k)
  have hu : (∑' k : ℕ, ⨆ x ∈ I k, w x) ≤ ∑' k : ℕ, q ^ k :=
    ENNReal.tsum_le_tsum (fun k => iSup₂_le fun x hx => hhi k hx)
  rw [ha] at hl
  rw [ENNReal.tsum_geometric] at hu
  unfold lowerMeshSum upperMeshSum
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_right hl _
  · exact mul_le_mul_right hm _
  · exact mul_le_mul_right hu _

/-- The exponential smoothing kernel satisfies BGW's two mesh limits. -/
theorem directlyRiemannIntegrable_smoothingKernel : DirectlyRiemannIntegrable smoothingKernel := by
  let q (h : ℝ) := ENNReal.ofReal (Real.exp (-h))
  have hq {h : ℝ} (hh : 0 < h) : q h < 1 :=
    ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh))
  have hfin {h : ℝ} (hh : 0 < h) : ENNReal.ofReal h * (1 - q h)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (hq hh)).ne')
  have hhigh {h : ℝ} (hh : 0 < h) :
      (ENNReal.ofReal h * (1 - q h)⁻¹).toReal = h / (1 - Real.exp (-h)) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_sub_of_le (hq hh).le (by simp)]
    rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal hh.le]
    rfl
  have hlow {h : ℝ} (hh : 0 < h) :
      (ENNReal.ofReal h * q h * (1 - q h)⁻¹).toReal =
        Real.exp (-h) * (h / (1 - Real.exp (-h))) := by
    rw [mul_comm (ENNReal.ofReal h) (q h), mul_assoc, ENNReal.toReal_mul, hhigh hh]
    exact congrArg (· * (h / (1 - Real.exp (-h)))) (ENNReal.toReal_ofReal (Real.exp_nonneg _))
  have hlim : Tendsto (fun h : ℝ => h / (1 - Real.exp (-h))) (𝓝[>] 0) (𝓝 1) := by
    have hder : HasDerivAt (fun h : ℝ => 1 - Real.exp (-h)) 1 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1)
    have hfilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono _ fun _ h => ne_of_gt h
    have ht := hder.tendsto_slope_zero.mono_left hfilter
    have ht' := ht.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
    simpa [div_eq_mul_inv, mul_comm] using ht'
  have hexp : Tendsto (fun h : ℝ => Real.exp (-h)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun h : ℝ => Real.exp (-h)) := by fun_prop
    have he : ContinuousWithinAt (fun h : ℝ => Real.exp (-h)) (Ioi 0) 0 :=
      hc.continuousAt.continuousWithinAt
    simpa [ContinuousWithinAt] using he
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have hL : Tendsto (fun h : ℝ => (ENNReal.ofReal h * q h * (1 - q h)⁻¹).toReal)
      (𝓝[>] 0) (𝓝 1) := by
    have ht := hexp.mul hlim
    rw [mul_one] at ht
    exact ht.congr' (hpos.mono fun _ hh => (hlow hh).symm)
  have hU : Tendsto (fun h : ℝ => (ENNReal.ofReal h * (1 - q h)⁻¹).toReal)
      (𝓝[>] 0) (𝓝 1) :=
    hlim.congr' (hpos.mono fun _ hh => (hhigh hh).symm)
  refine ⟨1, fun h hh => ne_top_of_le_ne_top (hfin hh) (smoothingKernel_mesh_bounds hh).2.2, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
    · filter_upwards [hpos] with h hh
      obtain ⟨hl, hm, hu⟩ := smoothingKernel_mesh_bounds hh
      exact ENNReal.toReal_mono (ne_top_of_le_ne_top (hfin hh) hu) (hl.trans hm)
    · filter_upwards [hpos] with h hh
      exact ENNReal.toReal_mono (hfin hh) (smoothingKernel_mesh_bounds hh).2.2
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
    · filter_upwards [hpos] with h hh
      obtain ⟨hl, hm, hu⟩ := smoothingKernel_mesh_bounds hh
      exact ENNReal.toReal_mono (ne_top_of_le_ne_top (hfin hh) (hm.trans hu)) hl
    · filter_upwards [hpos] with h hh
      obtain ⟨_, hm, hu⟩ := smoothingKernel_mesh_bounds hh
      exact ENNReal.toReal_mono (hfin hh) (hm.trans hu)

private theorem lintegral_smoothingKernel_le_weight (ν : ProbabilityMeasure ℝ)
    {b s t : ℝ} (hb : 0 < b) (hst : t ≤ s) :
    (∫⁻ x, ENNReal.ofReal (smoothingKernel (t - x)) ∂renewalMeasure (ν : Measure ℝ)) ≤
      ENNReal.ofReal (Real.exp (b * s)) * ∫⁻ x, lowerTailWeight b x ∂renewalMeasure (ν : Measure ℝ) := by
  rw [← lintegral_const_mul _ (measurable_lowerTailWeight b)]
  apply lintegral_mono
  intro x
  by_cases hx : x ≤ t
  · refine (ENNReal.ofReal_le_ofReal (smoothingKernel_le_one _)).trans ?_
    change ENNReal.ofReal 1 ≤ ENNReal.ofReal (Real.exp (b * s)) * ENNReal.ofReal (Real.exp (-b * x))
    rw [ENNReal.ofReal_one, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by
      linarith [mul_le_mul_of_nonneg_left (hx.trans hst) hb.le]))
  · change ENNReal.ofReal (if 0 ≤ t - x then Real.exp (-(t - x)) else 0) ≤ _
    rw [ite_eq_right (not_le.mpr (sub_neg.mpr (lt_of_not_ge hx))), ENNReal.ofReal_zero]
    exact zero_le

private theorem lintegral_smoothingKernel_ne_top (ν : ProbabilityMeasure ℝ) {b : ℝ} (hb : 0 < b)
    (hstep : (∫⁻ y, lowerTailWeight b y ∂(ν : Measure ℝ)) < 1) (t : ℝ) :
    (∫⁻ x, ENNReal.ofReal (smoothingKernel (t - x)) ∂renewalMeasure (ν : Measure ℝ)) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (lintegral_lowerTailWeight_renewal_ne_top _ b hstep)) (lintegral_smoothingKernel_le_weight ν hb le_rfl)

private theorem integral_smoothingKernel_eq_toReal (ν : ProbabilityMeasure ℝ)
    {b : ℝ} (hb : 0 < b) (hstep : (∫⁻ y, lowerTailWeight b y ∂(ν : Measure ℝ)) < 1) (t : ℝ) :
    (∫ x, smoothingKernel (t - x) ∂renewalMeasure (ν : Measure ℝ)) =
      (∫⁻ x, ENNReal.ofReal (smoothingKernel (t - x)) ∂renewalMeasure (ν : Measure ℝ)).toReal := by
  let U := renewalMeasure (ν : Measure ℝ)
  have hmeas : Measurable (fun x => smoothingKernel (t - x)) :=
    measurable_smoothingKernel.comp (measurable_const.sub measurable_id)
  have h0 := ae_of_all U (fun x => smoothingKernel_nonneg (t - x))
  have hi : Integrable (fun x => smoothingKernel (t - x)) U :=
    ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h0).mpr
      (lintegral_smoothingKernel_ne_top ν hb hstep t).lt_top⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi h0,
    ENNReal.toReal_ofReal (integral_nonneg (fun x => smoothingKernel_nonneg (t - x)))]

/-- Exponential smoothing gives the signed renewal limit for an integrable defect on
the entire real line. -/
theorem tendsto_smoothed_signedRenewal (ν : ProbabilityMeasure ℝ)
    {b : ℝ} (hb : 0 < b)
    (hstep : (∫⁻ y, lowerTailWeight b y ∂(ν : Measure ℝ)) < 1)
    (hmean : (∫⁻ y, ENNReal.ofReal y ∂(ν : Measure ℝ)) < ⊤)
    (hnon : ∀ a : ℝ, 0 < a → 0 < (ν : Measure ℝ) (range fun k : ℤ => (k : ℝ) * a)ᶜ)
    {g : ℝ → ℝ} (hg : Integrable g) :
    Tendsto (fun t : ℝ => ∫ y, g y *
      (∫ u, smoothingKernel (t - y - u) ∂renewalMeasure (ν : Measure ℝ))) atTop
      (𝓝 ((∫ y, g y) * (beforeAscentOccupation ν).real univ *
        (∫ u, u ∂firstLadderLaw ν)⁻¹)) := by
  let U := renewalMeasure (ν : Measure ℝ)
  let K (t : ℝ) := ∫ u, smoothingKernel (t - u) ∂U
  let A := (beforeAscentOccupation ν).real univ * (∫ u, u ∂firstLadderLaw ν)⁻¹
  have ht : Tendsto K atTop (𝓝 A) := by
    have h := signedKeyRenewal_nonneg_support ν hb hstep hmean hnon measurable_smoothingKernel
      smoothingKernel_nonneg (fun _ hx => by simp [smoothingKernel, not_le.mpr hx])
      directlyRiemannIntegrable_smoothingKernel smoothingKernel_le_one
    have he : (∫ x in Ioi 0, smoothingKernel x) = 1 := by
      rw [setIntegral_congr_fun measurableSet_Ioi
        (g := fun x => Real.exp ((-1 : ℝ) * x)) (by
          intro x hx
          simp [smoothingKernel, (show 0 < x from hx).le]),
        integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0)]
      norm_num
    simpa only [he, mul_one] using h
  have hUfin : (∫⁻ x, lowerTailWeight b x ∂U) ≠ ⊤ :=
    lintegral_lowerTailWeight_renewal_ne_top _ b hstep
  have hlocal (s t : ℝ) (hst : t ≤ s) :
      K t ≤ (ENNReal.ofReal (Real.exp (b * s)) * ∫⁻ x, lowerTailWeight b x ∂U).toReal := by
    have he := lintegral_smoothingKernel_le_weight ν hb hst
    exact (integral_smoothingKernel_eq_toReal ν hb hstep t).trans_le
      (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hUfin) he)
  obtain ⟨s, hs⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht 1 zero_lt_one)
  let M := max (|A| + 1) ((ENNReal.ofReal (Real.exp (b * s)) * ∫⁻ x, lowerTailWeight b x ∂U).toReal)
  have hM (t : ℝ) : ‖K t‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun u => smoothingKernel_nonneg (t - u)))]
    by_cases hst : t ≤ s
    · exact (hlocal s t hst).trans (le_max_right _ _)
    · have h := hs t (le_of_not_ge hst)
      rw [Real.dist_eq, abs_lt] at h
      exact (show K t ≤ |A| + 1 by linarith [h.2, le_abs_self A]).trans (le_max_left _ _)
  let _ : SFinite U := by
    unfold U renewalMeasure
    let _ (n : ℕ) : IsProbabilityMeasure (convPow (ν : Measure ℝ) n) := by
      induction n with
      | zero => rw [convPow_zero]; infer_instance
      | succ n ih => rw [convPow_succ]; infer_instance
    infer_instance
  have hK : Measurable K := by
    have hh : Measurable (fun p : ℝ × ℝ => smoothingKernel (p.1 - p.2)) :=
      measurable_smoothingKernel.comp (measurable_fst.sub measurable_snd)
    exact hh.stronglyMeasurable.integral_prod_right'.measurable
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun t y => g y * K (t - y)) (f := fun y => g y * A)
    (fun y => ‖g y‖ * M)
    (Eventually.of_forall fun _ => hg.aestronglyMeasurable.mul
      (hK.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all _ fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM (t - y)) (norm_nonneg _))
    (hg.norm.mul_const M)
    (ae_of_all _ fun y => (ht.comp (by
      simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-y) tendsto_id)).const_mul (g y))
  rw [integral_mul_const] at h
  simpa only [K, A, mul_assoc] using h


/-- Tonelli and translation invariance put the exponential smoothing on the renewal
kernel, letting the defect be integrable on the whole line. -/
theorem lintegral_smoothing_commute {U : Measure ℝ} [SFinite U]
    {F G : ℝ → ℝ≥0∞} (hG : Measurable G)
    (heq : ∀ t, F t = ∫⁻ y, G (t - y) ∂U) (t : ℝ) :
    (∫⁻ x, ENNReal.ofReal (smoothingKernel (t - x)) * F x) =
      ∫⁻ x, G x * ∫⁻ u, ENNReal.ofReal (smoothingKernel (t - x - u)) ∂U := by
  let k (x : ℝ) := ENNReal.ofReal (smoothingKernel x)
  have hk : Measurable k := measurable_smoothingKernel.ennreal_ofReal
  have hKG : Measurable (fun p : ℝ × ℝ => k (t - p.1) * G (p.1 - p.2)) := by fun_prop
  have hGK : Measurable (fun p : ℝ × ℝ => G p.2 * k (t - p.2 - p.1)) := by fun_prop
  calc
    _ = ∫⁻ x, ∫⁻ u, k (t - x) * G (x - u) ∂U := by
      apply lintegral_congr
      intro x
      have hGs : Measurable (fun y => G (x - y)) := hG.comp (measurable_const.sub measurable_id)
      rw [heq, lintegral_const_mul _ hGs]
    _ = ∫⁻ u, ∫⁻ x, k (t - x) * G (x - u) ∂volume ∂U := lintegral_lintegral_swap hKG.aemeasurable
    _ = ∫⁻ u, ∫⁻ x, G x * k (t - x - u) ∂volume ∂U := by
      apply lintegral_congr
      intro u
      rw [← lintegral_add_right_eq_self (μ := volume) (fun x => k (t - x) * G (x - u)) u]
      apply lintegral_congr
      intro x
      rw [add_sub_cancel_right, sub_add_eq_sub_sub, mul_comm]
    _ = _ := by
      rw [lintegral_lintegral_swap hGK.aemeasurable]
      apply lintegral_congr
      intro x
      exact lintegral_const_mul _ (hk.comp (measurable_const.sub measurable_id))


/-- A nonnegative renewal equation with an integrable defect has the Goldie smoothed
limit. The exponential growth bound and the contracting moment justify iteration. -/
theorem tendsto_smoothed_renewal_solution (ν : ProbabilityMeasure ℝ)
    {b : ℝ} (hb : 0 < b)
    (hstep : (∫⁻ y, lowerTailWeight b y ∂(ν : Measure ℝ)) < 1)
    (hmean : (∫⁻ y, ENNReal.ofReal y ∂(ν : Measure ℝ)) < ⊤)
    (hnon : ∀ a : ℝ, 0 < a → 0 < (ν : Measure ℝ) (range fun k : ℤ => (k : ℝ) * a)ᶜ)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) {g : ℝ → ℝ}
    (hgm : Measurable g) (hg : Integrable g) (hg0 : ∀ x, 0 ≤ g x)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : ∀ t, F t ≤ C * ENNReal.ofReal (Real.exp (b * t)))
    (heq : ∀ t, F t = ENNReal.ofReal (g t) + ∫⁻ y, F (t - y) ∂(ν : Measure ℝ)) :
    Tendsto (fun t : ℝ => (∫⁻ x, ENNReal.ofReal (smoothingKernel (t - x)) * F x).toReal) atTop
      (𝓝 ((∫ y, g y) * (beforeAscentOccupation ν).real univ *
        (∫ u, u ∂firstLadderLaw ν)⁻¹)) := by
  let U := renewalMeasure (ν : Measure ℝ)
  let _ : SFinite U := by
    unfold U renewalMeasure
    let _ (n : ℕ) : IsProbabilityMeasure (convPow (ν : Measure ℝ) n) := by
      induction n with
      | zero => rw [convPow_zero]; infer_instance
      | succ n ih => rw [convPow_succ]; infer_instance
    infer_instance
  have hrep := signedRenewal_of_equation ν hstep hF hgm.ennreal_ofReal hC hbound heq
  have hlim := tendsto_smoothed_signedRenewal ν hb hstep hmean hnon hg
  refine hlim.congr ?_
  intro t
  rw [lintegral_smoothing_commute hgm.ennreal_ofReal hrep]
  have hp : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (smoothingKernel (t - p.1 - p.2))) :=
    measurable_smoothingKernel.ennreal_ofReal.comp (by fun_prop)
  have hm : Measurable (fun x => ENNReal.ofReal (g x) *
      ∫⁻ u, ENNReal.ofReal (smoothingKernel (t - x - u)) ∂U) :=
    hgm.ennreal_ofReal.mul hp.lintegral_prod_right'
  have hfin : ∀ᵐ x ∂(volume : Measure ℝ), ENNReal.ofReal (g x) *
      (∫⁻ u, ENNReal.ofReal (smoothingKernel (t - x - u)) ∂U) < ⊤ :=
    ae_of_all _ fun x => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lintegral_smoothingKernel_ne_top ν hb hstep (t - x)).lt_top
  rw [← integral_toReal hm.aemeasurable hfin]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change g x * (∫ u, smoothingKernel (t - x - u) ∂U) =
      (ENNReal.ofReal (g x) * ∫⁻ u, ENNReal.ofReal (smoothingKernel (t - x - u)) ∂U).toReal
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg0 x),
      ← integral_smoothingKernel_eq_toReal ν hb hstep (t - x)]


end GrowthFragmentationMartingales.N22
