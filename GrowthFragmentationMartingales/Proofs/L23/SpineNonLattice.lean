/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L23.SpineLaw
public import GrowthFragmentationMartingales.Proofs.C35.Sampling

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Pointwise
open BGW.Probability

namespace GrowthFragmentationMartingales.N19

open N5 N13 N2Shift

private theorem isClosed_zmultiples (b : ℝ) (hb : b ≠ 0) :
    IsClosed (AddSubgroup.zmultiples b : Set ℝ) := by
  have he : (AddSubgroup.zmultiples b : Set ℝ) = b • range ((↑) : ℤ → ℝ) := by
    ext x
    simp only [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mem_smul_set, mem_range]
    aesop (add simp [mul_comm])
  rw [he]
  exact Real.isClosed_range_intCast.smul_of_ne_zero hb

private theorem lintegral_live_test {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (h : IsDriver c ξ ζ μ) (s : ℝ≥0) {K : ℝ → ℝ≥0∞} (hK : Measurable K) :
    (∫⁻ w, if (s : ℝ≥0∞) < ζ w then K (ξ w s) else 0 ∂μ) =
      ENNReal.ofReal (Real.exp (-(c.killing * s))) * ∫⁻ w, K (ξ w s) ∂μ := by
  let I (l : ℝ≥0∞) : ℝ≥0∞ := (Ioi (s : ℝ≥0∞)).indicator 1 l
  have hI : Measurable I := measurable_const.indicator measurableSet_Ioi
  have hi := h.indepFun_lifetime.comp hI (hK.comp (measurable_pi_apply s))
  have hm : Measurable (fun w => I (ζ w)) := hI.comp h.measurable_lifetime
  have hmt : Measurable (fun w => K (ξ w s)) := hK.comp (h.measurable s)
  have he (w : Ω) : (if (s : ℝ≥0∞) < ζ w then K (ξ w s) else 0) = I (ζ w) * K (ξ w s) := by
    by_cases hw : (s : ℝ≥0∞) < ζ w <;> simp [I, hw]
  have hme : MeasurableSet {w | (s : ℝ≥0∞) < ζ w} :=
    measurableSet_lt measurable_const h.measurable_lifetime
  have hi' : (∫⁻ w, I (ζ w) ∂μ) = ENNReal.ofReal (Real.exp (-(c.killing * s))) := by
    change (∫⁻ w, {w | (s : ℝ≥0∞) < ζ w}.indicator (fun _ => (1 : ℝ≥0∞)) w ∂μ) = _
    rw [lintegral_indicator hme, lintegral_one, Measure.restrict_apply_univ, h.lifetime_gt s]
  simp_rw [he]
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hm.aemeasurable hmt.aemeasurable hi, hi']

/-- The non-lattice assumption on the Eve driver gives the signed nonarithmeticity condition
of the log-weight renewal law. -/
theorem spineIncrementLaw_compl_lattice_pos {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {q p : ℝ} (hm : c.IsLowerRoot q p) (had : c.IsAdmissible p)
    (α : ℝ) (hnon : ¬ IsLatticeProcess (fun w => ξ w []) μ) :
    ∀ b : ℝ, 0 < b → 0 < spineIncrementLaw μ ξ ζ α q p (range (fun k : ℤ => (k : ℝ) * b))ᶜ := by
  intro b hb
  by_contra! hbad
  let G := AddSubgroup.zmultiples b
  have hGrid : range (fun k : ℤ => (k : ℝ) * b) = (G : Set ℝ) := by
    ext x
    simp [G, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
  let f : ℝ → ℝ≥0∞ := ((G : Set ℝ)ᶜ).indicator 1
  have hG := isClosed_zmultiples b hb.ne'
  have hf : Measurable f := measurable_const.indicator hG.measurableSet.compl
  have hzero : (∫⁻ y, f y ∂spineIncrementLaw μ ξ ζ α q p) = 0 := by
    rw [show (∫⁻ y, f y ∂spineIncrementLaw μ ξ ζ α q p) =
      spineIncrementLaw μ ξ ζ α q p (G : Set ℝ)ᶜ from lintegral_indicator_one hG.measurableSet.compl]
    rw [← hGrid]
    exact nonpos_iff_eq_zero.mp hbad
  let hξ := h.isDriver []
  let : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  let : SigmaFinite c.levy := N4.sigmaFinite_levyMeasure c
  let : SigmaFinite lebNN := BGW.StableTrees.sigmaFinite_lebNN
  let τ := lebNN.restrict (Ioi 0)
  let η := c.levy.restrict (Iio 0)
  let L (z : ℝ) := Real.log (1 - Real.exp z)
  have hL : Measurable L := by unfold L; fun_prop
  let K (x z : ℝ) := ENNReal.ofReal (Real.exp (p * x)) * negativeMarkPower p z *
    f (q * (x + L z))
  have hK : Measurable (fun a : ℝ × ℝ => K a.1 a.2) := by
    unfold K
    exact (((measurable_const.mul measurable_fst).exp.ennreal_ofReal).mul
      ((measurable_negativeMarkPower p).comp measurable_snd)).mul
      (hf.comp (measurable_const.mul (measurable_fst.add (hL.comp measurable_snd))))
  let J (x : ℝ) := ∫⁻ z, K x z ∂c.levy
  have hJ : Measurable J := hK.lintegral_prod_right'
  rw [lintegral_spineIncrementLaw_eq_compensation h hm had α hf] at hzero
  have hterm (s : ℝ≥0) : (∫⁻ w, ∫⁻ z, (if (s : ℝ≥0∞) < ζ w [] then K (ξ w [] s) z else 0)
      ∂c.levy ∂μ) = ENNReal.ofReal (Real.exp (-(c.killing * s))) * ∫⁻ w, J (ξ w [] s) ∂μ := by
    have he (w : Ω) :
        (∫⁻ z, (if (s : ℝ≥0∞) < ζ w [] then K (ξ w [] s) z else 0) ∂c.levy) =
          if (s : ℝ≥0∞) < ζ w [] then J (ξ w [] s) else 0 := by
      by_cases hw : (s : ℝ≥0∞) < ζ w [] <;> simp [hw, J]
    simp_rw [he]
    exact lintegral_live_test hξ s hJ
  change (∫⁻ s, ∫⁻ w, ∫⁻ z, (if (s : ℝ≥0∞) < ζ w [] then K (ξ w [] s) z else 0)
    ∂c.levy ∂μ ∂τ) = 0 at hzero
  simp_rw [hterm] at hzero
  have hEval : Measurable (fun u : ℝ≥0 × Ω => ξ u.2 [] u.1) :=
    BGW.Skorokhod.DLoc.measurable_eval₂.comp
      (((N4.measurable_driverPath hξ).comp measurable_snd).prodMk measurable_fst)
  have hJint : Measurable (fun s => ∫⁻ w, J (ξ w [] s) ∂μ) :=
    (hJ.comp hEval).lintegral_prod_right'
  have ht0 : ∀ᵐ s ∂τ, ∫⁻ w, J (ξ w [] s) ∂μ = 0 := by
    filter_upwards [(lintegral_eq_zero_iff
      ((measurable_const.mul (measurable_coe_nnreal_real)).neg.exp.ennreal_ofReal.mul hJint)).mp hzero] with s hs
    exact (mul_eq_zero.mp hs).resolve_left (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hw0 : ∀ᵐ s ∂τ, ∀ᵐ w ∂μ, J (ξ w [] s) = 0 :=
    ht0.mono fun s hs => (lintegral_eq_zero_iff (hJ.comp (hξ.measurable s))).mp hs
  have hz0 : ∀ᵐ s ∂τ, ∀ᵐ w ∂μ, ∀ᵐ z ∂η, q * (ξ w [] s + L z) ∈ G := by
    refine hw0.mono fun s hs => hs.mono fun w hw => ?_
    have hsec : Measurable (K (ξ w [] s)) := hK.comp (measurable_const.prodMk measurable_id)
    filter_upwards [ae_restrict_of_ae ((lintegral_eq_zero_iff hsec).mp hw),
      ae_restrict_mem (μ := c.levy) measurableSet_Iio] with z hz hzn
    by_contra hmem
    have hm' : 0 < negativeMarkPower p z := by
      simp only [negativeMarkPower, mem_Iio.mp hzn, ite_true]
      exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (one_sub_exp_pos hzn) _)
    have h' : f (q * (ξ w [] s + L z)) = 1 := indicator_of_mem hmem (1 : ℝ → ℝ≥0∞)
    exact (mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hm'.ne')
      (by simpa only [K, h', mul_one, Pi.zero_apply] using hz)
  have hP : MeasurableSet {u : (ℝ≥0 × Ω) × ℝ | q * (ξ u.1.2 [] u.1.1 + L u.2) ∈ G} :=
    hG.measurableSet.preimage
      (measurable_const.mul ((hEval.comp measurable_fst).add (hL.comp measurable_snd)))
  have hP' : MeasurableSet {u : ℝ≥0 × Ω | ∀ᵐ z ∂η, q * (ξ u.2 [] u.1 + L z) ∈ G} := by
    simp_rw [ae_iff]
    exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := η) hP.compl) measurable_const
  have ha := (Measure.ae_prod_iff_ae_ae hP).mpr
    ((Measure.ae_prod_iff_ae_ae hP').mpr hz0)
  have ha' := (Measure.ae_ae_comm hP).mp ((Measure.ae_prod_iff_ae_ae hP).mp ha)
  have hη : η ≠ 0 := by
    intro he
    have hh := congrArg (fun M : Measure ℝ => M univ) he
    exact had.1 (by simpa [η, Measure.restrict_apply_univ] using hh)
  let : (ae η).NeBot := ae_neBot.2 hη
  obtain ⟨z, hz⟩ := ha'.exists
  have hsMeas : MeasurableSet {u : ℝ≥0 × Ω | q * (ξ u.2 [] u.1 + L z) ∈ G} :=
    hG.measurableSet.preimage (measurable_const.mul (hEval.add_const (L z)))
  have hzw := (Measure.ae_ae_comm hsMeas).mp ((Measure.ae_prod_iff_ae_ae hsMeas).mp hz)
  let S := {x : ℝ | q * (x + L z) ∈ G}
  have hS : IsClosed S := hG.preimage (by fun_prop)
  have hsample : ∀ᵐ w ∂μ, ∀ᵐ s ∂switchTimeLaw (-1), ξ w [] s ∈ S :=
    hzw.mono fun w hw => (withDensity_absolutelyContinuous _ _).ae_le hw
  have hmS : MeasurableSet {u : Ω × ℝ≥0 | ξ u.1 [] u.2 ∈ S} :=
    hS.measurableSet.preimage (hEval.comp measurable_swap)
  let : IsProbabilityMeasure (switchTimeLaw (-1)) := isProbabilityMeasure_switchTimeLaw (by norm_num)
  let : IsProbabilityMeasure (switchTimeLaw (-1)) := isProbabilityMeasure_switchTimeLaw (by norm_num)
  have hall := (N22.ae_forall_mem_iff_ae_sampled_mem hξ (neg_lt_zero.mpr zero_lt_one) hS).mpr
    ((Measure.ae_prod_iff_ae_ae hmS).mpr hsample)
  apply hnon
  refine ⟨b / q, div_pos hb hm.1, ?_⟩
  filter_upwards [hall] with w hw s
  have h0 : q * L z ∈ G := by simpa [S, hξ.zero w] using hw 0
  have h1 : q * (ξ w [] s + L z) ∈ G := hw s
  have h2 : q * ξ w [] s ∈ G := by simpa [mul_add] using G.sub_mem h1 h0
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h2
  rw [zsmul_eq_mul] at hk
  refine ⟨k, ?_⟩
  apply (mul_left_inj' hm.1.ne').mp
  rw [mul_assoc, div_mul_cancel₀ _ hm.1.ne', mul_comm (ξ w [] s) q]
  exact hk.symm

end GrowthFragmentationMartingales.N19
