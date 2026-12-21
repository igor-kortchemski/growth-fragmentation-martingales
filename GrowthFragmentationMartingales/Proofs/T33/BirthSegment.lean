/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T33.Compensation
public import GrowthFragmentationMartingales.Proofs.T33.DaughterMeasure
public import GrowthFragmentationMartingales.Proofs.T33.EsscherHorizon

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.Probability
open PlanarMapsGrowthFragmentations.Xi (jumpTimes signedJump)

namespace GrowthFragmentationMartingales.N13

open N2Shift
open N4 (preJumpPath)

private def inLeftWindow (n : ℕ) (s : ℝ≥0) (k : ℕ) : Prop :=
  s - 1 / (n + 1 : ℝ≥0) < TopologicalSpace.denseSeq ℝ≥0 k ∧
    TopologicalSpace.denseSeq ℝ≥0 k < s

private theorem exists_leftSample (n : ℕ) (s : ℝ≥0) :
    ∃ k, s = 0 ∨ inLeftWindow n s k := by
  by_cases hs : s = 0
  · exact ⟨0, Or.inl hs⟩
  have hlt : s - 1 / (n + 1 : ℝ≥0) < s :=
    tsub_lt_self (pos_iff_ne_zero.mpr hs) (by positivity)
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq (α := ℝ≥0)).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr hlt)
  exact ⟨k, Or.inr hk⟩

private noncomputable def leftSample (n : ℕ) (s : ℝ≥0) : ℕ :=
  open Classical in Nat.find (exists_leftSample n s)

private theorem measurable_leftSample (n : ℕ) : Measurable (leftSample n) := by
  classical
  unfold leftSample
  refine measurable_find _ fun k => ?_
  change MeasurableSet ({0} ∪
    ({s : ℝ≥0 | s - 1 / (n + 1 : ℝ≥0) < TopologicalSpace.denseSeq ℝ≥0 k} ∩
      Ioi (TopologicalSpace.denseSeq ℝ≥0 k)))
  have hb : Measurable (fun s : ℝ≥0 => s - 1 / (n + 1 : ℝ≥0)) :=
    measurable_id.sub measurable_const
  exact (measurableSet_singleton 0).union
    ((measurableSet_lt hb measurable_const).inter measurableSet_Ioi)

/-- The left value determined by the strict pre-jump history at a positive time. -/
noncomputable def historyLeftValue (p : ℝ≥0 × Path) : ℝ :=
  limsup (fun n => p.2 (TopologicalSpace.denseSeq ℝ≥0 (leftSample n p.1))) atTop

theorem measurable_historyLeftValue : Measurable historyLeftValue := by
  unfold historyLeftValue
  apply Measurable.limsup
  intro n
  have hm : Measurable (fun p : Path × ℕ => p.1 (TopologicalSpace.denseSeq ℝ≥0 p.2)) := by
    apply measurable_from_prod_countable_left
    intro k
    exact measurable_pi_apply (TopologicalSpace.denseSeq ℝ≥0 k)
  exact hm.comp (measurable_snd.prodMk ((measurable_leftSample n).comp measurable_fst))

theorem historyLeftValue_eq {y : Path} (hy : IsCadlag y) {s : ℝ≥0} (hs : 0 < s) :
    historyLeftValue (s, preJumpPath y s) = Function.leftLim y s := by
  classical
  let r (n : ℕ) := TopologicalSpace.denseSeq ℝ≥0 (leftSample n s)
  have hr (n : ℕ) : inLeftWindow n s (leftSample n s) :=
    (Nat.find_spec (exists_leftSample n s)).resolve_left hs.ne'
  have htend : Tendsto r atTop (𝓝[<] s) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (hr n).2⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun n => (hr n).1.le) (fun n => (hr n).2.le)
    simpa only [tsub_zero] using (tendsto_const_nhds (x := s)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have h : Tendsto (fun n => preJumpPath y s (r n)) atTop (𝓝 (Function.leftLim y s)) := by
    have he : (fun n => preJumpPath y s (r n)) = y ∘ r := by
      funext n
      exact ite_eq_left (hr n).2
    rw [he]
    exact (hy.tendsto_nhdsLT_leftLim s).comp htend
  exact h.limsup_eq

/-- Under the daughter birth-size bias, compensation factors the logarithmic daughter ratio
against the daughter Lévy measure. At each deterministic integration time the mother history
has the unnormalized Esscher density including the factor for survival. -/
theorem lintegral_birthBiased_jumpHistory {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) (w : ℝ) {H : (ℝ≥0 × Path) × ℝ → ℝ≥0∞}
    (hH : Measurable H) :
    (∫⁻ v, ∑' s : jumpTimes (ξ v),
      if (s.1 : ℝ≥0∞) < ζ v ∧ signedJump (ξ v) s.1 < 0 then
        ENNReal.ofReal ((Real.exp (Function.leftLim (ξ v) s.1) *
          (1 - Real.exp (signedJump (ξ v) s.1))) ^ w) *
          H ((s.1, preJumpPath (ξ v) s.1), jumpMap (signedJump (ξ v) s.1)) else 0 ∂μ) =
      ∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal (Real.exp (-(c.killing * s))) *
        (∫⁻ v, ENNReal.ofReal (Real.exp (w * ξ v s)) *
          (∫⁻ z, H ((s, preJumpPath (ξ v) s), z) ∂daughterLevy c w) ∂μ) ∂lebNN := by
  let F (p : (ℝ≥0 × Path) × ℝ) :=
    ENNReal.ofReal ((Real.exp (historyLeftValue p.1) * (1 - Real.exp p.2)) ^ w) *
      H (p.1, jumpMap p.2)
  have hF : Measurable F := by
    unfold F
    exact ((((measurable_historyLeftValue.comp measurable_fst).exp.mul
      (measurable_const.sub measurable_snd.exp)).pow_const w).ennreal_ofReal).mul
      (hH.comp (measurable_fst.prodMk (measurable_jumpMap.comp measurable_snd)))
  let G (p : (ℝ≥0 × Path) × ℝ) := if p.2 < 0 then F p else 0
  have hG : Measurable G :=
    hF.ite (measurableSet_lt measurable_snd measurable_const) measurable_const
  calc
    _ = ∫⁻ v, ∑' s : jumpTimes (ξ v), if (s.1 : ℝ≥0∞) < ζ v then
        G ((s.1, preJumpPath (ξ v) s.1), signedJump (ξ v) s.1) else 0 ∂μ := by
      apply lintegral_congr
      intro v
      apply tsum_congr
      intro s
      simp only [G, F, ite_and, historyLeftValue_eq (hξ.cadlag v) s.2.1]
    _ = _ := by
      rw [compensation_preJumpPath_killed hξ hG]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := lebNN) measurableSet_Ioi] with s hs
      congr 1
      apply lintegral_congr_ae
      filter_upwards [N4.ae_signedJump_eq_zero hξ s] with v hv
      have hv' : Function.leftLim (ξ v) s = ξ v s := (sub_eq_zero.mp hv).symm
      let g (z : ℝ) := H ((s, preJumpPath (ξ v) s), z)
      have hg : Measurable g := hH.comp (measurable_const.prodMk measurable_id)
      change (∫⁻ y, G ((s, preJumpPath (ξ v) s), y) ∂c.levy) =
        ENNReal.ofReal (Real.exp (w * ξ v s)) * ∫⁻ z, g z ∂daughterLevy c w
      rw [lintegral_daughterLevy c w hg]
      have hgm : Measurable (fun y : ℝ => ENNReal.ofReal ((1 - Real.exp y) ^ w) * g (jumpMap y)) :=
        (by fun_prop : Measurable (fun y : ℝ => ENNReal.ofReal ((1 - Real.exp y) ^ w))).mul
          (hg.comp measurable_jumpMap)
      rw [← lintegral_const_mul _ hgm, ← lintegral_indicator measurableSet_Iio]
      apply lintegral_congr
      intro y
      by_cases hy : y < 0
      · simp only [G, F, hy, ite_true, indicator_of_mem (show y ∈ Iio (0 : ℝ) from hy),
          historyLeftValue_eq (hξ.cadlag v) hs, hv', g]
        rw [Real.mul_rpow (Real.exp_pos _).le (one_sub_exp_pos hy).le,
          ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
          Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm (ξ v s) w, mul_assoc]
      · simp [G, hy]

/-- The expected test of a birth segment under the relative daughter-size power bias. -/
@[expose] noncomputable def birthBiasedSegmentIntegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ξ : Ω → Path) (ζ : Ω → ℝ≥0∞) (w : ℝ)
    (H : (ℝ≥0 × Path) × ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ v, ∑' s : jumpTimes (ξ v),
    if (s.1 : ℝ≥0∞) < ζ v ∧ signedJump (ξ v) s.1 < 0 then
      ENNReal.ofReal ((Real.exp (Function.leftLim (ξ v) s.1) *
        (1 - Real.exp (signedJump (ξ v) s.1))) ^ w) *
        H ((s.1, preJumpPath (ξ v) s.1), jumpMap (signedJump (ξ v) s.1)) else 0 ∂μ

/-- The birth-biased segment is obtained by sampling a time, an independent Esscher mother,
and a daughter mark. At a positive root with negative jumps, the time and mark factors can
be normalized using `daughterLevy_rate`. -/
theorem birthBiasedSegmentIntegral_eq_esscher {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {c : Characteristics}
    {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} {η : Ω' → Path} {ζ' : Ω' → ℝ≥0∞}
    {w r : ℝ} (hw : 0 < w) (hfin : c.kappa w ≠ ⊤)
    (hr : 0 < r) (hstrip : ∀ q ∈ Icc 0 r, c.Psi (q + w) ≠ ⊤)
    (hξ : IsDriver c ξ ζ μ) {hexp}
    (hη : IsDriver (esscherCharacteristics c w hw hfin hexp) η ζ' ν)
    {H : (ℝ≥0 × Path) × ℝ → ℝ≥0∞} (hH : Measurable H) :
    birthBiasedSegmentIntegral μ ξ ζ w H =
      ∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal (Real.exp (s * (c.Psi w).toReal)) *
        (∫⁻ v, ∫⁻ z, H ((s, preJumpPath (η v) s), z) ∂daughterLevy c w ∂ν) ∂lebNN := by
  rw [birthBiasedSegmentIntegral, lintegral_birthBiased_jumpHistory hξ w hH]
  apply lintegral_congr
  intro s
  let extHistory (f : Iic s → ℝ) (t : ℝ≥0) : ℝ :=
    if ht : t < s then f ⟨t, ht.le⟩ else 0
  have hext : Measurable extHistory := by
    apply Measurable.of_eval
    intro t
    by_cases ht : t < s
    · simpa only [extHistory, dite_eq_left ht] using
        (measurable_pi_apply (⟨t, ht.le⟩ : Iic s) :
          Measurable fun f : Iic s → ℝ => f ⟨t, ht.le⟩)
    · simpa only [extHistory, dite_eq_right ht] using
        (measurable_const : Measurable fun _ : Iic s → ℝ => (0 : ℝ))
  have he (f : Path) : extHistory (fun t => f t.1) = preJumpPath f s := by
    funext t
    by_cases ht : t < s <;> simp [extHistory, preJumpPath, ht]
  let : IsFiniteMeasure (daughterLevy c w) :=
    ⟨by rw [daughterLevy_univ]; exact lt_top_iff_ne_top.mpr (negativeMoment_ne_top_of_kappa_ne_top hfin)⟩
  let G (f : Iic s → ℝ) := ∫⁻ z, H ((s, extHistory f), z) ∂daughterLevy c w
  have hG : Measurable G :=
    (hH.comp ((measurable_const.prodMk (hext.comp measurable_fst)).prodMk
      measurable_snd)).lintegral_prod_right'
  have h := lintegral_horizon_esscher hw hfin hr hstrip hξ hη s hG
  simp only [G, he] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  ring


end GrowthFragmentationMartingales.N13
