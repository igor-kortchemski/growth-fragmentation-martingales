/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.DirectRiemann
public import GrowthFragmentationMartingales.Proofs.Entrance.RenewalEquation

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open BGW.Probability (renewalMeasure)

namespace GrowthFragmentationMartingales.N17

/-- The probability that a positive renewal step contains an age, extended by
zero at negative ages. -/
@[expose] noncomputable def ageTail (ν : Measure ℝ) (r : ℝ) : ℝ≥0∞ :=
  if 0 ≤ r then ν (Ioi r) else 0

theorem measurable_ageTail (ν : Measure ℝ) : Measurable (ageTail ν) :=
  (show Antitone (fun r : ℝ => ν (Ioi r)) from
    fun _ _ hab => measure_mono (Ioi_subset_Ioi hab)).measurable.ite
      (measurableSet_le measurable_const measurable_id) measurable_const

/-- The convolution with the step-height tail counts the unique renewal
interval containing the level. Strict upper endpoints assign a renewal point
to the interval beginning at that point. -/
theorem lintegral_ageTail_renewalMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Ioi 0)ᶜ = 0) (r : ℝ) :
    (∫⁻ u, ageTail ν (r - u) ∂renewalMeasure ν) = if 0 ≤ r then 1 else 0 := by
  let f (r : ℝ) : ℝ≥0∞ := (Ici (0 : ℝ)).indicator (fun _ => 1) r
  have hf : Measurable f := measurable_const.indicator measurableSet_Ici
  have he (r : ℝ) : (∫⁻ h, f (r - h) ∂ν) = ν (Iic r) := by
    have H : (fun h => f (r - h)) = (Iic r).indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext h
      simp only [f, indicator, mem_Ici, mem_Iic, sub_nonneg]
    rw [H, lintegral_indicator measurableSet_Iic, setLIntegral_one]
  have hpos : ∀ᵐ h ∂ν, 0 < h := hν
  have h := eq_renewalConvolution_of_equation ν hν hf (measurable_ageTail ν)
    (fun x => by by_cases hx : 0 ≤ x <;> simp [f, hx])
    (fun x hx => by simp [f, not_le_of_gt hx]) (fun x => ?_) r
  · simpa only [f, indicator, mem_Ici] using h.symm
  rw [he]
  by_cases hx : 0 ≤ x
  · simp only [f, indicator, mem_Ici, hx, ageTail, ite_true]
    have h := measure_add_measure_compl (μ := ν) (s := Iic x) measurableSet_Iic
    simpa [add_comm] using h.symm
  · have hz : ν (Iic x) = 0 := measure_mono_null (fun h hh => by
      exact fun hp => hx (hp.le.trans (show h ≤ x from hh))) hν
    simp [f, ageTail, hx, hz]

/-- A bounded characteristic of a marked renewal interval, averaged over
one cycle. Its age variable is cut to the half-open interval of the cycle. -/
@[expose] noncomputable def cycleAgeKernel {A : Type*} [MeasurableSpace A]
    (ρ : Measure A) (H : A → ℝ) (F : A × ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ a, if 0 ≤ r ∧ r < H a then F (a, r) else 0 ∂ρ

private theorem measurable_gatedCharacteristic {A : Type*} [MeasurableSpace A]
    {H : A → ℝ} (hH : Measurable H) {F : A × ℝ → ℝ} (hF : Measurable F) :
    Measurable (fun p : A × ℝ => if 0 ≤ p.2 ∧ p.2 < H p.1 then F p else 0) :=
  hF.ite ((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (hH.comp measurable_fst))) measurable_const

theorem measurable_cycleAgeKernel {A : Type*} [MeasurableSpace A]
    (ρ : Measure A) [SFinite ρ] {H : A → ℝ} (hH : Measurable H)
    {F : A × ℝ → ℝ} (hF : Measurable F) :
    Measurable (cycleAgeKernel ρ H F) :=
  ((measurable_gatedCharacteristic hH hF).stronglyMeasurable.integral_prod_left' (μ := ρ)).measurable

/-- The height tail dominates the averaged characteristic uniformly in every
other parameter of the test. -/
theorem cycleAgeKernel_bounds {A : Type*} [MeasurableSpace A]
    (ρ : Measure A) [IsFiniteMeasure ρ] {H : A → ℝ} (hH : Measurable H)
    {F : A × ℝ → ℝ} {C : ℝ}
    (hbound : ∀ p, F p ∈ Icc 0 C) (r : ℝ) :
    cycleAgeKernel ρ H F r ∈ Icc 0 (C * (ageTail (ρ.map H) r).toReal) := by
  constructor
  · apply integral_nonneg
    intro a
    change 0 ≤ (if 0 ≤ r ∧ r < H a then F (a, r) else 0)
    split_ifs
    · exact (hbound _).1
    · exact le_rfl
  by_cases hr : 0 ≤ r
  · let S := H ⁻¹' Ioi r
    have hS : MeasurableSet S := hH measurableSet_Ioi
    have he : (fun a => if 0 ≤ r ∧ r < H a then F (a, r) else 0) =
        S.indicator (fun a => F (a, r)) := by
      ext a
      simp [S, Set.indicator, hr]
    rw [cycleAgeKernel, he, integral_indicator hS, ageTail, ite_eq_left hr, Measure.map_apply hH
      measurableSet_Ioi]
    change (∫ a in S, F (a, r) ∂ρ) ≤ C * (ρ S).toReal
    rw [show C * (ρ S).toReal = ∫ _ in S, C ∂ρ by simp [measureReal_def, mul_comm]]
    apply integral_mono_of_nonneg
    · exact ae_of_all _ fun a => (hbound (a, r)).1
    · exact integrable_const _
    · exact ae_of_all _ fun a => (hbound (a, r)).2
  · simp [cycleAgeKernel, ageTail, hr]


private theorem cycleAgeKernel_oneSided {A : Type*} [MeasurableSpace A]
    (ρ : Measure A) [IsFiniteMeasure ρ] {H : A → ℝ} (hH : Measurable H)
    {F : A × ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ p, F p ∈ Icc 0 C)
    (hreg : ∀ x : ℝ, ∀ᵐ a ∂ρ,
      (∃ L, Tendsto (fun r => F (a, r)) (𝓝[<] x) (𝓝 L)) ∧
        ∃ R, Tendsto (fun r => F (a, r)) (𝓝[>] x) (𝓝 R)) :
    ∀ x : ℝ, (∃ L, Tendsto (cycleAgeKernel ρ H F) (𝓝[<] x) (𝓝 L)) ∧
      ∃ R, Tendsto (cycleAgeKernel ρ H F) (𝓝[>] x) (𝓝 R) := by
  classical
  let G (r : ℝ) (a : A) := if 0 ≤ r ∧ r < H a then F (a, r) else 0
  have hlim (l : Filter ℝ) [l.IsCountablyGenerated]
      (hl : ∀ᵐ a ∂ρ, ∃ v, Tendsto (fun r => G r a) l (𝓝 v)) :
      ∃ v, Tendsto (cycleAgeKernel ρ H F) l (𝓝 v) := by
    let V (a : A) := if h : ∃ v, Tendsto (fun r => G r a) l (𝓝 v) then h.choose else 0
    refine ⟨∫ a, V a ∂ρ, tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun r => ((measurable_gatedCharacteristic hH hF).comp
        measurable_prodMk_right).aestronglyMeasurable)
      (Eventually.of_forall fun r => ae_of_all _ fun a => ?_) (integrable_const _) ?_⟩
    · change ‖G r a‖ ≤ C
      unfold G
      split_ifs with h
      · rw [Real.norm_eq_abs, abs_of_nonneg (hbound _).1]
        exact (hbound _).2
      · simpa using hC
    · filter_upwards [hl] with a ha
      simpa only [V, dite_eq_left ha] using ha.choose_spec
  intro x
  have hgate (a : A) (l : Filter ℝ) {v : ℝ} {b : Prop}
      (he : ∀ᶠ u in l, (0 ≤ u ∧ u < H a) ↔ b)
      (hv : Tendsto (fun r => F (a, r)) l (𝓝 v)) :
      ∃ v, Tendsto (fun r => G r a) l (𝓝 v) := by
    by_cases hb : b
    · refine ⟨v, hv.congr' ?_⟩
      filter_upwards [he] with u hu
      simp [G, hu.mpr hb]
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [he] with u hu
      exact (ite_eq_right (not_congr hu |>.mpr hb)).symm
  constructor
  · apply hlim
    filter_upwards [hreg x] with a ha
    obtain ⟨v, hv⟩ := ha.1
    have he := (finite_intervals_oneSided (ι := Unit) (fun _ => 0) (fun _ => H a) x).1
    exact hgate a _ (by simpa only [iUnion_const, mem_Ico, mem_Ioc] using he) hv
  · apply hlim
    filter_upwards [hreg x] with a ha
    obtain ⟨v, hv⟩ := ha.2
    have he := (finite_intervals_oneSided (ι := Unit) (fun _ => 0) (fun _ => H a) x).2
    exact hgate a _ (by simpa only [iUnion_const, mem_Ico] using he) hv

/-- Bounded marked-cycle tests with one-sided age limits admit the public key
renewal theorem. The limit integrates the same characteristic against the
length-biased sampling of a mark and its age. -/
theorem tendsto_cycleAgeKernel_renewalMeasure {A : Type*} [MeasurableSpace A]
    (ρ : Measure A) [IsProbabilityMeasure ρ] {H : A → ℝ} (hH : Measurable H)
    {F : A × ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ p, F p ∈ Icc 0 C)
    (hreg : ∀ x : ℝ, ∀ᵐ a ∂ρ,
      (∃ L, Tendsto (fun r => F (a, r)) (𝓝[<] x) (𝓝 L)) ∧
        ∃ R, Tendsto (fun r => F (a, r)) (𝓝[>] x) (𝓝 R))
    (hpos : (ρ.map H) (Ioi 0)ᶜ = 0)
    (hnlat : BGW.Probability.IsNonLattice (ρ.map H))
    (hint : Integrable id (ρ.map H)) (hmean : 0 < ∫ u, u ∂ρ.map H) :
    Tendsto (fun t => ∫ u, cycleAgeKernel ρ H F (t - u) ∂renewalMeasure (ρ.map H))
      atTop (𝓝 ((∫ u, u ∂ρ.map H)⁻¹ * ∫ r in Ioi 0, cycleAgeKernel ρ H F r)) := by
  let ν := ρ.map H
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).2 inferInstance
  have ht : Antitone (fun r : ℝ => ν (Ioi r)) :=
    fun _ _ hab => measure_mono (Ioi_subset_Ioi hab)
  have hp : (0 : ℝ → ℝ) ≤ᵐ[ν] id :=
    (show ∀ᵐ a ∂ν, 0 < a from hpos).mono fun _ ha => ha.le
  have htail : (∫⁻ r in Ioi (0 : ℝ), ν (Ioi r)) < ⊤ := by
    change (∫⁻ r in Ioi (0 : ℝ), ν {a | r < id a}) < ⊤
    rw [← lintegral_eq_lintegral_meas_lt ν hp hint.aemeasurable]
    exact (hasFiniteIntegral_iff_ofReal hp).mp hint.hasFiniteIntegral
  have hneg (r : ℝ) (hr : r < 0) : cycleAgeKernel ρ H F r = 0 := by
    simp [cycleAgeKernel, not_le_of_gt hr]
  have hbad := countable_discontinuities_of_oneSided (cycleAgeKernel_oneSided ρ hH hF hC hbound hreg)
  have hcont : ∀ᵐ r ∂(volume : Measure ℝ), ContinuousAt (cycleAgeKernel ρ H F) r :=
    (hbad.ae_notMem volume).mono fun _ hr => not_not.mp hr
  have hdom (r : ℝ) (hr : 0 ≤ r) :
      ENNReal.ofReal (cycleAgeKernel ρ H F r) ≤ ENNReal.ofReal C * ν (Ioi r) := by
    refine (ENNReal.ofReal_le_ofReal (cycleAgeKernel_bounds ρ hH hbound r).2).trans_eq ?_
    rw [ageTail, ite_eq_left hr, ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hdri := directlyRiemannIntegrable_of_ae_continuous hneg hcont
    (g := fun r => ENNReal.ofReal C * ν (Ioi r))
    (fun _ _ hab => mul_le_mul_right (ht hab) _)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
    (by rw [lintegral_const_mul _ ht.measurable]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail)
    hdom
  exact BGW.Probability.keyRenewal ν hpos hnlat hint hmean _ (measurable_cycleAgeKernel ρ hH hF)
    (fun r => (cycleAgeKernel_bounds ρ hH hbound r).1) hneg hdri


/-- Uniform domination of renewal expectations allows one to average over
independent earlier marks, including their total height as a level offset. -/
theorem tendsto_cycleWindow_renewalMeasure {A Q : Type*}
    [MeasurableSpace A] [MeasurableSpace Q]
    (ρ : Measure A) [IsProbabilityMeasure ρ] (σ : Measure Q) [IsFiniteMeasure σ]
    {H : A → ℝ} (hH : Measurable H) {d : Q → ℝ} (hd : Measurable d)
    {F : Q × (A × ℝ) → ℝ} (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ p, F p ∈ Icc 0 C)
    (hreg : ∀ᵐ q ∂σ, ∀ x : ℝ, ∀ᵐ a ∂ρ,
      (∃ L, Tendsto (fun r => F (q, (a, r))) (𝓝[<] x) (𝓝 L)) ∧
        ∃ R, Tendsto (fun r => F (q, (a, r))) (𝓝[>] x) (𝓝 R))
    (hpos : (ρ.map H) (Ioi 0)ᶜ = 0)
    (hnlat : BGW.Probability.IsNonLattice (ρ.map H))
    (hint : Integrable id (ρ.map H)) (hmean : 0 < ∫ u, u ∂ρ.map H) :
    let k (q : Q) := cycleAgeKernel ρ H (fun p => F (q, p))
    Tendsto (fun t => ∫ q, (∫ u, k q (t - d q - u) ∂renewalMeasure (ρ.map H)) ∂σ)
      atTop (𝓝 (∫ q, (∫ u, u ∂ρ.map H)⁻¹ * (∫ r in Ioi 0, k q r) ∂σ)) := by
  dsimp only
  let ν := ρ.map H
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).2 inferInstance
  let U := renewalMeasure ν
  let _ : SFinite U := by
    change SFinite (Measure.sum (BGW.Probability.convPow ν))
    have (n : ℕ) : IsProbabilityMeasure (BGW.Probability.convPow ν n) := by
      induction n with
      | zero => rw [BGW.Probability.convPow_zero]; infer_instance
      | succ n ih => rw [BGW.Probability.convPow_succ]; infer_instance
    infer_instance
  let k (p : Q × ℝ) := cycleAgeKernel ρ H (fun v => F (p.1, v)) p.2
  have hk : Measurable k := by
    let j (p : (Q × ℝ) × A) :=
      if 0 ≤ p.1.2 ∧ p.1.2 < H p.2 then F (p.1.1, (p.2, p.1.2)) else 0
    have hj : Measurable j :=
      (hF.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).ite
        ((measurableSet_le measurable_const (measurable_snd.comp measurable_fst)).inter
        (measurableSet_lt (measurable_snd.comp measurable_fst) (hH.comp measurable_snd)))
        measurable_const
    exact (hj.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable
  have hK (q : Q) (t : ℝ) : ∫ u, k (q, t - u) ∂U ∈ Icc 0 C := by
    have hm : Measurable (fun u => ageTail ν (t - u)) :=
      (measurable_ageTail ν).comp (measurable_const.sub measurable_id)
    have hmass := lintegral_ageTail_renewalMeasure ν hpos t
    have hI : Integrable (fun u => (ageTail ν (t - u)).toReal) U :=
      integrable_toReal_of_lintegral_ne_top hm.aemeasurable (by rw [hmass]; split_ifs <;> simp)
    have hreal : (∫ u, (ageTail ν (t - u)).toReal ∂U) ≤ 1 := by
      rw [integral_toReal hm.aemeasurable (ae_of_all _ fun u => by
        unfold ageTail
        split_ifs <;> simp), hmass]
      split_ifs <;> simp
    have hb (u : ℝ) := cycleAgeKernel_bounds ρ hH (fun p => hbound (q, p)) (t - u)
    refine ⟨integral_nonneg (fun u => (hb u).1), ?_⟩
    calc
      _ ≤ ∫ u, C * (ageTail ν (t - u)).toReal ∂U :=
        integral_mono_of_nonneg (ae_of_all _ fun u => (hb u).1)
          (hI.const_mul C) (ae_of_all _ fun u => (hb u).2)
      _ ≤ C := by
        rw [integral_const_mul]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hreal hC
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_ (integrable_const _) ?_
  · refine Eventually.of_forall fun t => ?_
    have he : Measurable (fun p : Q × ℝ => k (p.1, t - d p.1 - p.2)) :=
      hk.comp (measurable_fst.prodMk ((measurable_const.sub (hd.comp measurable_fst)).sub
        measurable_snd))
    exact (he.stronglyMeasurable.integral_prod_right' (ν := U)).aestronglyMeasurable
  · exact Eventually.of_forall fun t => ae_of_all _ fun q => by
      have hh := hK q (t - d q)
      change ‖∫ u, k (q, t - d q - u) ∂U‖ ≤ C
      rw [Real.norm_eq_abs, abs_of_nonneg hh.1]
      exact hh.2
  · filter_upwards [hreg] with q hq
    have hs : Tendsto (fun t : ℝ => t - d q) atTop atTop := by
      refine tendsto_atTop.mpr fun b => ?_
      filter_upwards [eventually_ge_atTop (b + d q)] with t ht
      exact le_sub_iff_add_le.mpr ht
    exact (tendsto_cycleAgeKernel_renewalMeasure ρ hH (hF.comp measurable_prodMk_left) hC
      (fun p => hbound (q, p)) hq hpos hnlat hint hmean).comp hs

end GrowthFragmentationMartingales.N17
