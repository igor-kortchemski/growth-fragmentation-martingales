/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.LampertiTail
public import GrowthFragmentationMartingales.Proofs.Entrance.CycleLaw
public import GrowthFragmentationMartingales.Proofs.Entrance.OvershootContinuity
public import GrowthFragmentationMartingales.Proofs.DriverLLN.Basic
public import GrowthFragmentationMartingales.Defs.Spine

public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

/-- A vanishing nonnegative time shift in a càdlàg realization does not change
the limiting bounded continuous finite-dimensional observations. -/
theorem tendsto_integral_observations_add_shift {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → Path}
    (hZ : ∀ t, Measurable fun w => Z w t) (hcad : ∀ w, IsCadlag (Z w))
    {τ : ℕ → Ω → ℝ≥0} (hm : ∀ n, Measurable (τ n))
    (hτ : ∀ᵐ w ∂μ, Tendsto (fun n => τ n w) atTop (𝓝 0))
    {k : ℕ} (s : Fin k → ℝ≥0) {g : (Fin k → ℝ) → ℝ} (hg : Continuous g)
    {C : ℝ} (hC : ∀ z, |g z| ≤ C) :
    Tendsto (fun n => ∫ w, g (fun i => Z w (s i + τ n w)) ∂μ) atTop
      (𝓝 (∫ w, g (fun i => Z w (s i)) ∂μ)) := by
  have he := PlanarMapsGrowthFragmentations.CellMeasurable.measurable_eval hcad hZ
  refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ (integrable_const _) ?_ ?_
  · intro n
    exact (hg.measurable.comp (measurable_pi_iff.mpr fun i =>
      he.comp (measurable_id.prodMk ((hm n).const_add (s i))))).aestronglyMeasurable
  · intro n
    exact ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hC _
  · filter_upwards [hτ] with w hw
    apply hg.continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro i
    apply (continuousWithinAt_Ioi_iff_Ici.mp ((hcad w).isRightContinuous (s i))).tendsto.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun _ => ?_⟩
    · simpa only [add_zero] using hw.const_add (s i)
    · exact le_add_of_nonneg_right (show 0 ≤ τ _ w from zero_le)

/-- Finite backward truncations, shifted to their first retained time, recover
the finite-dimensional observations of a compatible càdlàg realization. A
vanishing positive offset places every evaluation in the retained tail. -/
theorem tendsto_integral_truncated_observations {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → Path} {F : ℕ → Ω → Path}
    (hZ : ∀ t, Measurable fun w => Z w t) (hcad : ∀ w, IsCadlag (Z w))
    {τ : ℕ → Ω → ℝ≥0} (hm : ∀ n, Measurable (τ n))
    (hτ : ∀ᵐ w ∂μ, Tendsto (fun n => τ n w) atTop (𝓝 0))
    (heq : ∀ w n t, τ n w < t → F n w t = Z w t)
    {k : ℕ} (s : Fin k → ℝ≥0) {g : (Fin k → ℝ) → ℝ} (hg : Continuous g)
    {C : ℝ} (hC : ∀ z, |g z| ≤ C) :
    Tendsto (fun n => ∫ w, g (fun i => F n w (s i + (τ n w + 1 / (n + 1 : ℝ≥0)))) ∂μ)
      atTop (𝓝 (∫ w, g (fun i => Z w (s i)) ∂μ)) := by
  let δ (n : ℕ) (w : Ω) : ℝ≥0 := τ n w + 1 / (n + 1 : ℝ≥0)
  have hδ : ∀ᵐ w ∂μ, Tendsto (fun n => δ n w) atTop (𝓝 0) := by
    filter_upwards [hτ] with w hw
    simpa only [δ, add_zero] using hw.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  apply (tendsto_integral_observations_add_shift hZ hcad
    (τ := δ) (fun n => (hm n).add_const _) hδ s hg hC).congr
  intro n
  apply integral_congr_ae
  apply ae_of_all
  intro w
  change g (fun i => Z w (s i + δ n w)) = g (fun i => F n w (s i + δ n w))
  apply congrArg g
  funext i
  exact (heq w n _ (lt_of_lt_of_le
    (lt_add_of_pos_right _ (by positivity : 0 < 1 / (n + 1 : ℝ≥0)))
    (le_add_of_nonneg_left (show 0 ≤ s i from zero_le)))).symm


private noncomputable def ageTime (β : ℝ) (s : ℝ≥0) (r : ℝ) : ℝ≥0 :=
  (Real.exp (β * r)).toNNReal * s

private theorem continuous_ageTime (β : ℝ) (s : ℝ≥0) : Continuous (ageTime β s) :=
  (continuous_real_toNNReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul_const s

private theorem strictMono_ageTime {β : ℝ} (hβ : 0 < β) {s : ℝ≥0} (hs : 0 < s) :
    StrictMono (ageTime β s) := by
  intro r v hrv
  apply mul_lt_mul_of_pos_right _ hs
  rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (Real.exp_nonneg _),
    Real.coe_toNNReal _ (Real.exp_nonneg _), Real.exp_lt_exp]
  exact mul_lt_mul_of_pos_left hrv hβ

private theorem oneSided_dilated_eval {f : Path} (hf : IsCadlag f) {β : ℝ} (hβ : 0 < β)
    (s : ℝ≥0) (r : ℝ) :
    (∃ L, Tendsto (fun u => Real.exp (-u) * f (ageTime β s u)) (𝓝[<] r) (𝓝 L)) ∧
      Tendsto (fun u => Real.exp (-u) * f (ageTime β s u)) (𝓝[>] r)
        (𝓝 (Real.exp (-r) * f (ageTime β s r))) := by
  have hm : Continuous fun u : ℝ => Real.exp (-u) := Real.continuous_exp.comp continuous_neg
  rcases eq_or_lt_of_le (zero_le : 0 ≤ s) with rfl | hs
  · have hc : Continuous fun u : ℝ => Real.exp (-u) * f (ageTime β 0 u) := by
      simpa only [ageTime, mul_zero] using hm.mul_const (f 0)
    exact ⟨⟨_, hc.continuousAt.continuousWithinAt⟩, hc.continuousAt.continuousWithinAt⟩
  have ht := continuous_ageTime β s
  have hmono := strictMono_ageTime hβ hs
  have hleft : Tendsto (ageTime β s) (𝓝[<] r) (𝓝[<] (ageTime β s r)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht.continuousAt.continuousWithinAt, by
      filter_upwards [self_mem_nhdsWithin (s := Iio r)] with u hu
      exact hmono hu⟩
  have hright : Tendsto (ageTime β s) (𝓝[>] r) (𝓝[>] (ageTime β s r)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht.continuousAt.continuousWithinAt, by
      filter_upwards [self_mem_nhdsWithin (s := Ioi r)] with u hu
      exact hmono hu⟩
  obtain ⟨L, hL⟩ := hf.tendsto_nhdsLT (ageTime β s r)
  exact ⟨⟨_, hm.continuousAt.continuousWithinAt.tendsto.mul (hL.comp hleft)⟩,
    hm.continuousAt.continuousWithinAt.tendsto.mul
      ((hf.isRightContinuous _).tendsto.comp hright)⟩

/-- Bounded continuous observations of a fixed càdlàg window have one-sided
limits as its age changes the Lamperti space and time scales. -/
theorem oneSided_dilated_observations {f : Path} (hf : IsCadlag f) {β : ℝ} (hβ : 0 < β)
    {k : ℕ} (s : Fin k → ℝ≥0) {g : (Fin k → ℝ) → ℝ} (hg : Continuous g) (r : ℝ) :
    let F (u : ℝ) := g (fun i => Real.exp (-u) * f ((Real.exp (β * u)).toNNReal * s i))
    (∃ L, Tendsto F (𝓝[<] r) (𝓝 L)) ∧ Tendsto F (𝓝[>] r) (𝓝 (F r)) := by
  dsimp only
  choose L hL using fun i => (oneSided_dilated_eval hf hβ (s i) r).1
  exact ⟨⟨g L, hg.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hL)⟩,
    hg.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr
      fun i => (oneSided_dilated_eval hf hβ (s i) r).2)⟩



/-- For a fixed positive observation time, almost every Lebesgue age dilates it
to a continuity point of the underlying càdlàg window. -/
theorem ae_continuousAt_ageTime {f : Path} (hf : IsCadlag f) {β : ℝ} (hβ : 0 < β)
    {s : ℝ≥0} (hs : 0 < s) :
    ∀ᵐ r ∂(volume : Measure ℝ), ContinuousAt f ((Real.exp (β * r)).toNNReal * s) := by
  change ∀ᵐ r ∂(volume : Measure ℝ), ContinuousAt f (ageTime β s r)
  let G (r : ℝ) := Real.exp (-r) * f (ageTime β s r)
  have hbad := countable_discontinuities_of_oneSided (f := G) (fun r => by
    obtain ⟨hl, hr⟩ := oneSided_dilated_eval hf hβ s r
    exact ⟨hl, ⟨G r, hr⟩⟩)
  filter_upwards [hbad.ae_notMem (volume : Measure ℝ)] with r hr
  have hG : ContinuousAt G r := not_not.mp hr
  have hF : ContinuousAt (fun v => f (ageTime β s v)) r := by
    have hc : ContinuousAt (fun v : ℝ => Real.exp v * G v) r :=
      Real.continuous_exp.continuousAt.mul hG
    have he (v : ℝ) : Real.exp v * G v = f (ageTime β s v) := by
      change Real.exp v * (Real.exp (-v) * f (ageTime β s v)) = _
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    simpa only [he] using hc
  let inv (t : ℝ≥0) : ℝ := Real.log ((t : ℝ) / s) / β
  have hs' : 0 < (s : ℝ) := hs
  have htime (v : ℝ) : (ageTime β s v : ℝ) = Real.exp (β * v) * s := by
    simp [ageTime, Real.coe_toNNReal _ (Real.exp_nonneg _)]
  have hinv : inv (ageTime β s r) = r := by
    change Real.log ((ageTime β s r : ℝ) / s) / β = r
    rw [htime, mul_div_cancel_right₀ _ hs'.ne', Real.log_exp,
      mul_comm β r, mul_div_cancel_right₀ _ hβ.ne']
  have htime_pos : 0 < (ageTime β s r : ℝ) := by rw [htime]; positivity
  have hd : ContinuousAt (fun t : ℝ≥0 => (t : ℝ) / s) (ageTime β s r) :=
    (continuous_subtype_val.div_const (s : ℝ)).continuousAt
  have hc : ContinuousAt inv (ageTime β s r) :=
    ((Real.continuousAt_log (div_pos htime_pos hs').ne').comp (f := fun t : ℝ≥0 => (t : ℝ) / s)
      hd).div_const β
  have hi : Tendsto inv (𝓝 (ageTime β s r)) (𝓝 r) := by
    simpa only [hinv] using hc.tendsto
  have hh : Tendsto (fun t => f (ageTime β s (inv t))) (𝓝 (ageTime β s r))
      (𝓝 (f (ageTime β s r))) := hF.tendsto.comp hi
  refine hh.congr' ?_
  filter_upwards [Ioi_mem_nhds (show 0 < ageTime β s r from htime_pos)] with t ht
  congr 1
  apply NNReal.eq
  rw [htime]
  change Real.exp (β * (Real.log ((t : ℝ) / s) / β)) * s = _
  rw [mul_div_cancel₀ _ hβ.ne', Real.exp_log (div_pos (show 0 < (t : ℝ) from ht) hs'),
    div_mul_cancel₀ _ hs'.ne']

/-- A finite-dimensional convergence proof for one driver establishes the
driver quantifier in the entrance-law definition when killing is zero. -/
theorem isEntranceLaw_of_one_driver {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    {c : Characteristics} {α : ℝ} {μ : Measure Ω} {ρ : Measure A}
    {y : Ω → Path} {ζ : Ω → ℝ≥0∞} {Z : A → Path}
    (hy : IsDriver c y ζ μ) (hk : c.killing = 0)
    (hρ : IsProbabilityMeasure ρ) (hZ : ∀ t, Measurable fun a => Z a t)
    (hcad : ∀ᵐ a ∂ρ, IsCadlag (Z a))
    (hlim : ∀ (k : ℕ) (s : Fin k → ℝ≥0) (g : (Fin k → ℝ) → ℝ), Continuous g →
      (∃ C, ∀ z, |g z| ≤ C) →
      Tendsto (fun x => ∫ w, g (fun i => cellProcess α x (y w) (ζ w) (s i)) ∂μ) (𝓝[>] 0)
        (𝓝 (∫ a, g (fun i => Z a (s i)) ∂ρ))) :
    IsEntranceLaw c α Z ρ := by
  refine ⟨hρ, hZ, hcad, fun Ω' _ ν η ζ' hη k s g hg hb => ?_⟩
  apply (hlim k s g hg hb).congr'
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with x hx
  let G (f : DLoc) := g (fun i => cellProcess α x f.1 ⊤ (s i))
  have hG : Measurable G := hg.measurable.comp (measurable_pi_iff.mpr fun i =>
    measurable_cellProcess_top measurable_id measurable_const (fun _ => hx) measurable_const α)
  calc
    _ = ∫ w, G (N4.driverPath hy w) ∂μ := by
      apply integral_congr_ae
      filter_upwards [DriverLLN.ae_lifetime_eq_top c y ζ μ hy hk] with w hw
      simp only [hw, G]
      rfl
    _ = ∫ f, G f ∂μ.map (N4.driverPath hy) :=
      (integral_map (N4.measurable_driverPath hy).aemeasurable hG.aestronglyMeasurable).symm
    _ = ∫ f, G f ∂ν.map (N4.driverPath hη) := by rw [map_driverPath_eq hy hη]
    _ = ∫ w, G (N4.driverPath hη w) ∂ν :=
      integral_map (N4.measurable_driverPath hη).aemeasurable hG.aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [DriverLLN.ae_lifetime_eq_top c η ζ' ν hη hk] with w hw
      simp only [hw, G]
      rfl


/-- A multiplication of the initial mass dilates the Lamperti time scale. -/
theorem cellProcess_mul_initial {α x m : ℝ} (hx : 0 < x) (hm : 0 < m)
    (y : Path) (ζ : ℝ≥0∞) (t : ℝ≥0) :
    cellProcess α (m * x) y ζ t =
      m * cellProcess α x y ζ ((m ^ α).toNNReal * t) := by
  classical
  have he : (t : ℝ) * (m * x) ^ α = ((m ^ α).toNNReal * t : ℝ≥0).toReal * x ^ α := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.rpow_nonneg hm.le _),
      Real.mul_rpow hm.le hx.le]
    ring
  unfold cellProcess
  rw [he]
  by_cases ht : ENNReal.ofReal (((m ^ α).toNNReal * t : ℝ≥0).toReal * x ^ α) <
      lampertiTotal α y ζ
  · simp only [hx, mul_pos hm hx, ht, and_self, ite_true, mul_assoc]
  · simp only [ht, and_false, ite_false, mul_zero]

/-- At almost-sure continuity times, observation errors tending to zero in
either time direction leave the same finite-dimensional expectation. -/
theorem tendsto_integral_observations_time_perturbation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → Path}
    (hZ : ∀ t, Measurable fun w => Z w t) (hcad : ∀ w, IsCadlag (Z w))
    {k : ℕ} (s : Fin k → ℝ≥0) (hs : ∀ᵐ w ∂μ, ∀ i, ContinuousAt (Z w) (s i))
    {τ : ℕ → Ω → Fin k → ℝ≥0} (hm : ∀ n i, Measurable fun w => τ n w i)
    (hτ : ∀ᵐ w ∂μ, ∀ i, Tendsto (fun n => τ n w i) atTop (𝓝 (s i)))
    {g : (Fin k → ℝ) → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ z, |g z| ≤ C) :
    Tendsto (fun n => ∫ w, g (fun i => Z w (τ n w i)) ∂μ) atTop
      (𝓝 (∫ w, g (fun i => Z w (s i)) ∂μ)) := by
  have he := PlanarMapsGrowthFragmentations.CellMeasurable.measurable_eval hcad hZ
  refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ (integrable_const _) ?_ ?_
  · intro n
    exact (hg.measurable.comp (measurable_pi_iff.mpr fun i =>
      he.comp (measurable_id.prodMk (hm n i)))).aestronglyMeasurable
  · intro n
    exact ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hC _
  · filter_upwards [hs, hτ] with w hw ht
    exact hg.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i => (hw i).tendsto.comp (ht i))

end GrowthFragmentationMartingales.N17
