/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.EntranceRestart
public import GrowthFragmentationMartingales.Proofs.S42.SpectralPassage
public import GrowthFragmentationMartingales.Proofs.DriverLLN.Main
public import GrowthFragmentationMartingales.Proofs.S42.EveRank
public import BGW.StableTrees.LadderJumpEstimateAux

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations
open PlanarMapsGrowthFragmentations.LampertiPath
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N28

open N5 N17 DriverLLN

private theorem eventually_driver_le_linear {A : Type*} [MeasurableSpace A] {ν : Measure A}
    {c c' : Characteristics} {ω : ℝ} {y : A → Path} {l : A → ℝ≥0∞}
    (hc : c.IsAdmissible ω) (hs : c'.IsShiftOf c ω) (hy : IsDriver c' y l ν) :
    ∀ᵐ a ∂ν, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop, y a t ≤ C * t := by
  obtain ⟨hk, hzero, d, hd, hder⟩ := shift_positive_mean hc hs
  let _ := hy.isProbabilityMeasure
  obtain ⟨r, hr, hfin⟩ := exists_psi_ne_top_Ioo_of_deriv c' hd.ne' hzero hder
  let b := r / 2
  have hb : 0 < b := half_pos hr
  have hfb := hfin b ⟨hb, half_lt_self hr⟩
  have hfin' : ∀ᶠ q in 𝓝[>] 0, c'.Psi q ≠ ⊤ := (nhdsGT_basis (0 : ℝ)).mem_iff.mpr ⟨r, hr, hfin⟩
  have hmoment := integrable_marginal_and_integral_eq c' y l ν hy hk hzero hb hfb hder hfin' 1
  have hmean : (∫ a, y a 1 ∂ν) = d := by simpa using hmoment.2
  have hnat := tendsto_nat_div c' y l ν hy hk hmoment.1 hr hfin
  rw [hmean] at hnat
  filter_upwards [hnat, ae_tendsto_blockOscillation_div c' y ν hy hk hzero hb hfb hder hfin' hr hfin]
    with a ha ho
  have hnat' := ha.eventually (Iio_mem_nhds (show d < d + 1 by linarith))
  have ho' := ho.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hnat'.and (ho'.and (eventually_ge_atTop (1 : ℕ))))
  refine ⟨d + 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (N : ℝ≥0)] with t ht
  let n := ⌊(t : ℝ)⌋₊
  have hn : N ≤ n := Nat.le_floor (by exact_mod_cast ht)
  have hnt : (n : ℝ≥0) ≤ t := by
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (t : ℝ)))
  have htn : t < (n : ℝ≥0) + 1 := by exact_mod_cast Nat.lt_floor_add_one (t : ℝ)
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_one.trans_le (hN n hn).2.2
  have h₁ := (div_lt_iff₀ hp).mp (hN n hn).1
  have h₂ := (div_lt_iff₀ hp).mp (hN n hn).2.1
  have h₃ := le_of_abs_le (abs_increment_le_blockOscillation c' y ν hy a n t hnt htn)
  calc
    y a t ≤ (d + 2) * (n : ℝ) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hnt) (by positivity)

private theorem eventually_eventTime_ge_linear {α x : ℝ} {y : Path}
    (hy : IsCadlag y) (hx : 0 < x) (hα : α < 0) (hInf : Tendsto y atTop atTop)
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ u : ℝ≥0 in atTop, C * (u : ℝ) ≤ (eventTime α x y u : ℝ) := by
  let D := 2 * C * (clockScale α x : ℝ)
  have hD : 0 < D := mul_pos (mul_pos (by norm_num) hC) (clockScale_pos hx)
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hInf.eventually_ge_atTop (Real.log D / (-α)))
  filter_upwards [eventually_ge_atTop (2 * B)] with u hu
  have hu' : 2 * (B : ℝ) ≤ u := by exact_mod_cast hu
  have hBu : (B : ℝ) ≤ u := by linarith [B.coe_nonneg]
  have htail : ENNReal.ofReal D * ENNReal.ofReal ((u : ℝ) - B) ≤ clock (-α) y u := by
    unfold PlanarMapsGrowthFragmentations.clock
    calc
      _ = ∫⁻ s in Ioc (B : ℝ) (u : ℝ), ENNReal.ofReal D := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
      _ ≤ ∫⁻ s in Ioc (B : ℝ) (u : ℝ), ENNReal.ofReal (Real.exp (-α * y s.toNNReal)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs => ENNReal.ofReal_le_ofReal ?_
        have hbs : B ≤ s.toNNReal := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (B.coe_nonneg.trans hs.1.le)]
          exact hs.1.le
        have hY := (div_le_iff₀ (neg_pos.mpr hα)).mp (hB _ hbs)
        rw [← Real.exp_log hD]
        exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := lintegral_mono_set (Ioc_subset_Ioc_left B.coe_nonneg)
  have ht := ENNReal.toReal_mono (clock_ne_top hy u) htail
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hBu)] at ht
  have he : (eventTime α x y u : ℝ) = (clock (-α) y u).toReal / clockScale α x := by
    rfl
  rw [he, le_div_iff₀ (show (0 : ℝ) < clockScale α x from clockScale_pos hx)]
  have hh : (u : ℝ) ≤ 2 * ((u : ℝ) - B) := by linarith
  calc
    _ ≤ (2 * ((u : ℝ) - B)) * (C * clockScale α x) :=
      by simpa only [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_right hh (show 0 ≤ C * (clockScale α x : ℝ) by positivity)
    _ ≤ _ := by convert ht using 1; unfold D; ring

private theorem eventually_cellProcess_le_exp {α x : ℝ} {y : Path} (hy : IsCadlag y)
    (hx : 0 < x) (hα : α < 0) (hInf : Tendsto y atTop atTop)
    {C : ℝ} (hC : 0 < C) (hlin : ∀ᶠ u : ℝ≥0 in atTop, y u ≤ C * u) :
    ∀ᶠ t : ℝ≥0 in atTop, cellProcess α x y ⊤ t ≤ x * Real.exp ((t : ℝ) / 2) := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hlin.and
    (eventually_eventTime_ge_linear hy hx hα hInf (show 0 < 2 * C by positivity)))
  have htop : lampertiTotal α y ⊤ = ⊤ := by
    simpa only [neg_neg] using lampertiTotal_eq_top_of_tendsto (neg_nonneg.mpr hα.le) hInf
  filter_upwards [eventually_ge_atTop (eventTime α x y B)] with t ht
  let u := inverseClock (-α) y (clockScale α x * t)
  have hl : ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ⊤ := by
    rw [htop]
    exact ENNReal.coe_lt_top
  have hu : eventTime α x y u = t := eventTime_inverseClock hy hx hl
  have hBu : B ≤ u := by
    apply (eventTime_strictMono hy hx).le_iff_le.mp
    rwa [hu]
  rw [cellProcess_eq_inverse hy hx, ite_eq_left hl]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx.le
  have ⟨h₁, h₂⟩ := hB u hBu
  rw [hu] at h₂
  linarith

/-- Under the positive-start law the path is eventually below an exponential
envelope with rate less than the rate used in Eve's ranking. -/
theorem ae_cellProcess_le_exp {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c c' : Characteristics} {ω α x : ℝ} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hc : c.IsAdmissible ω) (hs : c'.IsShiftOf c ω) (hα : α < 0) (hx : 0 < x)
    (hy : IsDriver c' y ζ μ) :
    ∀ᵐ w ∂μ, ∀ᶠ t : ℝ≥0 in atTop, cellProcess α x (y w) ⊤ t ≤ x * Real.exp ((t : ℝ) / 2) := by
  have hD := shifted_driver_tendsto_atTop hc hs hy
  have hL := eventually_driver_le_linear hc hs hy
  filter_upwards [hD, hL] with w hw hw'
  obtain ⟨C, hC, hlin⟩ := hw'
  exact eventually_cellProcess_le_exp (hy.cadlag w) hx hα hw.2 hC hlin

/-- Restrict an eventual exponential envelope to rational observations. -/
def eveEnvelope (f : Path) : Prop :=
  ∃ (C N : ℕ), ∀ r : ℚ≥0, (N : ℝ≥0) ≤ r →
    f r ≤ (C : ℝ) * Real.exp ((r : ℝ) / 2)

theorem measurableSet_eveEnvelope : MeasurableSet {f : Path | eveEnvelope f} := by
  have he : {f : Path | eveEnvelope f} =
      ⋃ C : ℕ, ⋃ N : ℕ, ⋂ r : {r : ℚ≥0 // (N : ℝ≥0) ≤ r},
        {f | f r.1 ≤ (C : ℝ) * Real.exp ((r.1 : ℝ) / 2)} := by
    ext f
    simp [eveEnvelope]
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply _) measurable_const

theorem eveEnvelope_of_eventually_le_exp {f : Path} {c : ℝ}
    (h : ∀ᶠ t : ℝ≥0 in atTop, f t ≤ c * Real.exp ((t : ℝ) / 2)) : eveEnvelope f := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp h
  obtain ⟨C, hC⟩ := exists_nat_gt c
  obtain ⟨N, hN⟩ := exists_nat_gt B
  exact ⟨C, N, fun r hr => (hB _ (hN.le.trans hr)).trans
    (mul_le_mul_of_nonneg_right hC.le (Real.exp_pos _).le)⟩

private theorem eventually_le_exp_of_eveEnvelope {f : Path} (hf : IsCadlag f) (h : eveEnvelope f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ≥0 in atTop, f t ≤ C * Real.exp ((t : ℝ) / 2) := by
  obtain ⟨C, N, h⟩ := h
  refine ⟨C, Nat.cast_nonneg _, ?_⟩
  filter_upwards [eventually_ge_atTop (N : ℝ≥0)] with t ht
  by_contra! hbad
  have hr : Tendsto f (𝓝[>] t) (𝓝 (f t)) := hf.isRightContinuous t
  have hc : Continuous (fun t : ℝ≥0 => (C : ℝ) * Real.exp ((t : ℝ) / 2)) := by fun_prop
  have hm : {p : ℝ × ℝ | p.2 < p.1} ∈ 𝓝 (f t, (C : ℝ) * Real.exp ((t : ℝ) / 2)) :=
    (isOpen_lt continuous_snd continuous_fst).mem_nhds hbad
  have hE := (hr.prodMk_nhds hc.continuousAt.continuousWithinAt).eventually hm
  obtain ⟨b, hb, hEb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hE
  obtain ⟨r, hr₀, hr, hr'⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).mp hb
  let q : ℚ≥0 := ⟨r, hr₀⟩
  have hr₀' : 0 ≤ (r : ℝ) := by exact_mod_cast hr₀
  have heq : (q : ℝ≥0) = Real.toNNReal (r : ℝ) := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ hr₀']
    rfl
  have hqr : (q : ℝ) = ((Real.toNNReal (r : ℝ)) : ℝ) :=
    (Real.coe_toNNReal _ hr₀').symm
  exact (hEb ⟨hr, hr'⟩).not_ge (by simpa only [heq, hqr] using h q (heq.symm ▸ ht.trans hr.le))

private theorem discountedJump_tendsto_zero_of_eventually_le_exp {f : Path}
    (hf : IsCadlag f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ t : ℝ≥0 in atTop, f t ≤ C * Real.exp ((t : ℝ) / 2)) :
    Tendsto (discountedJump f) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp hb
  have hleft (t : ℝ≥0) (ht : B < t) : Function.leftLim f t ≤ C * Real.exp ((t : ℝ) / 2) := by
    let _ : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨B, ht⟩
    have hc : Continuous (fun s : ℝ≥0 => C * Real.exp ((s : ℝ) / 2)) := by fun_prop
    apply le_of_tendsto_of_tendsto (hf.tendsto_nhdsLT_leftLim t) hc.continuousAt.continuousWithinAt
    have H : ∀ᶠ s in 𝓝[<] t, B < s := nhdsWithin_le_nhds (lt_mem_nhds ht)
    exact H.mono fun s hs => hB s hs.le
  have hmax : ∀ᶠ t : ℝ≥0 in atTop, discountedJump f t ≤ C * Real.exp (-(t : ℝ) / 2) := by
    filter_upwards [eventually_gt_atTop B] with t ht
    have hJ : negJump f t ≤ C * Real.exp ((t : ℝ) / 2) := by
      unfold negJump
      split_ifs with hs
      · exact (sub_le_self _ hs.1.le).trans (hleft t ht)
      · positivity
    calc
      _ ≤ Real.exp (-(t : ℝ)) * (C * Real.exp ((t : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hJ (Real.exp_pos _).le
      _ = _ := by rw [mul_left_comm, ← Real.exp_add]; ring_nf
  have hlim : Tendsto (fun t : ℝ≥0 => C * Real.exp (-(t : ℝ) / 2)) atTop (𝓝 0) := by
    have hco : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
    have harg : Tendsto (fun t : ℝ≥0 => -(t : ℝ) / 2) atTop atBot := by
      simpa only [div_eq_mul_inv, neg_mul, mul_neg] using
        hco.atTop_mul_const_of_neg (show (-(2⁻¹) : ℝ) < 0 by norm_num)
    simpa only [mul_zero, Function.comp_apply] using (Real.tendsto_exp_atBot.comp harg).const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun _ => by
      unfold discountedJump negJump
      split_ifs with h
      · exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h.2.le)
      · simp
  · exact hmax

theorem discountedJump_tendsto_zero_of_eveEnvelope {f : Path}
    (hf : IsCadlag f) (h : eveEnvelope f) : Tendsto (discountedJump f) atTop (𝓝 0) := by
  obtain ⟨C, hC, hB⟩ := eventually_le_exp_of_eveEnvelope hf h
  exact discountedJump_tendsto_zero_of_eventually_le_exp hf hC hB

/-- An exponential bound on the path after any finite shift gives exhaustive
Eve ranks of the original path as well. -/
theorem discountedJump_tendsto_zero_of_shift_envelope {f : Path} (hf : IsCadlag f)
    (a : ℝ≥0) (h : eveEnvelope (fun t => f (a + t))) :
    Tendsto (discountedJump f) atTop (𝓝 0) := by
  let g := DLoc.shift a ⟨f, hf⟩
  have hg : IsCadlag (fun t => f (a + t)) := by
    have H := g.2.continuous_comp (g := fun z : ℝ => z + f a) (continuous_add_const _)
    change IsCadlag (fun t => f (a + t) - f a + f a) at H
    simpa only [sub_add_cancel] using H
  obtain ⟨C, hC, hB⟩ := eventually_le_exp_of_eveEnvelope hg h
  obtain ⟨B, hB⟩ := eventually_atTop.mp hB
  apply discountedJump_tendsto_zero_of_eventually_le_exp hf hC
  filter_upwards [eventually_ge_atTop (a + B)] with t ht
  have ha : a ≤ t := (le_self_add (a := a) (b := B)).trans ht
  have hBt : B ≤ t - a := by
    apply le_of_add_le_add_left (a := a)
    rwa [add_tsub_cancel_of_le ha]
  have H := hB (t - a) hBt
  rw [add_tsub_cancel_of_le ha] at H
  exact H.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    linarith [show ((t - a : ℝ≥0) : ℝ) ≤ t from NNReal.coe_le_coe.mpr tsub_le_self])) hC)

end GrowthFragmentationMartingales.N28
