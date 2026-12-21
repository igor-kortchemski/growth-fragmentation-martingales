/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Area.Consistency
public import GrowthFragmentationMartingales.Proofs.P22.TerminalMoment
public import Mathlib.Analysis.Calculus.DerivativeTest

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations.Xi (signedJump)

namespace GrowthFragmentationMartingales.N26

open N2Shift N5 N6 N20

/-- Immediately to the left of the upper root there are strictly subcritical powers. -/
theorem exists_subcritical_power {c : Characteristics} {q a : ℝ} (h : c.IsUpperRoot q)
    (ha : a < q) : ∃ r ∈ Ioo (max 0 a) q, c.kappa r < 0 := by
  obtain ⟨hq, hfin, hz, d, hd, hder⟩ := h
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos
    (show 0 < deriv c.kappaReal q from hder.deriv.symm ▸ hd)
    (show c.kappaReal q = 0 by simp [Characteristics.kappaReal, hz])
  have hap : ∀ᶠ r in 𝓝[<] q, r ∈ Ioi (max 0 a) :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (max_lt hq ha))
  have ha' : ∀ᶠ r in 𝓝[<] q, r ∈ Iio q := self_mem_nhdsWithin
  obtain ⟨r, ⟨hrfin, hrsign⟩, hrr, hrq⟩ := (((hfin.and hsign).filter_mono nhdsWithin_le_nhds).and
    (hap.and ha')).exists
  refine ⟨r, ⟨hrr, hrq⟩, ?_⟩
  have hn : c.kappaReal r < 0 := by
    rw [sign_neg (sub_neg.mpr hrq)] at hrsign
    exact sign_eq_neg_one_iff.mp hrsign
  rw [← EReal.coe_toReal hrfin (kappa_ne_bot c r)]
  exact EReal.coe_lt_coe_iff.mpr hn

private theorem kappa_lt_zero_psi_lt_zero {c : Characteristics} {q : ℝ} (hq : c.kappa q < 0) :
    c.Psi q < 0 := by
  have he : c.Psi q ≤ c.kappa q := by
    unfold Characteristics.kappa
    exact le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)
  exact he.trans_lt hq

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The expected unit daughter weight is strictly below one at a subcritical exponent. -/
theorem lintegral_driverJumpPowerSum_lt_one (h : IsCellDriving c ξ ζ μ) {q : ℝ}
    (hq : 0 ≤ q) (hk : c.kappa q < 0) (hneg : c.levy (Iio 0) ≠ 0) :
    (∫⁻ w, driverJumpPowerSum q (ξ w []) (ζ w []) ⊤ ∂μ) < 1 := by
  have hψ := kappa_lt_zero_psi_lt_zero hk
  have hψ' : (c.Psi q).toReal < 0 := by
    rw [← EReal.coe_toReal (ne_top_of_lt hψ) (psi_ne_bot c q)] at hψ
    exact EReal.coe_lt_coe_iff.mp hψ
  have hk' : (c.kappa q).toReal < 0 := by
    rw [← EReal.coe_toReal (ne_top_of_lt hk) (kappa_ne_bot c q)] at hk
    exact EReal.coe_lt_coe_iff.mp hk
  have hm := lintegral_cell_jumpPowerSum (h.isDriver []) hq hneg (x := 1) zero_lt_one 0
  have hkfin : c.kappa q ≠ ⊤ := ne_top_of_lt (hk.trans EReal.zero_lt_top)
  rw [ite_eq_left ⟨hψ, hkfin⟩, Real.one_rpow, one_mul] at hm
  have he (w : Ω) : jumpPowerSum (cellProcess 0 1 (ξ w []) (ζ w [])) q ⊤ =
      driverJumpPowerSum q (ξ w []) (ζ w []) ⊤ := by
    rw [jumpPowerSum_top_eq_driver ((h.isDriver []).cadlag w) zero_lt_one, Real.one_rpow,
      ENNReal.ofReal_one, one_mul]
  rw [lintegral_congr he] at hm
  rw [hm, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  exact sub_lt_self _ (div_pos_of_neg_of_neg hk' hψ')

private theorem tsum_daughterWeight_eq_driver {α p q : ℝ} (hp : 0 ≤ p) (d : KilledDriver)
    (hfin : jumpPowerSum (motherPath α 1 d) p ⊤ ≠ ⊤) :
    (∑' j, daughterBirthWeight α q 1 d j) = driverJumpPowerSum q d.1.1 d.2 ⊤ := by
  classical
  let X := motherPath α 1 d
  calc
    _ = ∑' j : ℕ, if negJumpTime X j ≠ ⊤ then birthWeight q (negJumpSize X j) else 0 := by
      apply tsum_congr
      intro j
      change birthWeight q (negJumpSize X j) = _
      by_cases hj : negJumpTime X j = ⊤
      · rw [ite_eq_right (not_not_intro hj)]
        have hnone : ¬ ∃ s, IsRankedNegJump X j s :=
          fun ⟨s, hs⟩ => ENNReal.coe_ne_top ((negJumpTime_of_rank hs).symm.trans hj)
        simp [negJumpSize, hnone, birthWeight]
      · simp [hj]
    _ = _ := by
      change (∑' j : ℕ, if negJumpTime (cellProcess α 1 d.1.1 d.2) j ≠ ⊤ then
        birthWeight q (negJumpSize (cellProcess α 1 d.1.1 d.2) j) else 0) = _
      rw [N13.tsum_daughters_eq_driver d.1.2 zero_lt_one hp hfin (fun _ z => birthWeight q z),
        driverJumpPowerSum]
      apply tsum_congr
      intro s
      by_cases hs : (s.1 : ℝ≥0∞) < d.2
      · by_cases hj : signedJump d.1.1 s.1 < 0
        · have hz := one_sub_exp_pos hj
          simp only [hs, hj, and_self, le_top, ite_true, one_mul, negativeMarkPower]
          rw [birthWeight, ite_eq_left (mul_pos (Real.exp_pos _) hz),
            Real.mul_rpow (Real.exp_pos _).le hz.le, ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
            ← Real.exp_mul, mul_comm _ q]
        · simp [hs, hj, negativeMarkPower]
      · simp [hs]

/-- Ranked daughters can be tested at any power when a reference root makes every jump rankable. -/
theorem ae_tsum_daughterWeight_eq_driver (h : IsCellDriving c ξ ζ μ) {p : ℝ} (hp : c.IsRoot p)
    (hneg : c.levy (Iio 0) ≠ 0) (α q : ℝ) :
    ∀ᵐ w ∂μ, (∑' j, daughterBirthWeight α q 1 (drivingArray h w []) j) =
      driverJumpPowerSum q (ξ w []) (ζ w []) ⊤ := by
  filter_upwards [ae_cell_jumpPowerSum_ne_top h hp hneg α 1] with w hw
  exact tsum_daughterWeight_eq_driver hp.1 _ (hw [])

/-- A sum of daughter weights tested against identically distributed independent subtrees has
expectation equal to the product of the daughter weight mean and the subtree test mean. -/
theorem lintegral_daughter_weighted_sum (h : IsCellDriving c ξ ζ μ)
    (a : ℕ → KilledDriver → ℝ≥0∞) (ha : ∀ j, Measurable (a j))
    (F : DrivingArray → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w, ∑' j, a j (drivingArray h w []) * F (fun u => drivingArray h w (u ++ [j])) ∂μ) =
      (∫⁻ w, ∑' j, a j (drivingArray h w []) ∂μ) * ∫⁻ w, F (drivingArray h w) ∂μ := by
  have := (h.isDriver []).isProbabilityMeasure
  let D := drivingArray h
  let R := μ.map (fun w => D w [])
  let ν := μ.map D
  let N := Measure.infinitePi (fun _ : ℕ => ν)
  have hD := measurable_drivingArray h
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).mpr inferInstance
  have hR : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff (hD.eval (a := [])).aemeasurable).mpr inferInstance
  let f (z : KilledDriver × (ℕ → DrivingArray)) := ∑' j, a j z.1 * F (z.2 j)
  have hf : Measurable f := Measurable.tsum fun j =>
    ((ha j).comp measurable_fst).mul (hF.comp ((measurable_pi_apply j).comp measurable_snd))
  have hg : Measurable (fun w => (D w [], fun j u => D w (u ++ [j]))) :=
    hD.eval.prodMk (Measurable.of_eval fun j => Measurable.of_eval fun u => hD.eval (a := u ++ [j]))
  calc
    _ = ∫⁻ z, f z ∂R.prod N := by
      rw [← map_root_daughterArrays h]
      exact (lintegral_map hf hg).symm
    _ = (∫⁻ d, ∑' j, a j d ∂R) * ∫⁻ U, F U ∂ν := by
      rw [lintegral_prod _ hf.aemeasurable, ← lintegral_mul_const _ (Measurable.tsum ha)]
      refine lintegral_congr fun d => ?_
      change (∫⁻ z, ∑' j, a j d * F (z j) ∂N) = _
      have he (j : ℕ) : (∫⁻ z, a j d * F (z j) ∂N) = a j d * ∫⁻ U, F U ∂ν := by
        have hmap : (∫⁻ z, F (z j) ∂N) = ∫⁻ U, F U ∂ν := by
          calc
            _ = ∫⁻ U, F U ∂N.map (fun z => z j) := (lintegral_map hF (measurable_pi_apply j)).symm
            _ = _ := by rw [Measure.infinitePi_map_eval]
        exact (lintegral_const_mul _ (hF.comp (measurable_pi_apply j))).trans (congrArg (a j d * ·) hmap)
      calc
        _ = ∑' j, ∫⁻ z, a j d * F (z j) ∂N :=
          lintegral_tsum (f := fun j (z : ℕ → DrivingArray) => a j d * F (z j)) (fun j =>
            (measurable_const.mul (hF.comp (measurable_pi_apply j))).aemeasurable)
        _ = ∑' j, a j d * ∫⁻ U, F U ∂ν := tsum_congr he
        _ = _ := ENNReal.tsum_mul_right
    _ = _ := by rw [lintegral_map (Measurable.tsum ha) (hD.eval (a := [])), lintegral_map hF hD]

/-- Expectations of birth weights are geometric in the generation, with the expected unit
reproduction weight as the ratio. -/
theorem lintegral_generationBirthMass_power (h : IsCellDriving c ξ ζ μ) {p : ℝ} (hp : c.IsRoot p)
    (hneg : c.levy (Iio 0) ≠ 0) (α q : ℝ) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (∫⁻ w, generationBirthMass α x q (drivingArray h w) n ∂μ) =
      birthWeight q x * (∫⁻ w, driverJumpPowerSum q (ξ w []) (ζ w []) ⊤ ∂μ) ^ n := by
  have := (h.isDriver []).isProbabilityMeasure
  have hunit (n : ℕ) : (∫⁻ w, generationBirthMass α 1 q (drivingArray h w) n ∂μ) =
      (∫⁻ w, driverJumpPowerSum q (ξ w []) (ζ w []) ⊤ ∂μ) ^ n := by
    induction n with
    | zero => simp [birthWeight]
    | succ n ih =>
      let a (j : ℕ) (d : KilledDriver) := daughterBirthWeight α q 1 d j
      let F (d : DrivingArray) := generationBirthMass α 1 q d n
      have ha (j : ℕ) : Measurable (a j) := (measurable_daughterBirthWeight α q).comp
        (measurable_const.prodMk (measurable_id.prodMk measurable_const))
      have hF : Measurable F := measurable_generationBirthMass (x := fun _ => 1)
        measurable_const measurable_id α q n
      calc
        _ = ∫⁻ w, ∑' j, a j (drivingArray h w []) * F (fun u => drivingArray h w (u ++ [j])) ∂μ := by
          apply lintegral_congr
          intro w
          rw [generationBirthMass_succ]
          apply tsum_congr
          intro j
          have hz : 0 ≤ negJumpSize (motherPath α 1 (drivingArray h w [])) j := by
            rcases negJumpSize_eq_zero_or_pos (motherPath α 1 (drivingArray h w [])) j with h₀ | hpos
            · simp [h₀]
            · exact hpos.le
          rw [generationBirthMass_eq_mul α q hz]
          rfl
        _ = _ := by
          rw [lintegral_daughter_weighted_sum h a ha F hF,
            lintegral_congr_ae (ae_tsum_daughterWeight_eq_driver h hp hneg α q)]
          change _ * (∫⁻ w, generationBirthMass α 1 q (drivingArray h w) n ∂μ) = _
          rw [ih, pow_succ']
  simp_rw [generationBirthMass_eq_mul α q hx]
  have hm : Measurable (fun w => generationBirthMass α 1 q (drivingArray h w) n) :=
    measurable_generationBirthMass measurable_const (measurable_drivingArray h) α q n
  rw [lintegral_const_mul _ hm, hunit]

end GrowthFragmentationMartingales.N26
