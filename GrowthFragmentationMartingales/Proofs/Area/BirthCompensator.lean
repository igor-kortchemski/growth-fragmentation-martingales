/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Area.CutOccupation
public import GrowthFragmentationMartingales.Proofs.P41.BirthMass
public import GrowthFragmentationMartingales.Proofs.T33.BirthRank

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.Probability
open PlanarMapsGrowthFragmentations.Xi (jumpTimes signedJump)
open PlanarMapsGrowthFragmentations.CellMeasurable (measurable_clock)

namespace GrowthFragmentationMartingales.N26

open N5 N6 N13 N20

/-- The birth weight delivered by a mother before or at the observation time. -/
@[expose] noncomputable def cellCutBirthWeight (α q x : ℝ) (t : ℝ≥0) (d : KilledDriver) : ℝ≥0∞ :=
  ∑' j : ℕ, if negJumpTime (motherPath α x d) j ≤ (t : ℝ≥0∞) then
    birthWeight q (negJumpSize (motherPath α x d) j) else 0

theorem measurable_cellCutBirthWeight {E : Type*} [MeasurableSpace E]
    {x : E → ℝ} {t : E → ℝ≥0} {d : E → KilledDriver}
    (hx : Measurable x) (ht : Measurable t) (hd : Measurable d) (α q : ℝ) :
    Measurable fun e => cellCutBirthWeight α q (x e) (t e) (d e) := by
  apply Measurable.tsum
  intro j
  obtain ⟨hb, hz⟩ := measurable_ranked_cellProcess hx hd.fst hd.snd α j
  exact ((measurable_birthWeight q).comp hz).ite
    (measurableSet_le hb (measurable_coe_nnreal_ennreal.comp ht)) measurable_const

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

private theorem lintegral_liveTest (h : IsDriver c ξ ζ μ) (s : ℝ≥0)
    {G : Path → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ w, if (s : ℝ≥0∞) < ζ w then G (ξ w) else 0 ∂μ) =
      ENNReal.ofReal (Real.exp (-(c.killing * s))) * ∫⁻ w, G (ξ w) ∂μ := by
  let L (w : Ω) : ℝ≥0∞ := if (s : ℝ≥0∞) < ζ w then 1 else 0
  have hL : Measurable L := measurable_const.ite
    (measurableSet_lt measurable_const h.measurable_lifetime) measurable_const
  have hξ : Measurable ξ := Measurable.of_eval h.measurable
  have hi : IndepFun L (fun w => G (ξ w)) μ := h.indepFun_lifetime.comp
    (measurable_const.ite measurableSet_Ioi measurable_const) hG
  have he : (∫⁻ w, L w ∂μ) = ENNReal.ofReal (Real.exp (-(c.killing * s))) := by
    rw [show L = {w | (s : ℝ≥0∞) < ζ w}.indicator 1 from by
          funext w
          by_cases hw : (s : ℝ≥0∞) < ζ w <;> simp [L, Set.indicator, hw],
        lintegral_indicator_one (measurableSet_lt measurable_const h.measurable_lifetime)]
    exact h.lifetime_gt s
  calc
    _ = ∫⁻ w, L w * G (ξ w) ∂μ := by
      apply lintegral_congr
      intro w
      by_cases hw : (s : ℝ≥0∞) < ζ w <;> simp [L, hw]
    _ = _ := by
      exact (lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hL.aemeasurable
        (hG.comp hξ).aemeasurable hi).trans (congrArg (· * _) he)

private theorem measurable_eventTime_pair (α x : ℝ) :
    Measurable (fun p : ℝ≥0 × DLoc => eventTime α x p.2.1 p.1) :=
  ((measurable_clock (fun f : DLoc => f.2) DLoc.measurable_eval (-α)).comp
      measurable_swap).ennreal_toNNReal.div_const _

/-- The expected stopped birth weight of a mother is its expected live occupation,
multiplied by the negative jump moment of the Lévy measure. -/
theorem lintegral_cellCutBirthWeight_eq_occupation (h : IsDriver c ξ ζ μ)
    {α q x : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x) (t : ℝ≥0) :
    (∫⁻ w, cellCutBirthWeight α q x t (N4.driverPath h w, ζ w) ∂μ) =
      N2Shift.negativeMoment c q *
        ∫⁻ w, (∫⁻ s in Icc (0 : ℝ) (t : ℝ),
          alivePow (cellProcess α x (ξ w) (ζ w)) (q + α) s.toNNReal) ∂μ := by
  have := h.isProbabilityMeasure
  let : SigmaFinite lebNN := BGW.StableTrees.sigmaFinite_lebNN
  obtain ⟨B, hB, heB⟩ := exists_measurable_eventTime_history α x
  let H (p : (ℝ≥0 × Path) × ℝ) : ℝ≥0∞ := if B p.1 ≤ t then 1 else 0
  have hH : Measurable H := measurable_const.ite
    (measurableSet_le (hB.comp measurable_fst) measurable_const) measurable_const
  have hD (w : Ω) (s : ℝ≥0) : B (s, N4.preJumpPath (ξ w) s) =
      eventTime α x (ξ w) s := heB (N4.driverPath h w) s
  have hfin : ∀ᵐ w ∂μ, jumpPowerSum (cellProcess α x (ξ w) (ζ w)) q ⊤ ≠ ⊤ := by
    have hm := (measurable_driverJumpPowerSum q ⊤).comp
      (h.measurable_lifetime.prodMk (N4.measurable_driverPath h))
    have hf : (∫⁻ w, driverJumpPowerSum q (ξ w) (ζ w) ⊤ ∂μ) ≠ ⊤ := by
      rw [lintegral_driverJumpPowerSum_top h hq hneg]
      exact ENNReal.one_ne_top
    filter_upwards [ae_lt_top hm hf] with w hw
    rw [jumpPowerSum_top_eq_driver (h.cadlag w) hx]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw.ne
  let J (s : ℝ≥0) (w : Ω) :=
    if eventTime α x (ξ w) s ≤ t then ENNReal.ofReal (Real.exp (q * ξ w s)) else 0
  let K (s : ℝ≥0) (w : Ω) := if (s : ℝ≥0∞) < ζ w then J s w else 0
  have hK : Measurable (Function.uncurry K) := by
    have hy := measurable_fst.prodMk ((N4.measurable_driverPath h).comp
      (measurable_snd : Measurable (Prod.snd : ℝ≥0 × Ω → Ω)))
    have hval := DLoc.measurable_eval₂.comp (hy.snd.prodMk hy.fst)
    exact (((measurable_const.mul hval).exp.ennreal_ofReal).ite
      (measurableSet_le ((measurable_eventTime_pair α x).comp hy) measurable_const)
      measurable_const).ite
      (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_fst)
        (h.measurable_lifetime.comp measurable_snd)) measurable_const
  have hJ (s : ℝ≥0) : Measurable (J s) := by
    refine ((measurable_const.mul (h.measurable s)).exp.ennreal_ofReal).ite ?_ measurable_const
    exact measurableSet_le ((measurable_eventTime_pair α x).comp
      (measurable_const.prodMk (N4.measurable_driverPath h))) measurable_const
  have hkill (s : ℝ≥0) :
      (∫⁻ w, K s w ∂μ) =
        ENNReal.ofReal (Real.exp (-(c.killing * s))) * ∫⁻ w, J s w ∂μ := by
    let G (y : Path) :=
      if B (s, N4.preJumpPath y s) ≤ t then ENNReal.ofReal (Real.exp (q * y s)) else 0
    have hp : Measurable (fun y : Path => N4.preJumpPath y s) := by
      apply Measurable.of_eval
      intro r
      change Measurable (fun y : Path => if r < s then y r else 0)
      by_cases hr : r < s
      · simpa only [hr, ite_true] using (measurable_pi_apply (X := fun _ => ℝ) r)
      · simp only [hr, ite_false, measurable_const]
    have hg : Measurable G := ((measurable_const.mul (measurable_pi_apply s)).exp.ennreal_ofReal).ite
      (measurableSet_le (hB.comp (measurable_const.prodMk hp)) measurable_const)
      measurable_const
    have he (w : Ω) : G (ξ w) = J s w := by simp [G, J, hD]
    simpa only [he, K] using lintegral_liveTest h s hg
  let M := N2Shift.negativeMoment c q
  let a := ENNReal.ofReal (x ^ q)
  calc
    _ = a * (∫⁻ w, ∑' s : jumpTimes (ξ w),
          if (s.1 : ℝ≥0∞) < ζ w ∧ signedJump (ξ w) s.1 < 0 then
            ENNReal.ofReal ((Real.exp (Function.leftLim (ξ w) s.1) *
              (1 - Real.exp (signedJump (ξ w) s.1))) ^ q) *
              H ((s.1, N4.preJumpPath (ξ w) s.1), N2Shift.jumpMap (signedJump (ξ w) s.1))
          else 0 ∂μ) := by
      have hb : (fun w => cellCutBirthWeight α q x t (N4.driverPath h w, ζ w)) =ᵐ[μ]
          fun w => a * ∑' s : jumpTimes (ξ w),
            if (s.1 : ℝ≥0∞) < ζ w ∧ signedJump (ξ w) s.1 < 0 then
              ENNReal.ofReal ((Real.exp (Function.leftLim (ξ w) s.1) *
                (1 - Real.exp (signedJump (ξ w) s.1))) ^ q) *
                H ((s.1, N4.preJumpPath (ξ w) s.1), N2Shift.jumpMap (signedJump (ξ w) s.1))
            else 0 := by
        filter_upwards [hfin] with w hw
        let f := cellProcess α x (ξ w) (ζ w)
        let F (s : ℝ≥0) (z : ℝ) := if s ≤ t then birthWeight q z else 0
        have htest (j : ℕ) :
            (if negJumpTime f j ≤ (t : ℝ≥0∞) then birthWeight q (negJumpSize f j) else 0) =
              if negJumpTime f j ≠ ⊤ then F (negJumpTime f j).toNNReal (negJumpSize f j)
              else 0 := by
          by_cases hj : negJumpTime f j = ⊤
          · simp [hj, ENNReal.coe_ne_top]
          · rw [ite_eq_left hj]
            have hle : (negJumpTime f j).toNNReal ≤ t ↔ negJumpTime f j ≤ (t : ℝ≥0∞) := by
              rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hj]
            simp only [F, hle]
        unfold cellCutBirthWeight
        change (∑' j, if negJumpTime f j ≤ (t : ℝ≥0∞) then
          birthWeight q (negJumpSize f j) else 0) = _
        simp_rw [htest]
        rw [tsum_daughters_eq_driver (h.cadlag w) hx hq.1 hw F, ← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro s
        split_ifs with hs
        · have hz := mul_pos (Real.exp_pos (Function.leftLim (ξ w) s.1))
            (N2Shift.one_sub_exp_pos hs.2)
          by_cases ht : eventTime α x (ξ w) s.1 ≤ t
          · simp only [F, H, hD, ht, ite_true, mul_one, birthWeight]
            rw [mul_assoc, ite_eq_left (mul_pos hx hz)]
            dsimp only [a]
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _), ← Real.mul_rpow hx.le hz.le]
          · simp [F, H, hD, ht]
        · simp
      rw [lintegral_congr_ae hb]
      -- The scalar can be pulled out using the measurable physical birth weight.
      have ha₀ : a ≠ 0 := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx _ ) |>.ne'
      have ha₁ : a ≠ ⊤ := ENNReal.ofReal_ne_top
      let S (w : Ω) := ∑' s : jumpTimes (ξ w),
        if (s.1 : ℝ≥0∞) < ζ w ∧ signedJump (ξ w) s.1 < 0 then
          ENNReal.ofReal ((Real.exp (Function.leftLim (ξ w) s.1) *
            (1 - Real.exp (signedJump (ξ w) s.1))) ^ q) *
            H ((s.1, N4.preJumpPath (ξ w) s.1), N2Shift.jumpMap (signedJump (ξ w) s.1))
        else 0
      have hm : AEMeasurable S μ := by
        have hB' := measurable_cellCutBirthWeight (x := fun (_ : Ω) => x) (t := fun _ => t)
          measurable_const measurable_const ((N4.measurable_driverPath h).prodMk h.measurable_lifetime) α q
        refine (hB'.const_mul a⁻¹).aemeasurable.congr ?_
        filter_upwards [hb] with w hw
        rw [hw, ← mul_assoc, ENNReal.inv_mul_cancel ha₀ ha₁, one_mul]
      exact lintegral_const_mul'' a hm
    _ = a * (∫⁻ s in Ioi (0 : ℝ≥0), (∫⁻ w, K s w ∂μ) * M ∂lebNN) := by
      rw [lintegral_birthBiased_jumpHistory h q hH]
      congr 1
      apply lintegral_congr
      intro s
      have hh (w : Ω) : (∫⁻ z, H ((s, N4.preJumpPath (ξ w) s), z)
          ∂daughterLevy c q) = if eventTime α x (ξ w) s ≤ t then M else 0 := by
        by_cases ht : eventTime α x (ξ w) s ≤ t
        · simpa [H, hD, ht, M, daughterLevy_univ] using
            (show c.daughterIntegral q = N2Shift.negativeMoment c q from rfl)
        · simp [H, hD, ht]
      simp_rw [hh]
      have hJM (w : Ω) : ENNReal.ofReal (Real.exp (q * ξ w s)) *
          (if eventTime α x (ξ w) s ≤ t then M else 0) = J s w * M := by
        by_cases ht : eventTime α x (ξ w) s ≤ t <;> simp [J, ht]
      simp_rw [hJM]
      rw [lintegral_mul_const _ (hJ s), hkill s, mul_assoc]
    _ = _ := by
      have hKm : Measurable (fun s => ∫⁻ w, K s w ∂μ) := hK.lintegral_prod_right'
      have hs : (∫⁻ s in Ioi (0 : ℝ≥0), (∫⁻ w, K s w ∂μ) ∂lebNN) =
          ∫⁻ w, (∫⁻ s in Ioi (0 : ℝ≥0), K s w ∂lebNN) ∂μ :=
        lintegral_lintegral_swap hK.aemeasurable
      rw [lintegral_mul_const _ hKm, hs]
      simp_rw [lintegral_cutOccupation_path (h.cadlag _) hx]
      change a * ((∫⁻ w, (∫⁻ s in Ioi (0 : ℝ≥0), K s w ∂lebNN) ∂μ) * M) =
        M * ∫⁻ w, a * (∫⁻ s in Ioi (0 : ℝ≥0), if (s : ℝ≥0∞) < ζ w ∧
          eventTime α x (ξ w) s ≤ t then ENNReal.ofReal (Real.exp (q * ξ w s)) else 0 ∂lebNN) ∂μ
      have hKm' : Measurable (fun w => ∫⁻ s in Ioi (0 : ℝ≥0), K s w ∂lebNN) :=
        (hK.comp measurable_swap).lintegral_prod_right'
      have he (w : Ω) : (∫⁻ s in Ioi (0 : ℝ≥0), if (s : ℝ≥0∞) < ζ w ∧
          eventTime α x (ξ w) s ≤ t then ENNReal.ofReal (Real.exp (q * ξ w s)) else 0 ∂lebNN) =
          ∫⁻ s in Ioi (0 : ℝ≥0), K s w ∂lebNN := by simp only [K, J, ite_and]
      simp_rw [he]
      rw [lintegral_const_mul _ hKm']
      ac_rfl

end GrowthFragmentationMartingales.N26
