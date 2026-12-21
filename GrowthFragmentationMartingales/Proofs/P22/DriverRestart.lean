/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P22.JumpMoments
public import BGW.ContinuumTrees.ExcursionCarrier

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod
open PlanarMapsGrowthFragmentations.Xi (jumpTimes signedJump)

namespace GrowthFragmentationMartingales.N5

/-- The contribution of a driver's jumps strictly after the cut time `a`. -/
noncomputable def driverJumpTail (q : ℝ) (y : Path) (ζ : ℝ≥0∞) (a : ℝ≥0) : ℝ≥0∞ :=
  ∑' s : jumpTimes y, if (s.1 : ℝ≥0∞) < ζ ∧ a < s.1 then
    ENNReal.ofReal (Real.exp (q * Function.leftLim y s.1)) *
      negativeMarkPower q (signedJump y s.1) else 0

theorem driverJumpPowerSum_split (q : ℝ) (y : Path) (ζ : ℝ≥0∞) (a : ℝ≥0) :
    driverJumpPowerSum q y ζ ⊤ = driverJumpPowerSum q y ζ a + driverJumpTail q y ζ a := by
  simp only [driverJumpPowerSum, driverJumpTail, ← ENNReal.tsum_add]
  apply tsum_congr
  intro s
  by_cases hs : (s.1 : ℝ≥0∞) < ζ
  · rcases le_or_gt s.1 a with h | h
    · simp [hs, h, not_lt_of_ge h]
    · simp [hs, h, not_le_of_gt h]
  · simp [hs]

/-- At deterministic cuts, shift the driver, translate killing and factor out the mass. -/
theorem driverJumpTail_shift (q : ℝ) (f : DLoc) (ζ : ℝ≥0∞) (a : ℝ≥0) :
    driverJumpTail q f.1 ζ a =
      ENNReal.ofReal (Real.exp (q * f.1 a)) *
        driverJumpPowerSum q (DLoc.shift a f).1 (ζ - (a : ℝ≥0∞)) ⊤ := by
  classical
  let S : Set (jumpTimes f.1) := {s | a < s.1}
  let T := jumpTimes (DLoc.shift a f).1
  let g (s : T) : S := ⟨⟨a + s.1, s.2.1.trans_le le_add_self,
    N4.signedJump_shift f a s.2.1 ▸ s.2.2⟩, lt_add_of_pos_right _ s.2.1⟩
  have hg : Function.Bijective g := by
    constructor
    · intro s t h
      apply Subtype.ext
      exact add_left_cancel (congrArg (fun p : S => p.1.1) h)
    · intro s
      have hs : a < s.1.1 := s.2
      let u := s.1.1 - a
      have hu : 0 < u := tsub_pos_of_lt hs
      have hau : a + u = s.1.1 := add_tsub_cancel_of_le hs.le
      have hj : signedJump (DLoc.shift a f).1 u ≠ 0 := by
        rw [N4.signedJump_shift f a hu, hau]
        exact s.1.2.2
      exact ⟨⟨u, hu, hj⟩, Subtype.ext (Subtype.ext hau)⟩
  let e := Equiv.ofBijective g hg
  let W (s : jumpTimes f.1) := if (s.1 : ℝ≥0∞) < ζ then
    ENNReal.ofReal (Real.exp (q * Function.leftLim f.1 s.1)) *
      negativeMarkPower q (signedJump f.1 s.1) else 0
  have hL : driverJumpTail q f.1 ζ a = ∑' s : S, W s.1 := by
    rw [tsum_subtype S W, driverJumpTail]
    apply tsum_congr
    intro s
    by_cases h : s ∈ S <;> simp [W, S] at h ⊢
    · simp [h]
    · simp [h]
  rw [hL, ← e.tsum_eq, driverJumpPowerSum, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro s
  have hs : 0 < s.1 := s.2.1
  have hl := BGW.StableTrees.leftLim_add_time_of_eq f.2 (DLoc.shift a f).2 hs
    (c := f.1 a) (by intro u; change _ = _ + (_ - _); ring)
  have he : (s.1 : ℝ≥0∞) < ζ - (a : ℝ≥0∞) ↔ ((a + s.1 : ℝ≥0) : ℝ≥0∞) < ζ := by
    rw [(ENNReal.addLECancellable_iff_ne_top.mpr (ENNReal.coe_ne_top (r := a))).lt_tsub_iff_left, ENNReal.coe_add]
  change W (g s).1 = _
  simp only [W, g, hl, ← N4.signedJump_shift f a hs, he, le_top, and_true]
  split_ifs
  · rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  · simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
  {c : Characteristics}

theorem measurable_driverJumpTail (hξ : IsDriver c ξ ζ μ) (q : ℝ) (a : ℝ≥0) :
    Measurable (fun w => driverJumpTail q (ξ w) (ζ w) a) := by
  have hshift : Measurable (fun w => DLoc.shift a (N4.driverPath hξ w)) :=
    DLoc.measurable_shift.comp (measurable_const.prodMk (N4.measurable_driverPath hξ))
  change Measurable (fun w => driverJumpTail q (N4.driverPath hξ w).1 (ζ w) a)
  simp_rw [driverJumpTail_shift]
  exact ((measurable_const.mul (hξ.measurable a)).exp.ennreal_ofReal).mul
    ((measurable_driverJumpPowerSum q ⊤).comp
      ((hξ.measurable_lifetime.sub measurable_const).prodMk hshift))

theorem lintegral_driverJumpTail (hξ : IsDriver c ξ ζ μ) {q : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Iio 0) ≠ 0) (a : ℝ≥0) :
    (∫⁻ w, driverJumpTail q (ξ w) (ζ w) a ∂μ) =
      ENNReal.ofReal (Real.exp (a * (c.Psi q).toReal)) := by
  let A := ∫⁻ w, driverJumpPowerSum q (ξ w) (ζ w) a ∂μ
  let B := ∫⁻ w, driverJumpTail q (ξ w) (ζ w) a ∂μ
  let C := ENNReal.ofReal (Real.exp (a * (c.Psi q).toReal))
  have hJ : Measurable (fun w => driverJumpPowerSum q (ξ w) (ζ w) a) :=
    (measurable_driverJumpPowerSum q a).comp
      (hξ.measurable_lifetime.prodMk (N4.measurable_driverPath hξ))
  have hAB : A + B = 1 := by
    rw [← lintegral_add_left hJ]
    simp_rw [← driverJumpPowerSum_split]
    exact lintegral_driverJumpPowerSum_top hξ hq hneg
  have hv : Measurable (fun w => if (a : ℝ≥0∞) < ζ w then
      ENNReal.ofReal (Real.exp (q * ξ w a)) else 0) :=
    ((measurable_const.mul (hξ.measurable a)).exp.ennreal_ofReal).ite
      (measurableSet_lt measurable_const hξ.measurable_lifetime) measurable_const
  have hCA : C + A = 1 := by
    have hh := lintegral_driver_mass_add_jumps hξ hq a
    rw [lintegral_add_left hv, lintegral_killed_exp hξ hq.1 (root_negativeMoment hq).1] at hh
    exact hh
  have hA : A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hAB ▸ le_self_add)
  exact (ENNReal.eq_sub_of_add_eq hA (by simpa only [add_comm] using hAB)).trans
    (ENNReal.eq_sub_of_add_eq hA hCA).symm

private theorem indepFun_pair_right {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [IsProbabilityMeasure μ]
    {P : Ω → A} {S : Ω → B} {L : Ω → C} (hP : Measurable P) (hS : Measurable S)
    (hL : Measurable L) (hPS : IndepFun P S μ) (hLPS : IndepFun L (fun w => (P w, S w)) μ) :
    IndepFun P (fun w => (L w, S w)) μ := by
  have hLS : IndepFun L S μ := hLPS.comp measurable_id measurable_snd
  apply (indepFun_iff_map_prod_eq_prod_map_map hP.aemeasurable (hL.prodMk hS).aemeasurable).mpr
  rw [hLS.map_prod_eq_prod_map_map hL.aemeasurable hS.aemeasurable]
  apply Measure.ext_prod₃
  intro U V W hU hV hW
  rw [Measure.prod_prod, Measure.prod_prod,
    Measure.map_apply (hP.prodMk (hL.prodMk hS)) (hU.prod (hV.prod hW))]
  have he : (fun w => (P w, L w, S w)) ⁻¹' (U ×ˢ V ×ˢ W) =
      (fun w => (L w, P w, S w)) ⁻¹' (V ×ˢ U ×ˢ W) := by
    ext w
    simp only [mem_preimage, mem_prod]
    tauto
  rw [he, ← Measure.map_apply (hL.prodMk (hP.prodMk hS)) (hV.prod (hU.prod hW)),
    hLPS.map_prod_eq_prod_map_map hL.aemeasurable (hP.prodMk hS).aemeasurable,
    hPS.map_prod_eq_prod_map_map hP.aemeasurable hS.aemeasurable,
    Measure.prod_prod, Measure.prod_prod]
  ac_rfl

private theorem lintegral_mul_indepFun {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [IsProbabilityMeasure μ] {P : Ω → A} {S : Ω → B} (hP : Measurable P) (hS : Measurable S)
    (hind : IndepFun P S μ) {F : A → ℝ≥0∞} {G : B → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ w, F (P w) * G (S w) ∂μ) = (∫⁻ w, F (P w) ∂μ) * ∫⁻ w, G (S w) ∂μ := by
  have hFG : Measurable (fun p : A × B => F p.1 * G p.2) :=
    (hF.comp measurable_fst).mul (hG.comp measurable_snd)
  calc
    _ = ∫⁻ p, F p.1 * G p.2 ∂μ.map (fun w => (P w, S w)) := (lintegral_map hFG (hP.prodMk hS)).symm
    _ = _ := by
      rw [hind.map_prod_eq_prod_map_map hP.aemeasurable hS.aemeasurable,
        lintegral_prod_mul hF.aemeasurable hG.aemeasurable, lintegral_map hF hP, lintegral_map hG hS]

/-- The path kept constant after a deterministic time. -/
noncomputable def driverPrefix (a : ℝ≥0) (f : DLoc) : DLoc := BGW.StableTrees.stopLoc a f

theorem measurable_driverPrefix (a : ℝ≥0) : Measurable (driverPrefix a) := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap (driverPrefix a)
    (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  intro t
  rw [MeasurableSpace.comap_comp]
  exact (DLoc.measurable_eval (min t a)).comap_le

/-- At deterministic driver times, the future jump sum and the live mass have the same
integral against any nonnegative measurable test of the driver's past. -/
theorem lintegral_driverJumpTail_mul_past (hξ : IsDriver c ξ ζ μ) {q : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Iio 0) ≠ 0) (a : ℝ≥0)
    {K : DLoc → ℝ≥0∞} (hK : Measurable K) :
    (∫⁻ w, K (driverPrefix a (N4.driverPath hξ w)) * driverJumpTail q (ξ w) (ζ w) a ∂μ) =
      ∫⁻ w, K (driverPrefix a (N4.driverPath hξ w)) * (if (a : ℝ≥0∞) < ζ w then
        ENNReal.ofReal (Real.exp (q * ξ w a)) else 0) ∂μ := by
  let := hξ.isProbabilityMeasure
  let P (w : Ω) := driverPrefix a (N4.driverPath hξ w)
  let S (w : Ω) := DLoc.shift a (N4.driverPath hξ w)
  let L (w : Ω) := ζ w
  have hP : Measurable P := (measurable_driverPrefix a).comp (N4.measurable_driverPath hξ)
  have hS : Measurable S :=
    DLoc.measurable_shift.comp (measurable_const.prodMk (N4.measurable_driverPath hξ))
  have hL : Measurable L := hξ.measurable_lifetime
  have hLPS : IndepFun L (fun w => (P w, S w)) μ := by
    have hm : Measurable (fun f : DLoc => (driverPrefix a f, DLoc.shift a f)) :=
      (measurable_driverPrefix a).prodMk
        (DLoc.measurable_shift.comp (measurable_const.prodMk measurable_id))
    have hind : IndepFun L (N4.driverPath hξ) μ := by
      apply indep_of_indep_of_le hξ.indepFun_lifetime le_rfl
      change MeasurableSpace.comap (N4.driverPath hξ)
        (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤
          MeasurableSpace.comap ξ inferInstance
      rw [MeasurableSpace.comap_iSup, iSup_le_iff]
      intro t
      rw [MeasurableSpace.comap_comp]
      change MeasurableSpace.comap ((fun f : Path => f t) ∘ ξ) inferInstance ≤
        MeasurableSpace.comap ξ inferInstance
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (show Measurable (fun f : Path => f t) from
        measurable_pi_apply t).comap_le
    exact hind.comp measurable_id hm
  have hPS : IndepFun P S μ := by
    apply indep_of_indep_of_le (N4.indepFun_process_shift hξ a)
    · let V (w : Ω) (s : Iic a) := ξ w s.1
      change MeasurableSpace.comap P (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤
        MeasurableSpace.comap V inferInstance
      rw [MeasurableSpace.comap_iSup, iSup_le_iff]
      intro t
      rw [MeasurableSpace.comap_comp]
      let r : Iic a := ⟨min t a, min_le_right _ _⟩
      change MeasurableSpace.comap ((fun f : Iic a → ℝ => f r) ∘ V) inferInstance ≤
        MeasurableSpace.comap V inferInstance
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply r).comap_le
    change MeasurableSpace.comap S (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤
      MeasurableSpace.comap (fun (w : Ω) (u : ℝ≥0) => ξ w (a + u) - ξ w a) inferInstance
    rw [MeasurableSpace.comap_iSup, iSup_le_iff]
    intro t
    rw [MeasurableSpace.comap_comp]
    let V (w : Ω) (u : ℝ≥0) := ξ w (a + u) - ξ w a
    change MeasurableSpace.comap ((fun f : Path => f t) ∘ V) inferInstance ≤
      MeasurableSpace.comap V inferInstance
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (show Measurable (fun f : Path => f t) from
      measurable_pi_apply t).comap_le
  have hind := indepFun_pair_right hP hS hL hPS hLPS
  let E (p : DLoc) := ENNReal.ofReal (Real.exp (q * p.1 a))
  let G (p : ℝ≥0∞ × DLoc) := driverJumpPowerSum q p.2.1 (p.1 - (a : ℝ≥0∞)) ⊤
  let I (l : ℝ≥0∞) : ℝ≥0∞ := (Ioi (a : ℝ≥0∞)).indicator 1 l
  have hE : Measurable E :=
    (measurable_const.mul (DLoc.measurable_eval a)).exp.ennreal_ofReal
  have hG : Measurable G := (measurable_driverJumpPowerSum q ⊤).comp
    ((measurable_fst.sub measurable_const).prodMk measurable_snd)
  have hI : Measurable I := measurable_const.indicator measurableSet_Ioi
  have hEw (w : Ω) : E (P w) = ENNReal.ofReal (Real.exp (q * ξ w a)) := by
    change ENNReal.ofReal (Real.exp (q * ξ w (min a a))) = _
    rw [min_self]
  have htail (w : Ω) : driverJumpTail q (ξ w) (ζ w) a = E (P w) * G (L w, S w) := by
    rw [hEw]
    exact driverJumpTail_shift q (N4.driverPath hξ w) (ζ w) a
  have hlive (w : Ω) : (if (a : ℝ≥0∞) < ζ w then ENNReal.ofReal (Real.exp (q * ξ w a))
      else 0) = E (P w) * I (L w) := by
    by_cases hw : (a : ℝ≥0∞) < ζ w <;> simp [hEw, I, L, hw]
  have hi : (∫⁻ w, G (L w, S w) ∂μ) = ∫⁻ w, I (L w) ∂μ := by
    have he : (∫⁻ w, E (P w) ∂μ) ≠ 0 ∧ (∫⁻ w, E (P w) ∂μ) ≠ ⊤ := by
      simp_rw [hEw]
      rw [lintegral_driver_exp hξ hq.1 (root_negativeMoment hq).1]
      exact ⟨(ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne', ENNReal.ofReal_ne_top⟩
    apply (ENNReal.mul_right_inj he.1 he.2).mp
    rw [← lintegral_mul_indepFun hP (hL.prodMk hS) hind hE hG,
      ← lintegral_mul_indepFun hP hL (hLPS.comp measurable_id measurable_fst).symm hE hI]
    simp_rw [← htail, ← hlive]
    rw [lintegral_driverJumpTail hξ hq hneg, lintegral_killed_exp hξ hq.1 (root_negativeMoment hq).1]
  simp_rw [htail, hlive, ← mul_assoc]
  have hKE : Measurable (fun p => K p * E p) := hK.mul hE
  rw [lintegral_mul_indepFun hP (hL.prodMk hS) hind hKE hG,
    lintegral_mul_indepFun hP hL (hLPS.comp measurable_id measurable_fst).symm hKE hI, hi]

end GrowthFragmentationMartingales.N5
