/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.ReflectionCutLaw
public import GrowthFragmentationMartingales.Proofs.C67.ReflectionHistoryLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
open BGW.Skorokhod BGW.Probability

namespace GrowthFragmentationMartingales.C67

open N5 N6 N13 N2Shift

private theorem lintegral_cutAssembly_fresh {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {r : ℝ} (hr : 0 < r)
    {M : ProbabilityMeasure ℝ} {Q : Measure ZeroDriver}
    (hD : IsDriver c (markedSpinePath (fun f : ZeroDriver => f.1.1) r) (fun _ => ⊤)
      (Q.prod (markedSwitchLaw M)))
    (q : ℝ) (t : ℝ≥0) (k : ReflectionHistory) {H : ℝ≥0∞ → ℝ≥0∞} (hH : Measurable H) :
    let P := Q.prod (markedSwitchLaw M)
    let ν := μ.map (drivingArray h)
    let N := Measure.infinitePi (fun _ : ℕ => ν)
    (∫⁻ p, ∫⁻ D, H (cutAssemblyMass q t k (markedRoot hr p) D) ∂ν.prod (N.prod N) ∂P) =
      ∫⁻ D, H (reflectionCutMass q t k D) ∂N := by
  intro P ν N
  let := (h.isDriver []).isProbabilityMeasure
  let : IsProbabilityMeasure P := hD.isProbabilityMeasure
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_drivingArray h).aemeasurable).2 inferInstance
  let K := μ.map (fun w => drivingArray h w [])
  have hK : P.map (markedRoot hr) = K := by
    have hh := killedDriverLaw_eq hD (h.isDriver [])
    have hmark (p : SpinePoint) : (N4.driverPath hD p, (⊤ : ℝ≥0∞)) = markedRoot hr p := by
      rw [markedRoot, spineDriver.eq_def, N4.driverPath]
    simp_rw [hmark] at hh
    exact hh
  let F (p : SpinePoint × (DrivingArray × (ℕ → DrivingArray) × (ℕ → DrivingArray))) :=
    H (cutAssemblyMass q t k (markedRoot hr p.1) p.2)
  have hF : Measurable F := hH.comp ((measurable_cutAssemblyMass q t).comp
    (measurable_const.prodMk (((measurable_markedRoot hr).comp measurable_fst).prodMk measurable_snd)))
  let swapPair (D : DrivingArray × DrivingArray × (ℕ → DrivingArray)) :=
    (D.2.1, D.1, D.2.2)
  have hSwap : MeasurePreserving swapPair (ν.prod (ν.prod N)) (ν.prod (ν.prod N)) :=
    (measurePreserving_prodAssoc ν ν N).comp
      (((Measure.measurePreserving_swap (μ := ν) (ν := ν)).prod (MeasurePreserving.id N)).comp
        (measurePreserving_prodAssoc ν ν N).symm)
  let G (D : DrivingArray × DrivingArray × (ℕ → DrivingArray)) :=
    H (reflectionCutMass q t k (prependReflectionRows (swapPair D)))
  have hMP := (measurePreserving_prependReflectionRows ν).comp hSwap
  have hG : Measurable G := hH.comp ((measurable_reflectionCutMass q t).comp
    (measurable_const.prodMk hMP.measurable))
  have hFcut : Measurable (fun D : ℕ → DrivingArray => H (reflectionCutMass q t k D)) := by
    let f (D : ℕ → DrivingArray) : ReflectionHistory × (ℕ → DrivingArray) := (k, D)
    have hf : Measurable f := measurable_const.prodMk measurable_id
    change Measurable (H ∘ Function.uncurry (reflectionCutMass q t) ∘ f)
    exact hH.comp ((measurable_reflectionCutMass q t).comp hf)
  have heq : (∫⁻ D, G D ∂ν.prod (ν.prod N)) = ∫⁻ D, H (reflectionCutMass q t k D) ∂N :=
    hMP.lintegral_comp hFcut
  change (∫⁻ p, ∫⁻ D, F (p, D) ∂ν.prod (N.prod N) ∂P) = _
  rw [← heq]
  have hswap := lintegral_lintegral_swap (μ := P) (ν := ν.prod (N.prod N))
    (f := fun p D => F (p, D)) hF.aemeasurable
  rw [hswap]
  have hF' : Measurable (fun D => ∫⁻ p, F (p, D) ∂P) :=
    (hF.comp measurable_swap).lintegral_prod_right'
  rw [lintegral_prod _ hF'.aemeasurable, lintegral_prod _ hG.aemeasurable]
  apply lintegral_congr
  intro B
  have hFb : Measurable (fun D => ∫⁻ p, F (p, B, D) ∂P) :=
    hF'.comp (measurable_const.prodMk measurable_id)
  have hGb : Measurable (fun D => G (B, D)) :=
    hG.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hFb.aemeasurable, lintegral_prod_symm _ hGb.aemeasurable]
  apply lintegral_congr
  intro Dold
  have hm : Measurable (fun p : (ℕ → DrivingArray) × SpinePoint => F (p.2, B, Dold, p.1)) :=
    hF.comp (measurable_snd.prodMk (measurable_const.prodMk
      (measurable_const.prodMk measurable_fst)))
  rw [lintegral_lintegral_swap (f := fun D (p : SpinePoint) => F (p, B, Dold, D)) hm.aemeasurable]
  by_cases ht : t < k.1
  · have h₁ (p : SpinePoint) (D : ℕ → DrivingArray) :
        F (p, B, Dold, D) = H (reflectionAtom q t k + reflectionOrdinaryMass q t k Dold) := by
      unfold F
      rw [cutAssemblyMass, ite_eq_left ht]
    have h₂ (D : DrivingArray) :
        G (B, D, Dold) = H (reflectionAtom q t k + reflectionOrdinaryMass q t k Dold) := by
      have ht' : ¬ (k.1 : ℝ≥0∞) ≤ (t : ℝ≥0∞) := not_le_of_gt (ENNReal.coe_lt_coe.mpr ht)
      unfold G swapPair
      rw [reflectionCutMass_prepend]
      simp [reflectionWeight, reflectionBirth, ht']
    simp only [h₁, h₂, lintegral_const, measure_univ, mul_one]
  · let J (v : ℝ≥0∞) :=
      H (v + reflectionOrdinaryMass q t k Dold + reflectionMass q (reflectionSize k 1) (t - k.1) B)
    have hJ : Measurable J := hH.comp ((measurable_id.add_const _).add_const _)
    have h₁ (p : SpinePoint) (D : ℕ → DrivingArray) :
        F (p, B, Dold, D) =
          J (rootAssemblyMass q (reflectionSize k 0) (t - k.1) (markedRoot hr p) D) := by
      unfold F J
      rw [cutAssemblyMass, ite_eq_right ht]
    have h₂ (D : DrivingArray) :
        G (B, D, Dold) = J (reflectionMass q (reflectionSize k 0) (t - k.1) D) := by
      have ht' : (k.1 : ℝ≥0∞) ≤ (t : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (le_of_not_gt ht)
      have hzero : reflectionWeight q t k 0 = reflectionPower q (reflectionSize k 0) := ite_eq_left ht'
      have hone : reflectionWeight q t k 1 = reflectionPower q (reflectionSize k 1) := ite_eq_left ht'
      unfold G J swapPair
      rw [reflectionCutMass_prepend, reflectionAtom, ite_eq_right ht, zero_add, hzero, hone]
      change H (reflectionPower q (reflectionSize k 0) * reflectionMass q 1 (t - k.1) D +
        reflectionPower q (reflectionSize k 1) * reflectionMass q 1 (t - k.1) B +
        reflectionOrdinaryMass q t k Dold) = _
      rw [← reflectionMass_scale, ← reflectionMass_scale, add_right_comm]
    simp_rw [h₁, h₂]
    let L (d : KilledDriver × (ℕ → DrivingArray)) :=
      J (rootAssemblyMass q (reflectionSize k 0) (t - k.1) d.1 d.2)
    have hL : Measurable L := hJ.comp (measurable_rootAssemblyMass_fixed q (reflectionSize k 0) (t - k.1))
    change (∫⁻ p, (fun d => ∫⁻ D, L (d, D) ∂N) (markedRoot hr p) ∂P) = _
    rw [← lintegral_map hL.lintegral_prod_right' (measurable_markedRoot hr), hK]
    exact lintegral_rootAssemblyMass h q (reflectionSize k 0) (t - k.1) hJ

/-- The population test is an integral over the marked history and the
array of fresh, independent continuation populations. -/
theorem lintegral_reflectionMass_cut {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c b : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {r : ℝ} (hr : 0 < r)
    {M : ProbabilityMeasure ℝ} {Q : Measure ZeroDriver}
    (hQ : IsDriver b (fun f : ZeroDriver => f.1.1) (fun _ => ⊤) Q)
    (hD : IsDriver c (markedSpinePath (fun f : ZeroDriver => f.1.1) r) (fun _ => ⊤)
      (Q.prod (markedSwitchLaw M)))
    (hM : ∀ᵐ y ∂(M : Measure ℝ), y < 0)
    {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (t : ℝ≥0)
    {H : ℝ≥0∞ → ℝ≥0∞} (hH : Measurable H) :
    let P := Q.prod (markedSwitchLaw M)
    let ν := μ.map (drivingArray h)
    let N := Measure.infinitePi (fun _ : ℕ => ν)
    (∫⁻ D, H (reflectionMass q 1 t D) ∂ν) =
      ∫⁻ p, ∫⁻ D, H (reflectionCutMass q t (cutHistory r p) D) ∂N ∂P := by
  intro P ν N
  let := (h.isDriver []).isProbabilityMeasure
  let := hQ.isProbabilityMeasure
  let : IsProbabilityMeasure P := hD.isProbabilityMeasure
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_drivingArray h).aemeasurable).2 inferInstance
  let K := μ.map (fun w => drivingArray h w [])
  have hK : P.map (markedRoot hr) = K := by
    have hh := killedDriverLaw_eq hD (h.isDriver [])
    have hmark (p : SpinePoint) : (N4.driverPath hD p, (⊤ : ℝ≥0∞)) = markedRoot hr p := by
      rw [markedRoot, spineDriver.eq_def, N4.driverPath]
    simp_rw [hmark] at hh
    exact hh
  let A (p : KilledDriver × (ℕ → DrivingArray)) := H (rootAssemblyMass q 1 t p.1 p.2)
  have hA : Measurable A := hH.comp (measurable_rootAssemblyMass_fixed q 1 t)
  have hroot := lintegral_rootAssemblyMass h q 1 t hH
  change (∫⁻ d, ∫⁻ D, A (d, D) ∂N ∂K) = _ at hroot
  rw [← hroot, ← hK, lintegral_map hA.lintegral_prod_right' (measurable_markedRoot hr)]
  have he : ∀ᵐ p : SpinePoint ∂P,
      (∀ i, 0 < p.2.1 i) ∧ Tendsto (RealWalk.partialSum p.2.1) atTop atTop := by
    have hG := (measurePreserving_fst (μ := (↑gapLaw : Measure (ℕ → ℝ)))
      (ν := (↑(RealWalk.iidLaw M) : Measure (ℕ → ℝ)))).quasiMeasurePreserving.tendsto_ae.eventually
      ae_gapLaw_good
    exact (measurePreserving_snd (μ := Q) (ν := markedSwitchLaw M)).quasiMeasurePreserving.tendsto_ae.eventually hG
  have hm : ∀ᵐ p : SpinePoint ∂P, p.2.2 0 < 0 := by
    have hcoord : (↑(RealWalk.iidLaw M) : Measure (ℕ → ℝ)).map (fun m => m 0) =
        (M : Measure ℝ) := RealWalk.map_coord M 0
    have hmark := ae_of_ae_map (measurable_pi_apply 0).aemeasurable (hcoord.symm ▸ hM)
    have hP := (measurePreserving_snd (μ := (↑gapLaw : Measure (ℕ → ℝ)))
      (ν := (↑(RealWalk.iidLaw M) : Measure (ℕ → ℝ)))).quasiMeasurePreserving.tendsto_ae.eventually hmark
    exact (measurePreserving_snd (μ := Q) (ν := markedSwitchLaw M)).quasiMeasurePreserving.tendsto_ae.eventually hP
  have hfin : ∀ᵐ p : SpinePoint ∂P, jumpPowerSum (motherPath 0 1 (markedRoot hr p)) q ⊤ ≠ ⊤ := by
    have hmeas : Measurable (fun p : SpinePoint =>
        driverJumpPowerSum q (spineDriver hr p).1 ⊤ ⊤) :=
      (measurable_driverJumpPowerSum q ⊤).comp (measurable_const.prodMk (measurable_spineDriver hr))
    have hi := lintegral_driverJumpPowerSum_top hD hq hneg
    have hi' : (∫⁻ p, driverJumpPowerSum q (spineDriver hr p).1 ⊤ ⊤ ∂P) = 1 := by
      simpa only [spineDriver.eq_def] using hi
    filter_upwards [ae_lt_top hmeas (hi'.trans_ne ENNReal.one_ne_top)] with p hp
    change jumpPowerSum (cellProcess 0 1 (spineDriver hr p).1 ⊤) q ⊤ ≠ ⊤
    rw [jumpPowerSum_top_eq_driver (spineDriver hr p).2 zero_lt_one, Real.one_rpow, ENNReal.ofReal_one, one_mul]
    exact hp.ne
  let L (p : ReflectionHistory × SpinePoint) :=
    ∫⁻ D, H (cutAssemblyMass q t p.1 (markedRoot hr p.2) D) ∂ν.prod (N.prod N)
  have hL : Measurable L :=
    (hH.comp ((measurable_cutAssemblyMass q t).comp
      ((measurable_fst.fst).prodMk (((measurable_markedRoot hr).comp measurable_fst.snd).prodMk
        measurable_snd)))).lintegral_prod_right'
  calc
    _ = ∫⁻ p, L (cutHistory r p, spineTail r p) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [he, ae_firstReflection_clean hr M Q, hm, hfin] with p hg hh hm hf
      exact lintegral_cutAssemblyMass hr p hg hh.1 hh.2 hm hq.1 hf ν t hH
    _ = ∫⁻ p, ∫⁻ p', L (cutHistory r p, p') ∂P ∂P :=
      lintegral_cutHistory_restart hr M hQ hL
    _ = _ := by
      apply lintegral_congr
      intro p
      exact lintegral_cutAssembly_fresh h hr hD q t (cutHistory r p) hH

end GrowthFragmentationMartingales.C67
