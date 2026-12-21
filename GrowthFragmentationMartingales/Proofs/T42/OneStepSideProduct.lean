/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.ContinuationIntegral
public import GrowthFragmentationMartingales.Proofs.T42.RootSideMean

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

open N6

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {ξ : E → Path} {ζ : E → ℝ≥0∞}
variable {c : Characteristics} (hξ : IsDriver c ξ ζ μ) (α : ℝ)
variable {q : ℝ} (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)

local notation "M" => (Measure.infinitePi fun _ : Ulam => μ)
local notation "Q" => (Measure.infinitePi fun _ : ℕ => M)
local notation "Y" => (fun (W : Ulam → E) u => ξ (W u))
local notation "L" => (fun (W : Ulam → E) u => ζ (W u))
local notation "T" => (tiltedTreeKernel hξ α hq hneg (Subtype.mk 1 one_pos))
local notation "dₖ" => (fun d => ((N4.driverPath hξ d, ζ d) : KilledDriver))

/-- Integrate all later tests under the tilted selected daughter. The first
side tests stay on the ordinary tree because the selected daughter is
disjoint from every first-generation side branch. -/
theorem lintegral_reassembled_rootTail (x : PositiveMass)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e) (S : Finset ℕ)
    {F : TagSegment × TaggedData → ℝ≥0∞} (hF : Measurable F)
    {B : ℕ → SideDatum → ℝ≥0∞} (hB : ∀ r, Measurable (B r))
    {R : (Ulam → E) → ℕ → ℕ → SideDatum} (hR : ∀ j r, Measurable (fun w => R w j r))
    (hRe : ∀ w j r, negJumpTime (motherPath α x.1 (dₖ (w []))) j ≠ ⊤ →
      R w j r = (taggedData α x.1 Y L (w, fun _ => j)).2 (0, r)) :
    let V := taggedData α x.1 Y L
    let C := continuationIntegral hξ α hq hneg F
    (∫⁻ p, F ((V p).1 0, tailTaggedData (V p)) * (∏ r ∈ S, B r ((V p).2 (0, r)))
      ∂reassembledTilt hξ α x hq hneg) =
    (ENNReal.ofReal (x.1 ^ q))⁻¹ * ∫⁻ w, ∑' j, N20.daughterBirthWeight α q x.1 (dₖ (w [])) j *
      (C (birthSegment α x.1 (dₖ (w [])) j) * (∏ r ∈ S, B r (R w j r))) ∂M := by
  classical
  let h := isCellDriving_iidTree hξ
  let := hξ.isProbabilityMeasure
  let := (isMarkovKernel_tiltedTreeKernel hξ α hq hneg).isProbabilityMeasure ⟨1, one_pos⟩
  let V := taggedData α x.1 Y L
  let C := continuationIntegral hξ α hq hneg F
  let Z := (ENNReal.ofReal (x.1 ^ q))⁻¹
  let W (d : E) (j : ℕ) := N20.daughterBirthWeight α q x.1 (dₖ d) j
  let s (d : E) (j : ℕ) := birthSegment α x.1 (dₖ d) j
  let g (j : ℕ) (w : Ulam → E) := W (w []) j *
    (C (s (w []) j) * ∏ r ∈ S, B r (R w j r))
  let J (p : TaggedData) := F (p.1 0, tailTaggedData p) * ∏ r ∈ S, B r (p.2 (0, r))
  have hJ : Measurable J :=
    (hF.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_tailTaggedData)).mul
      (S.measurable_prod fun r _ => (hB r).comp ((measurable_pi_apply (0, r)).comp measurable_snd))
  have hd : Measurable dₖ := (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
  have hdj (j : ℕ) : Measurable (fun d => ((x.1, dₖ d), j)) :=
    (measurable_const.prodMk hd).prodMk measurable_const
  have hg (j : ℕ) : Measurable (g j) :=
    (((N20.measurable_daughterBirthWeight α q).comp
      (measurable_const.prodMk (hd.prodMk measurable_const))).comp (measurable_pi_apply [])).mul
      (((measurable_continuationIntegral hξ α hq hneg hF).comp
        (((measurable_birthSegment α).comp (hdj j)).comp (measurable_pi_apply []))).mul
        (S.measurable_prod fun r _ => (hB r).comp (hR j r)))
  obtain ⟨A, hA, hAe⟩ := exists_taggedSegmentSide_param h α
  let J' (p : TaggedTree E) := J (A (x.1, p))
  have hJ' : Measurable J' := hJ.comp (hA.comp (measurable_const.prodMk measurable_id))
  have hP := isTiltedLaw_reassembledTilt hξ α x hq hneg
  have hfin := ae_driver_motherJumpPowerSum_ne_top (α := α) hξ x.2 hq hneg
  change (∫⁻ p, J (V p) ∂reassembledTilt hξ α x hq hneg) = Z * ∫⁻ w, ∑' j, g j w ∂M
  calc
    _ = ∫⁻ p, J' p ∂reassembledTilt hξ α x hq hneg := by
      apply lintegral_congr_ae
      filter_upwards [ae_taggedData_eq h hP (A := A) hAe] with p hp
      exact congrArg J hp.symm
    _ = Z * ∑' j, ∫⁻ d, ∫⁻ D, W d j *
        (∫⁻ p, J' (reassembleTaggedTree j (d, D, p)) ∂T) ∂Q ∂μ :=
      lintegral_reassembledTilt hξ α x hq hneg hJ'
    _ = Z * ∑' j, ∫⁻ d, ∫⁻ D, g j (assembleTreeSamples d D) ∂Q ∂μ := by
      congr 1
      apply tsum_congr
      intro j
      apply lintegral_congr_ae
      filter_upwards [hfin] with d hf
      apply lintegral_congr
      intro D
      change W d j * _ = W d j * _
      by_cases hw : W d j = 0
      · simp only [hw, zero_mul]
      obtain ⟨hz, ht⟩ := daughterBirthWeight_live (dₖ d) hw
      let z := (s d j).2
      have hzc : (continuationMass (s d j)).1 = z := continuationMass_val hz
      have hTilt := isTiltedLaw_of_unit h (show 0 < z from hz)
        (isTiltedLaw_tiltedTreeKernel hξ α ⟨1, one_pos⟩ hq hneg)
      let b := ∏ r ∈ S, B r (R (assembleTreeSamples d D) j r)
      congr 1
      change (∫⁻ p, J' (reassembleTaggedTree j (d, D, p)) ∂T) = C (s d j) * b
      have hi : (∫⁻ p, F (s d j, taggedData α z Y L p) * b ∂T) = C (s d j) * b := by
        have hm := continuationIntegral_aemeasurable hξ α hq hneg (s d j) hF
        change AEMeasurable (fun p => F (s d j, taggedData α (continuationMass (s d j)).1 Y L p)) T at hm
        rw [hzc] at hm
        rw [lintegral_mul_const'' b hm]
        unfold C continuationIntegral
        change _ = (∫⁻ p, F (s d j, taggedData α (continuationMass (s d j)).1 Y L p) ∂T) * b
        rw [hzc]
      rw [← hi]
      apply lintegral_congr_ae
      filter_upwards [ae_leafAncestor_birthTime_ne_top h hTilt] with p hp
      let u := reassembleTaggedTree j (d, D, p)
      have hu := birthTime_reassembled_ne_top (ξ := ξ) (ζ := ζ) j d D p ht hp
      change J (A (x.1, u)) = F (s d j, taggedData α z Y L p) * b
      rw [hAe x.1 u.1 u.2 hu]
      have hhead := taggedData_head_reassembled hξ (α := α) (x := x.1) j d D p
      have htail := taggedData_tail_reassembled hξ (α := α) (x := x.1) j d D p ht hp
      change F ((V u).1 0, tailTaggedData (V u)) *
        (∏ r ∈ S, B r ((V u).2 (0, r))) = _
      rw [hhead, htail]
      congr 1
      apply Finset.prod_congr rfl
      intro r _
      have hfirst := taggedData_firstSide_reassembled hξ x.2 hq.1 e he j d D p ht hf r
      exact congrArg (B r) (hfirst.trans (hRe (assembleTreeSamples d D) j r ht).symm)
    _ = _ := by
      congr 1
      rw [lintegral_tsum (fun j => (hg j).aemeasurable)]
      apply tsum_congr
      intro j
      have hm := (hg j).comp (measurable_assembleTreeSamples (E := E))
      change (∫⁻ d, ∫⁻ D, (g j ∘ fun p : E × (ℕ → Ulam → E) =>
        assembleTreeSamples p.1 p.2) (d, D) ∂Q ∂μ) = _
      rw [← lintegral_prod _ hm.aemeasurable]
      calc
        _ = ∫⁻ w, g j w ∂(μ.prod Q).map (fun p => assembleTreeSamples p.1 p.2) :=
          (lintegral_map (hg j) measurable_assembleTreeSamples).symm
        _ = _ := by rw [map_assembleTreeSamples μ]

/-- The same root and continuation identity for the constant tilted tree
kernel, using transfer between the two realizations. -/
theorem lintegral_tiltedTree_rootTail (x : PositiveMass)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e) (S : Finset ℕ)
    {F : TagSegment × TaggedData → ℝ≥0∞} (hF : Measurable F)
    {B : ℕ → SideDatum → ℝ≥0∞} (hB : ∀ r, Measurable (B r))
    {R : (Ulam → E) → ℕ → ℕ → SideDatum} (hR : ∀ j r, Measurable (fun w => R w j r))
    (hRe : ∀ w j r, negJumpTime (motherPath α x.1 (dₖ (w []))) j ≠ ⊤ →
      R w j r = (taggedData α x.1 Y L (w, fun _ => j)).2 (0, r)) :
    let V := taggedData α x.1 Y L
    let C := continuationIntegral hξ α hq hneg F
    (∫⁻ p, F ((V p).1 0, tailTaggedData (V p)) * (∏ r ∈ S, B r ((V p).2 (0, r)))
      ∂tiltedTreeKernel hξ α hq hneg x) =
    (ENNReal.ofReal (x.1 ^ q))⁻¹ * ∫⁻ w, ∑' j, N20.daughterBirthWeight α q x.1 (dₖ (w [])) j *
      (C (birthSegment α x.1 (dₖ (w [])) j) * (∏ r ∈ S, B r (R w j r))) ∂M := by
  let h := isCellDriving_iidTree hξ
  let J (p : TaggedData) := F (p.1 0, tailTaggedData p) * ∏ r ∈ S, B r (p.2 (0, r))
  have hJ : Measurable J :=
    (hF.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_tailTaggedData)).mul
      (S.measurable_prod fun r _ => (hB r).comp ((measurable_pi_apply (0, r)).comp measurable_snd))
  exact (lintegral_taggedData_eq_of_isTiltedLaw x.2 hq hneg h h
    (isTiltedLaw_tiltedTreeKernel hξ α x hq hneg)
    (isTiltedLaw_reassembledTilt hξ α x hq hneg) hJ).trans
      (lintegral_reassembled_rootTail hξ α hq hneg x e he S hF hB hR hRe)

/-- Equality of continuation integrals may be used under any measurable
product of first-generation side tests. -/
theorem lintegral_tiltedTree_rootTail_congr (x : PositiveMass)
    (e : ℕ → JumpCutIndex) (he : Function.Surjective e) (S : Finset ℕ)
    {F F' : TagSegment × TaggedData → ℝ≥0∞} (hF : Measurable F) (hF' : Measurable F')
    {B : ℕ → SideDatum → ℝ≥0∞} (hB : ∀ r, Measurable (B r))
    (hC : continuationIntegral hξ α hq hneg F = continuationIntegral hξ α hq hneg F') :
    let V := taggedData α x.1 Y L
    let P := tiltedTreeKernel hξ α hq hneg x
    (∫⁻ p, F ((V p).1 0, tailTaggedData (V p)) * (∏ r ∈ S, B r ((V p).2 (0, r))) ∂P) =
    ∫⁻ p, F' ((V p).1 0, tailTaggedData (V p)) * (∏ r ∈ S, B r ((V p).2 (0, r))) ∂P := by
  obtain ⟨R, hR, hRe⟩ := exists_rootSide_observation (isCellDriving_iidTree hξ) α x.1
  dsimp only
  rw [lintegral_tiltedTree_rootTail hξ α hq hneg x e he S hF hB hR hRe,
    lintegral_tiltedTree_rootTail hξ α hq hneg x e he S hF' hB hR hRe, hC]

end GrowthFragmentationMartingales.N21
