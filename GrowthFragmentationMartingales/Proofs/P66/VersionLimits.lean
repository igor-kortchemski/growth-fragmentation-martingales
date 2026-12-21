/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.PackageLimits
public import GrowthFragmentationMartingales.Proofs.P66.LargestChain
public import GrowthFragmentationMartingales.Proofs.P66.DriftTransfer
public import GrowthFragmentationMartingales.Proofs.P66.ShiftedLevyMeasure

public section

open Set Filter MeasureTheory SelfSimilarMarkovChains PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.P66

/-- Apply the chain limit to measurable versions that can depend on the
initial perimeter, then transfer convergence to the given process. -/
theorem tendstoInLaw_of_perimeterVersions
    {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (rule : PerimeterRule) {Ω : Type*} {W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    {μ : ℕ → Measure Ω} {P : ℕ → Ω → ℕ}
    (hμ : ∀ l, 0 < l → IsProbabilityMeasure (μ l))
    (hX : ∀ l, 0 < l → ∃ Q : ℕ → Ω → ℕ,
      (∀ᵐ w ∂μ l, ∀ k, Q k w = P k w) ∧
        IsChain (perimeterKernel hq rule) (Nat.succPNat l)
          (fun k w => Nat.succPNat (Q k w)) (μ l))
    {ν : Measure W} {ξ : W → Path} {ζ : W → ℝ≥0∞}
    {ch : Characteristics} (hξ : IsDriver ch ξ ζ ν) (hσ : ch.sigmaSq = 0)
    (hk : ch.killing = 0)
    (hP : perimeterJumpMeasure rule c θ = ENNReal.ofReal (cq c θ) • ch.levy)
    (hb : perimeterDrift rule c θ = packageDrift (cq c θ) ch)
    (hup : rule = .infinite → ¬ DriftsToBot (fun t w => ξ w ((cq c θ).toNNReal * t)) ν)
    (hdown : rule ≠ .infinite → DriftsToBot (fun t w => ξ w ((cq c θ).toNNReal * t)) ν) :
    PlanarMapsGrowthFragmentations.TendstoInLaw atTop μ
      (fun l w t => (P ⌊(l : ℝ) ^ θ * (t : ℝ)⌋₊ w : ℝ) / l) ν
      (fun w t => cellProcess (-θ) 1 (ξ w) (ζ w) (Real.toNNReal (cq c θ * t))) := by
  let Q (l : ℕ) : ℕ → Ω → ℕ := if hl : 0 < l then (hX l hl).choose else fun _ _ => 0
  have hQ (l : ℕ) (hl : 0 < l) :
      (∀ᵐ w ∂μ l, ∀ k, Q l k w = P k w) ∧
        IsChain (perimeterKernel hq rule) (Nat.succPNat l)
          (fun k w => Nat.succPNat (Q l k w)) (μ l) := by
    simpa only [Q, dite_eq_left hl] using (hX l hl).choose_spec
  let tag (l : ℕ) (w : Ω) := (l, w)
  let μ' (l : ℕ) := (μ l).map (tag l)
  have ht (l : ℕ) : Measurable (tag l) := measurable_const.prodMk measurable_id
  let X (k : ℕ) (z : ℕ × Ω) := Nat.succPNat (Q z.1 k z.2)
  have hxm (k : ℕ) : Measurable (X k) := by
    apply measurable_to_countable' fun y => ?_
    have he : X k ⁻¹' {y} =
        ⋃ l : ℕ, {l} ×ˢ ((fun w => Nat.succPNat (Q l k w)) ⁻¹' {y}) := by
      ext z
      simp [X]
    rw [he]
    apply MeasurableSet.iUnion fun l => (measurableSet_singleton l).prod ?_
    by_cases hl : 0 < l
    · exact (hQ l hl).2.measurable k (measurableSet_singleton y)
    · simpa only [Q, dite_eq_right hl] using
        (measurable_const (a := Nat.succPNat 0)) (measurableSet_singleton y)
  have hx (l : ℕ) (hl : 0 < l) :
      IsChain (perimeterKernel hq rule) (Nat.succPNat l) X (μ' l) := by
    have hc := (hQ l hl).2
    have hs : MeasurableSet {z : ℕ × Ω | X 0 z = Nat.succPNat l} :=
      hxm 0 (measurableSet_singleton _)
    refine ⟨hxm, (ae_map_iff (ht l).aemeasurable hs).2 hc.start, ?_⟩
    intro k s
    have hm (r : ℕ) : MeasurableSet {z : ℕ × Ω | ∀ i ≤ r, X i z = s i} := by
      rw [show {z : ℕ × Ω | ∀ i ≤ r, X i z = s i} =
        ⋂ i : {i : ℕ // i ≤ r}, X i.val ⁻¹' {s i.val} by ext z; simp]
      exact MeasurableSet.iInter fun i => hxm i.val (measurableSet_singleton _)
    change ((μ l).map (tag l)) {z | ∀ i ≤ k + 1, X i z = s i} =
      ((μ l).map (tag l)) {z | ∀ i ≤ k, X i z = s i} * perimeterKernel hq rule (s k) (s (k + 1))
    rw [Measure.map_apply (ht l) (hm _), Measure.map_apply (ht l) (hm _)]
    exact hc.step k s
  have hpr (l : ℕ) (hl : 0 < l) : IsProbabilityMeasure (μ' l) := by
    let : IsProbabilityMeasure (μ l) := hμ l hl
    exact (Measure.isProbabilityMeasure_map_iff (ht l).aemeasurable).2 inferInstance
  let Y (l : ℕ) (z : ℕ × Ω) (t : ℝ≥0) :=
    (Q z.1 ⌊(l : ℝ) ^ θ * (t : ℝ)⌋₊ z.2 : ℝ) / l
  let Z (w : W) (t : ℝ≥0) := cellProcess (-θ) 1 (ξ w) (ζ w) (Real.toNNReal (cq c θ * t))
  have h := PlanarMapsGrowthFragmentations.D61.tendstoInLaw_iff.mp
    (tendstoInLaw_of_perimeterChain hq rule hpr hx hξ hσ hk hP hb hup hdown)
  have hy (l : ℕ) (t : ℝ≥0) : Measurable (fun z => Y l z t) := by
    have he : (fun z => Y l z t) =
        (fun n : ℕ+ => (((n : ℕ) - 1 : ℕ) : ℝ) / l) ∘ X ⌊(l : ℝ) ^ θ * (t : ℝ)⌋₊ := by
      funext z
      change (Q z.1 ⌊(l : ℝ) ^ θ * (t : ℝ)⌋₊ z.2 : ℝ) / l =
        ((Q z.1 ⌊(l : ℝ) ^ θ * (t : ℝ)⌋₊ z.2 + 1 - 1 : ℕ) : ℝ) / l
      rw [Nat.add_sub_cancel]
    rw [he]
    exact (measurable_of_countable _).comp (hxm _)
  have h' : TendstoInLaw atTop μ (fun l w => Y l (tag l w)) ν Z := by
    refine ⟨fun l => ⟨fun t => ((hy l t).comp (ht l)).aemeasurable, aemeasurable_const⟩,
      h.2.1, fun l => ae_of_ae_map (ht l).aemeasurable (h.2.2.1 l), h.2.2.2.1, ?_⟩
    intro f hf hb hc
    have he (l : ℕ) : (∫ z, f (Y l z, ()) ∂μ' l) = ∫ w, f (Y l (tag l w), ()) ∂μ l :=
      integral_map (ht l).aemeasurable
        (hf.comp ((Measurable.of_eval (hy l)).prodMk measurable_const)).aestronglyMeasurable
    have hh := h.2.2.2.2 f hf hb hc
    change Tendsto (fun n => ∫ z, f (Y n z, ()) ∂μ' n) atTop
      (𝓝 (∫ w, f (Z w, ()) ∂ν)) at hh
    simpa only [he] using hh
  apply PlanarMapsGrowthFragmentations.D61.tendstoInLaw_iff.mpr
  refine (tendstoInLawJoint_congr_ae (fun l => ?_) (fun _ => EventuallyEq.rfl)
    EventuallyEq.rfl EventuallyEq.rfl).mp h'
  by_cases hl : 0 < l
  · filter_upwards [(hQ l hl).1] with w hw
    funext t
    unfold Y tag
    rw [hw]
  · have hzero : l = 0 := by omega
    subst l
    exact ae_of_all _ fun w => funext fun _ => by simp [Y]

/-- The locally largest clause of Proposition 6.6. -/
theorem tendstoInLaw_perimLargest {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ + 3 / 2)) (hm : cm.IsShiftOf cL (θ + 1 / 2))
    (A : EdgePeelingAlgorithm) (hA : A.IsExhaustive)
    {W : Type} [MeasurableSpace W] {ν : Measure W} {ξ : W → Path} {ζ : W → ℝ≥0∞}
    (hξ : IsDriver cL ξ ζ ν) :
    PlanarMapsGrowthFragmentations.TendstoInLaw atTop (boltzmannLaw q)
      (fun l m t => (A.perimLargest m ⌊(l : ℝ) ^ θ * (t : ℝ)⌋₊ : ℝ) / l) ν
      (fun w t => cellProcess (-θ) 1 (ξ w) (ζ w) (Real.toNNReal (cq c θ * t))) := by
  have hσ := (kappaThetaCell_data ⟨hq.2.2.2.1, hq.2.2.2.2.1⟩ hL).1
  have hLevy := (perimeterJumpMeasure_eq_characteristics hq hL hp hm).2.1
  have hneg := (largest_lower_Psi_neg hq.2.2.2.1 hL hm).1
  exact tendstoInLaw_of_perimeterVersions hq .largest
    (fun _ hl => GrowthFragmentationMartingales.P64.isProbabilityMeasure_boltzmannLaw hq hl)
    (fun _ hl => exists_isChain_perimLargest hq A hA hl)
    hξ hσ hL.1 hLevy (perimeterDrift_largest_eq hq hL hp) (by intro h; cases h)
    (fun _ => driver_driftsToBot_of_Psi_neg hq .largest hσ hL.1 hLevy
      (by linarith [hq.2.2.2.1]) hneg hξ)

end GrowthFragmentationMartingales.P66
