/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.LargestWatch
public import GrowthFragmentationMartingales.Proofs.P64.CycleKernel
public import GrowthFragmentationMartingales.Proofs.T68I.Stopping

/-!
Project the normalized volume onto the recorded exploration. Construct a
filtration-measurable version of the largest watch stopped at a deterministic
time and identify the law of that observation under pointing.
-/

@[expose] public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68P

open C67 T68I

/-- The probability density given by the area observable on a peeling history. -/
noncomputable def areaDensity (q : ℕ → NNReal) (γ : ℝ) (ℓ : ℕ)
    (A : EdgePeelingAlgorithm) (n : ℕ) (m : BMap) : ℝ≥0∞ :=
  (ENNReal.ofReal (fDown q γ ℓ))⁻¹ * ENNReal.ofReal (A.areaMart q γ n m)

theorem measurable_areaDensity (q : ℕ → NNReal) (γ : ℝ) (ℓ : ℕ)
    (A : EdgePeelingAlgorithm) (n : ℕ) : Measurable (areaDensity q γ ℓ A n) :=
  measurable_const.mul (((P64.stronglyAdapted_areaMart A q γ n).measurable.mono
    (A.filtration.le n) le_rfl).ennreal_ofReal)

theorem areaDensity_eq_ofReal {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (A : EdgePeelingAlgorithm) (n : ℕ) (m : BMap) :
    areaDensity q γ ℓ A n m = ENNReal.ofReal (A.areaMart q γ n m / fDown q γ ℓ) := by
  rw [areaDensity, mul_comm, ← div_eq_mul_inv,
    ENNReal.ofReal_div_of_pos (P63.fDown_pos hq hℓ)]

/-- On every history-measurable event, pointing is integration against the area prediction. -/
theorem pointed_measure_history_event {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) (A : EdgePeelingAlgorithm)
    (n : ℕ) {S : Set BMap} (hS : MeasurableSet[A.filtration n] S) :
    pointedBoltzmannLaw q ℓ (PMap.map ⁻¹' S) =
      ∫⁻ m in S, areaDensity q γ ℓ A n m ∂boltzmannLaw q ℓ := by
  let a := ENNReal.ofReal (fDown q γ ℓ)
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (P63.fDown_pos hq hℓ)).ne'
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold areaDensity
  rw [lintegral_const_mul _ (((P64.stronglyAdapted_areaMart A q γ n).measurable.mono
    (A.filtration.le n) le_rfl).ennreal_ofReal), P64.setLIntegral_areaMart_eq_card hq hℓ A n hS,
    P64.lintegral_card_vertex_eq_pointed hq hℓ (A.filtration.le n _ hS)]
  change _ = a⁻¹ * (a * _)
  rw [← mul_assoc, ENNReal.inv_mul_cancel ha hat, one_mul]
  rfl

theorem lintegral_areaDensity_eq_one {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) (A : EdgePeelingAlgorithm) (n : ℕ) :
    (∫⁻ m, areaDensity q γ ℓ A n m ∂boltzmannLaw q ℓ) = 1 := by
  let _ := (weightClassNondegenerate_proof q c γ θ hq ℓ hℓ).2.2.2.2
  simpa only [Measure.restrict_univ, preimage_univ, measure_univ] using
    (pointed_measure_history_event hq hℓ A n (S := Set.univ) MeasurableSet.univ).symm

/-- Every measurable readout of the history has an exact area-density change of law. -/
theorem map_pointed_eq_map_areaDensity {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ) (A : EdgePeelingAlgorithm)
    (n : ℕ) {E : Type*} [MeasurableSpace E] {G : BMap → E} (hG : Measurable[A.filtration n] G) :
    (pointedBoltzmannLaw q ℓ).map (G ∘ PMap.map) =
      ((boltzmannLaw q ℓ).withDensity (areaDensity q γ ℓ A n)).map G := by
  have hm := hG.mono (A.filtration.le n) le_rfl
  have hp : Measurable PMap.map := fun _ _ => trivial
  ext S hS
  rw [Measure.map_apply (hm.comp hp) hS, Measure.map_apply hm hS, withDensity_apply _ (hm hS)]
  exact pointed_measure_history_event hq hℓ A n (hG hS)

private noncomputable def diskWatchAt (m : BMap) (i : ℕ) : ℕ :=
  ((diskLargestActive false m i).map List.length).getD 0 / 2

private theorem diskWatchAt_eq_of_same (A : EdgePeelingAlgorithm)
    (hA : ∀ (m : DiskPeelingPolicy.FiniteDisk) n,
      A.explore m.val n = ((diskLargestPolicy false).run m.val n).1)
    {u v : BMap} [Finite u.Dart] [Finite v.Dart] {n : ℕ}
    (h : (A.explore u n).Same (A.explore v n)) : diskWatchAt u n = diskWatchAt v n := by
  have hh (i : ℕ) (hi : i ≤ n) :
      ((diskLargestPolicy false).run u i).1.Same ((diskLargestPolicy false).run v i).1 := by
    exact hA ⟨u, inferInstance⟩ i ▸ hA ⟨v, inferInstance⟩ i ▸ P64.explore_same_of_le A hi h
  have hi := (diskLargestPolicy false).memory_eq_of_history hh
  have he := PeelingD2.same_perimeters (hh n le_rfl)
  unfold diskWatchAt diskLargestActive
  dsimp only
  rw [hi]
  cases ((diskLargestPolicy false).run v n).2 with
  | none => rfl
  | some i =>
    simp only [Option.bind_some, ← List.getElem?_map, he]

private noncomputable def observableDiskWatch (A : EdgePeelingAlgorithm) (i : ℕ) (m : BMap) : ℕ :=
  open Classical in
  if h : ∃ v : DiskPeelingPolicy.FiniteDisk, (A.explore v.val i).Same (A.explore m i)
  then diskWatchAt h.choose.val i else 0

private theorem observableDiskWatch_eq (A : EdgePeelingAlgorithm)
    (hA : ∀ (m : DiskPeelingPolicy.FiniteDisk) n,
      A.explore m.val n = ((diskLargestPolicy false).run m.val n).1)
    (m : BMap) [Finite m.Dart] (i : ℕ) : observableDiskWatch A i m = diskWatchAt m i := by
  let h : ∃ v : DiskPeelingPolicy.FiniteDisk, (A.explore v.val i).Same (A.explore m i) :=
    ⟨⟨m, inferInstance⟩, same_refl _⟩
  rw [observableDiskWatch, dite_eq_left h]
  let _ := h.choose.property
  exact diskWatchAt_eq_of_same A hA h.choose_spec

private theorem measurable_observableDiskWatch (A : EdgePeelingAlgorithm)
    (i : ℕ) : Measurable[A.filtration i] (observableDiskWatch A i) := by
  apply P64.measurable_of_explore_same
  intro m u h
  have hv (w : BMap) := P63.valid_of_edgeReachable (P63.perimeter_pos w)
    (P63.explore_reachable A w i)
  have he (v : DiskPeelingPolicy.FiniteDisk) :
      (A.explore v.val i).Same (A.explore m i) ↔ (A.explore v.val i).Same (A.explore u i) :=
    ⟨fun hm => same_trans (hv _) hm h,
      fun hu => same_trans (hv _) hu (same_symm (hv _) (hv _) h)⟩
  unfold observableDiskWatch
  have heq : (fun v : DiskPeelingPolicy.FiniteDisk => (A.explore v.val i).Same (A.explore m i)) =
      fun v => (A.explore v.val i).Same (A.explore u i) := funext fun v => propext (he v)
  rw [heq]

/-- The stopped largest watch is observable in the history through the corresponding mesh index. -/
theorem exists_measurable_stoppedDiskWatch (A : EdgePeelingAlgorithm)
    (hA : ∀ (m : DiskPeelingPolicy.FiniteDisk) n,
      A.explore m.val n = ((diskLargestPolicy false).run m.val n).1)
    (θ : ℝ) (ℓ : ℕ) (T : ℝ≥0) :
    ∃ G : BMap → CadlagPath ℝ,
      Measurable[A.filtration ⌊(ℓ : ℝ) ^ θ * (T : ℝ)⌋₊] G ∧
      ∀ (m : BMap) [Finite m.Dart],
        G m = CadlagPath.ofFun (stop T (stoppedDiskPerimeter θ ℓ m)) := by
  let X (m : BMap) (t : ℝ≥0) : ℝ :=
    (observableDiskWatch A ⌊(ℓ : ℝ) ^ θ * (min t T : ℝ)⌋₊ m : ℝ) / ℓ
  have hc (m : BMap) : IsCadlag (X m) := by
    exact isCadlag_stop (K4Clocks.isCadlag_natFloorPath _
      (Real.rpow_nonneg (Nat.cast_nonneg ℓ) θ) (fun i => (observableDiskWatch A i m : ℝ) / ℓ)) T
  refine ⟨fun m => CadlagPath.ofFun (X m), ?_, fun m _ => ?_⟩
  · let _ : MeasurableSpace BMap := A.filtration ⌊(ℓ : ℝ) ^ θ * (T : ℝ)⌋₊
    apply CadlagPath.measurableEmbedding_evalRat.measurable_comp_iff.mp
    apply measurable_pi_iff.mpr
    intro a
    have hmono : ⌊(ℓ : ℝ) ^ θ * (min (Real.toNNReal a) T : ℝ)⌋₊ ≤ ⌊(ℓ : ℝ) ^ θ * (T : ℝ)⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (min_le_right _ _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    simp only [Function.comp_apply, CadlagPath.evalRat, CadlagPath.coe_ofFun (hc _), X]
    exact (measurable_of_countable (fun k : ℕ => (k : ℝ) / ℓ)).comp
      ((measurable_observableDiskWatch A _).mono (A.filtration.mono hmono) le_rfl)
  · change CadlagPath.ofFun (X m) = _
    apply congrArg CadlagPath.ofFun
    funext t
    unfold X stop stoppedDiskPerimeter
    rw [observableDiskWatch_eq A hA]
    rfl

end GrowthFragmentationMartingales.T68P
