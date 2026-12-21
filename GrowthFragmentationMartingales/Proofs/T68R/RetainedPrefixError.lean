/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.CoupledRestartStep
public import GrowthFragmentationMartingales.Proofs.T68R.RetainedSplitStop
public import GrowthFragmentationMartingales.Proofs.T68W.DaughterPrefixEstimate

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68R

open T68 T68W

/-- A uniform conditional estimate passes to a selected ordinary
continuation, with the size range read from the same stopped cylinder. -/
theorem measure_ordinary_at_history_stop_le
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {S : BMap → ℕ → ℕ → Prop} (hS : IsFiniteHistoryStop layerAlgorithm S)
    (bad : BMap → ℕ → ℕ → Prop) {ε M : ℝ} {ρ : ℝ≥0∞}
    (hbound : ∀ {m : BMap} [Finite m.Dart] {t slot : ℕ},
      boltzmannLaw q ℓ {u | (layerAlgorithm.explore m (t + 1)).Same
        (layerAlgorithm.explore u (t + 1))} ≠ 0 →
      ε * ℓ ≤ daughterHalfPerim m (t + 1) slot 0 →
      (daughterHalfPerim m (t + 1) slot 0 : ℝ) ≤ M * ℓ →
      daughterConditionalLaw q ℓ m (t + 1) {u | bad u t slot} ≤ ρ) :
    boltzmannLaw q ℓ {u | ∃ t slot, S u (t + 1) slot ∧
        ε * ℓ ≤ daughterHalfPerim u (t + 1) slot 0 ∧
        (daughterHalfPerim u (t + 1) slot 0 : ℝ) ≤ M * ℓ ∧
        bad u t slot} ≤ ρ := by
  let A := layerAlgorithm
  let μ := boltzmannLaw q ℓ
  let : IsProbabilityMeasure μ := P64.isProbabilityMeasure_boltzmannLaw hq hℓ
  let v (x : allMapClasses ℓ) := Quotient.out x.val
  let : Countable (allMapClasses ℓ) := countable_allMapClasses ℓ
  let J := {a : (ℕ × ℕ) × allMapClasses ℓ //
    S (v a.2) (a.1.1 + 1) a.1.2 ∧
      ε * ℓ ≤ daughterHalfPerim (v a.2) (a.1.1 + 1) a.1.2 0 ∧
      (daughterHalfPerim (v a.2) (a.1.1 + 1) a.1.2 0 : ℝ) ≤ M * ℓ}
  let C (a : J) := {u : BMap | (A.explore (v a.val.2) (a.val.1.1 + 1)).Same
    (A.explore u (a.val.1.1 + 1))}
  let B := {u | ∃ t slot, S u (t + 1) slot ∧
    ε * ℓ ≤ daughterHalfPerim u (t + 1) slot 0 ∧
    (daughterHalfPerim u (t + 1) slot 0 : ℝ) ≤ M * ℓ ∧ bad u t slot}
  have hv (x : allMapClasses ℓ) : Finite (v x).Dart := allMapClasses_out_finite _
  have hC (a : J) : MeasurableSet (C a) := by
    let : Finite (v a.val.2).Dart := hv _
    obtain ⟨r, hr⟩ := exploreEvent_ball_invariant A (v a.val.2) (a.val.1.1 + 1)
    exact measurableSet_of_ball_invariant r hr
  have valid (u : BMap) (n : ℕ) :=
    valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u n)
  have he {m u : BMap} [Finite m.Dart] {t slot : ℕ}
      (hs : (A.explore m (t + 1)).Same (A.explore u (t + 1))) :
      daughterHalfPerim u (t + 1) slot 0 = daughterHalfPerim m (t + 1) slot 0 := by
    obtain ⟨f, hf⟩ := hs
    have H := daughterAt_map (birth := t + 1) (slot := slot) (k := 0)
      (by omega : t + 1 + 0 ≤ t + 1) hf
    change ((daughterAt A u (t + 1) slot 0).map List.length).getD 0 / 2 =
      ((daughterAt A m (t + 1) slot 0).map List.length).getD 0 / 2
    rw [H]
    simp only [Option.map_map, Function.comp_def, List.length_map]
  have hfinite := P64.ae_finiteDart_boltzmannLaw q ℓ
  have Hp (a : J) : ∀ᵐ u ∂μ, u ∈ C a → S u (a.val.1.1 + 1) a.val.1.2 := by
    filter_upwards [hfinite] with u hu hs
    let : Finite u.Dart := hu
    let : Finite (v a.val.2).Dart := hv _
    exact (hS.invariant hs).mp a.property.1
  -- Remove empty and duplicate cylinder representatives before summing the errors.
  let C' (a : J) := C a ∩ {u | Finite u.Dart}
  have hC' (a : J) : C' a =ᵐ[μ] C a :=
    hfinite.mono fun u hu => propext ⟨fun h => h.1, fun h => ⟨h, hu⟩⟩
  have hpair' (a b : J) : C' a = C' b ∨ Disjoint (C' a) (C' b) := by
    by_cases h : ∃ u, Finite u.Dart ∧ u ∈ C a ∧ u ∈ C b
    · obtain ⟨u, hu, ha, hb⟩ := h
      let : Finite u.Dart := hu
      let : Finite (v a.val.2).Dart := hv _
      let : Finite (v b.val.2).Dart := hv _
      have hv := hS.unique ((hS.invariant ha).mp a.property.1) ((hS.invariant hb).mp b.property.1)
      obtain ⟨⟨⟨t, j⟩, x⟩, hx⟩ := a
      obtain ⟨⟨⟨t', j'⟩, y⟩, hy⟩ := b
      have ht : t = t' := Nat.succ.inj hv.1
      subst t'
      change (A.explore (v x) (t + 1)).Same (A.explore u (t + 1)) at ha
      change (A.explore (v y) (t + 1)).Same (A.explore u (t + 1)) at hb
      left
      apply congrArg (· ∩ {u : BMap | Finite u.Dart})
      exact Set.ext fun w => ⟨fun hw => same_trans (valid _ _) (same_trans (valid _ _) hb
        (same_symm (valid _ _) (valid _ _) ha)) hw, fun hw => same_trans (valid _ _)
        (same_trans (valid _ _) ha (same_symm (valid _ _) (valid _ _) hb)) hw⟩
    · exact Or.inr (Set.disjoint_left.mpr fun u ha hb => h ⟨u, ha.2, ha.1, hb.1⟩)
  have hmain : μ B ≤ μ univ * ρ := by
    refine P66.measure_le_mul_of_continuation_cover C' (fun a =>
      ((hC a).nullMeasurableSet.congr (hC' a).symm)) hpair' (fun _ => subset_univ _) ?_ ?_
    · filter_upwards [P64.ae_exists_positive_class q ℓ, hfinite] with u ⟨x, _, hIso⟩ hu hBu
      let : Finite u.Dart := hu
      let : Finite (v x).Dart := hv x
      obtain ⟨t, j, hs, hlo, hhi, _⟩ := hBu
      have H := explore_same_of_finiteIso A hIso (t + 1)
      have hp := he (slot := j) H
      refine Set.mem_iUnion.mpr ⟨⟨((t, j), x), (hS.invariant H).mpr hs, ?_, ?_⟩, H, hu⟩
      · rwa [← hp]
      · rwa [← hp]
    · intro a
      have hBC : B ∩ C' a =ᵐ[μ] B ∩ C a := by
        filter_upwards [hfinite] with u hu
        exact propext ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hu⟩⟩
      rw [measure_congr (hC' a), measure_congr hBC]
      let t := a.val.1.1
      let j := a.val.1.2
      let m := v a.val.2
      let : Finite m.Dart := hv _
      have H : B ∩ C a ≤ᵐ[μ] {u | bad u t j} ∩ C a := by
        filter_upwards [Hp a] with u hu h
        obtain ⟨t', j', hs, _, _, hbad⟩ := h.1
        obtain ⟨ht, hj⟩ := hS.unique hs (hu h.2)
        have htt : t' = t := Nat.succ.inj ht
        change j' = j at hj
        refine ⟨?_, h.2⟩
        change bad u t j
        simpa only [htt, hj] using hbad
      refine (measure_mono_ae H).trans ?_
      by_cases h0 : μ (C a) = 0
      · rw [h0, zero_mul]
        exact (measure_mono inter_subset_right).trans_eq h0
      · have hb := hbound (m := m) (t := t) (slot := j) h0 a.property.2.1 a.property.2.2
        change ((μ (C a))⁻¹ • μ.restrict (C a)) _ ≤ ρ at hb
        rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' (hC a)] at hb
        have hh : μ (C a) * ((μ (C a))⁻¹ * μ ({u | bad u t j} ∩ C a))
            ≤ μ (C a) * ρ := by gcongr
        rwa [← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top μ _), one_mul] at hh
  simpa only [measure_univ, one_mul] using hmain

/-- Uniform conditional skip estimates also apply at a randomly
selected retained split. The birth perimeter is read from the same
stopped cylinder as the selected slot. -/
theorem measure_ordinary_skippedDaughter_at_history_stop_le
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {S : BMap → ℕ → ℕ → Prop} (hS : IsFiniteHistoryStop layerAlgorithm S)
    {ε M δ : ℝ} {ρ : ℝ≥0∞}
    (hbound : ∀ {m : BMap} [Finite m.Dart] {t slot : ℕ},
      boltzmannLaw q ℓ {u | (layerAlgorithm.explore m (t + 1)).Same
        (layerAlgorithm.explore u (t + 1))} ≠ 0 →
      ε * ℓ ≤ daughterHalfPerim m (t + 1) slot 0 →
      (daughterHalfPerim m (t + 1) slot 0 : ℝ) ≤ M * ℓ →
      daughterConditionalLaw q ℓ m (t + 1) {u | DaughterSkippedBad u t slot (δ * ℓ)} ≤ ρ) :
    boltzmannLaw q ℓ {u | ∃ t slot, S u (t + 1) slot ∧
        ε * ℓ ≤ daughterHalfPerim u (t + 1) slot 0 ∧
        (daughterHalfPerim u (t + 1) slot 0 : ℝ) ≤ M * ℓ ∧
        DaughterSkippedBad u t slot (δ * ℓ)} ≤ ρ :=
  measure_ordinary_at_history_stop_le hq hℓ hS (fun u t slot => DaughterSkippedBad u t slot (δ * ℓ)) hbound

/-- The selected ordinary daughter has negligible skipped changes and
side births at any fixed retained binary address, on its compact
positive range of normalized birth sizes. -/
theorem tendsto_ordinary_retainedSplit_skipped_error
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    (K : ℕ → ℕ) (a : List Bool) (bit : Bool)
    {ε M δ : ℝ} (hε : 0 < ε) (hM : 0 < M) (hδ : 0 < δ) :
    Tendsto (fun ℓ => boltzmannLaw q ℓ {u | ∃ t j,
      RetainedSplitSlot layerAlgorithm (K ℓ) a bit u (t + 1) j ∧
      ε * ℓ ≤ daughterHalfPerim u (t + 1) j 0 ∧
      (daughterHalfPerim u (t + 1) j 0 : ℝ) ≤ M * ℓ ∧
      DaughterSkippedBad u t j (δ * ℓ)}) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => (not_lt_of_ge bot_le h).elim, fun η hη => ?_⟩
  obtain ⟨ρ, hρ, hρη⟩ := exists_between hη
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    eventually_ordinary_skippedDaughter_error hq hθ hε hM hδ hρ] with ℓ hℓ h
  refine (measure_ordinary_skippedDaughter_at_history_stop_le hq hℓ
    (isHistoryStop_retainedSplitSlot layerAlgorithm (K ℓ) a bit) ?_).trans_lt hρη
  intro m _ t slot hm hlo hhi
  exact (h (m := m) (t := t) (slot := slot) hm hlo hhi).le

/-- The probability of a skipped-prefix error anywhere in a finite row
of retained ordinary daughters vanishes on the compact size range. -/
theorem tendsto_ordinary_retainedSplit_row_skipped_error
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    (K : ℕ → ℕ) {I : Type*} [Fintype I] (address : I → List Bool) (bit : I → Bool)
    {ε M δ : ℝ} (hε : 0 < ε) (hM : 0 < M) (hδ : 0 < δ) :
    Tendsto (fun ℓ => boltzmannLaw q ℓ {u | ∃ i t j,
      RetainedSplitSlot layerAlgorithm (K ℓ) (address i) (bit i) u (t + 1) j ∧
      ε * ℓ ≤ daughterHalfPerim u (t + 1) j 0 ∧
      (daughterHalfPerim u (t + 1) j 0 : ℝ) ≤ M * ℓ ∧
      DaughterSkippedBad u t j (δ * ℓ)}) atTop (𝓝 0) := by
  convert tendsto_measure_finite_restart_errors (boltzmannLaw q)
    (fun ℓ i => {u | ∃ t j, RetainedSplitSlot layerAlgorithm (K ℓ) (address i) (bit i) u (t + 1) j ∧
      ε * ℓ ≤ daughterHalfPerim u (t + 1) j 0 ∧
      (daughterHalfPerim u (t + 1) j 0 : ℝ) ≤ M * ℓ ∧
      DaughterSkippedBad u t j (δ * ℓ)})
    (fun i => tendsto_ordinary_retainedSplit_skipped_error hq hθ K (address i) (bit i) hε hM hδ) using 4
  ext u
  simp only [mem_ofPred_eq, mem_iUnion]

end GrowthFragmentationMartingales.T68R
