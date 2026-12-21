/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.RankedFillingLimit
public import GrowthFragmentationMartingales.Proofs.C67.AreaSmoothingLaw
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory Set Filter Topology PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.C67

open ProbabilityTheory in
private theorem infinitePi_map_initial {E : Type*} [MeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P] (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => P)).map (fun v (j : Fin k) => v j.val) =
      Measure.pi (fun _ : Fin k => P) := by
  let η := Measure.infinitePi (fun _ : ℕ => P)
  have he (j : Fin k) : η.map (fun v => v j.val) = P := Measure.infinitePi_map_eval _ _
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ => P) (fun _ => measurable_id)
  have hinj : Function.Injective (Fin.val : Fin k → ℕ) := Fin.val_injective
  have hh := (iIndepFun.precomp hinj hind).map_fun_eq_pi_map
    (fun j => (measurable_pi_apply j.val).aemeasurable)
  change η.map (fun v (j : Fin k) => v j.val) =
    Measure.pi (fun i : Fin k => η.map (fun v => v i.val)) at hh
  simpa only [he] using hh

private theorem finite_mark_tail_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : ProbabilityMeasure ℝ)
    (hS : ∀ᵐ v ∂(S : Measure ℝ), 0 ≤ v) {k : ℕ}
    (a : Ω → Fin k → ℝ) (ha : ∀ j, AEMeasurable (fun w => a w j) μ)
    (han : ∀ w j, 0 ≤ a w j) {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    (μ.prod (Measure.infinitePi (fun _ : ℕ => (S : Measure ℝ))))
      {z | r < ∑ j : Fin k, ENNReal.ofReal (a z.1 j) * ENNReal.ofReal (z.2 j.val)} =
    ∫⁻ w, (weightedVolumeLaw (a w) (fun _ => S) : Measure ℝ) (Ioi r.toReal) ∂μ := by
  let η := Measure.infinitePi (fun _ : ℕ => (S : Measure ℝ))
  have hs : AEMeasurable (fun z : Ω × (ℕ → ℝ) => ∑ j : Fin k,
      ENNReal.ofReal (a z.1 j) * ENNReal.ofReal (z.2 j.val)) (μ.prod η) := by
    refine Finset.aemeasurable_fun_sum _ fun j _ => ?_
    have h₁ : AEMeasurable (fun z : Ω × (ℕ → ℝ) => a z.1 j) (μ.prod η) :=
      (ha j).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have h₂ : Measurable (fun z : Ω × (ℕ → ℝ) => z.2 j.val) :=
      (measurable_pi_apply j.val).comp measurable_snd
    exact h₁.ennreal_ofReal.mul h₂.aemeasurable.ennreal_ofReal

  let E : Set (Ω × (ℕ → ℝ)) := {z | r < ∑ j : Fin k,
    ENNReal.ofReal (a z.1 j) * ENNReal.ofReal (z.2 j.val)}
  have hm : NullMeasurableSet E (μ.prod η) := hs.nullMeasurable measurableSet_Ioi
  rw [Measure.prod_apply₀ hm]
  apply lintegral_congr
  intro w
  let J (v : Fin k → ℝ) : ℝ := ∑ j, a w j * v j
  have hJ : Measurable J := by unfold J; fun_prop
  have hEval : Measurable (fun v : ℕ → ℝ => fun j : Fin k => v j.val) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply j.val
  change η (Prod.mk w ⁻¹' E) =
    ((Measure.pi (fun _ : Fin k => (S : Measure ℝ))).map J) (Ioi r.toReal)
  rw [Measure.map_apply hJ measurableSet_Ioi, ← infinitePi_map_initial (S : Measure ℝ) k,
    Measure.map_apply hEval (hJ measurableSet_Ioi)]
  have he (j : Fin k) : ∀ᵐ v ∂η, 0 ≤ v j.val := by
    apply (ae_map_iff (measurable_pi_apply j.val).aemeasurable measurableSet_Ici).mp
    rwa [Measure.infinitePi_map_eval]
  apply measure_congr
  filter_upwards [ae_all_iff.mpr he] with v hv
  apply propext
  change (r < ∑ j : Fin k, ENNReal.ofReal (a w j) * ENNReal.ofReal (v j.val)) ↔
    r.toReal < ∑ j : Fin k, a w j * (v j.val)
  simp_rw [← ENNReal.ofReal_mul (han w _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (han w j) (hv j)),
    ← ENNReal.toReal_lt_toReal hr ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ => mul_nonneg (han w j) (hv j))]

private theorem measure_tsum_tail_le_of_horizons {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (τ V : Ω → ℕ → ℝ≥0∞) (r b : ℝ≥0∞)
    (hz : ∀ᵐ w ∂μ, ∀ j, τ w j = ⊤ → V w j = 0)
    (h : ∀ (T k : ℕ), μ {w | r < ∑ i ∈ Finset.range k,
      if τ w i < (T : ℝ≥0∞) then V w i else 0} ≤ b) :
    μ {w | r < ∑' j, V w j} ≤ b := by
  apply measure_tsum_tail_le_of_finset μ V r b
  intro F
  let k := (F.sup id) + 1
  have hk : F ⊆ Finset.range k := fun j hj =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  let E (T : ℕ) : Set Ω := {w | r < ∑ i ∈ Finset.range k,
    if τ w i < (T : ℝ≥0∞) then V w i else 0}
  have hm : Monotone E := by
    intro T T' hTT' w hw
    change r < ∑ i ∈ Finset.range k, (if τ w i < (T : ℝ≥0∞) then V w i else 0) at hw
    change r < ∑ i ∈ Finset.range k, (if τ w i < (T' : ℝ≥0∞) then V w i else 0)
    refine lt_of_lt_of_le hw (Finset.sum_le_sum fun i _ => ?_)
    by_cases hlt : τ w i < (T : ℝ≥0∞)
    · rw [ite_eq_left hlt, ite_eq_left (hlt.trans_le (by exact_mod_cast hTT'))]
    · rw [ite_eq_right hlt]
      exact zero_le
  have hsub : ∀ᵐ w ∂μ, w ∈ {w | r < ∑ i ∈ F, V w i} → w ∈ ⋃ T, E T := by
    filter_upwards [hz] with w hw hlt
    have hh (i : Fin k) : ∀ᶠ T : ℕ in atTop,
        (if τ w i.val < (T : ℝ≥0∞) then V w i.val else 0) = V w i.val := by
      by_cases hfin : τ w i.val = ⊤
      · simp [hw _ hfin]
      · filter_upwards [ENNReal.tendsto_nat_nhds_top.eventually
          (Ioi_mem_nhds (lt_top_iff_ne_top.mpr hfin))] with T hT
        exact ite_eq_left hT
    obtain ⟨T, hT⟩ := (eventually_all.mpr hh).exists
    apply mem_iUnion.mpr
    refine ⟨T, ?_⟩
    change r < ∑ i ∈ Finset.range k, (if τ w i < (T : ℝ≥0∞) then V w i else 0)
    rw [show (∑ i ∈ Finset.range k, if τ w i < (T : ℝ≥0∞) then V w i else 0) =
      ∑ i ∈ Finset.range k, V w i from Finset.sum_congr rfl fun i hi => hT ⟨i, Finset.mem_range.mp hi⟩]
    exact lt_of_lt_of_le hlt (Finset.sum_le_sum_of_subset_of_nonneg hk (fun _ _ _ => zero_le))
  exact (measure_mono_ae hsub).trans ((hm.measure_iUnion).trans_le (iSup_le fun T => h T k))

/-- The area tail bound follows by first allowing all times in each finite
rank set and then increasing the finite rank set. -/
theorem smoothing_tail_of_ranked_volume_tails {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → Path} (hZ : AEPath μ Z)
    {β : ℝ} (hβ : 0 < β) (S : ProbabilityMeasure ℝ) (hS : ∀ᵐ v ∂(S : Measure ℝ), 0 ≤ v)
    {W : Ω → ℕ → ℝ≥0∞} (hW : ∀ j, Measurable fun w => W w j)
    (hsize : ∀ᵐ w ∂μ, ∀ j, W w j = ENNReal.ofReal (negJumpSize (Z w) j ^ β))
    (hbound : ∀ (T : ℝ≥0) (k : ℕ) (r : ℝ),
      (∫⁻ w, (weightedVolumeLaw (fun i : Fin k =>
        rankedHorizonWeight β T (CadlagPath.ofFun (Z w)) i.val) (fun _ => S) :
          Measure ℝ) (Ioi r) ∂μ) ≤ (S : Measure ℝ) (Ioi r)) (r : ℝ≥0∞) :
    areaSmoothingLaw μ W ((S : Measure ℝ).map ENNReal.ofReal) (Ioi r) ≤
      ((S : Measure ℝ).map ENNReal.ofReal) (Ioi r) := by
  classical
  by_cases hr : r = ⊤
  · simp [hr]
  let η := Measure.infinitePi (fun _ : ℕ => (S : Measure ℝ))
  let B := μ.prod η
  let f (z : Ω × (ℕ → ℝ≥0∞)) := ∑' j, W z.1 j * z.2 j
  have hf : Measurable f := Measurable.tsum fun j =>
    ((hW j).comp measurable_fst).mul ((measurable_pi_apply j).comp measurable_snd)
  let m (v : ℕ → ℝ) (j : ℕ) := ENNReal.ofReal (v j)
  have hm : Measurable m := measurable_pi_iff.mpr fun j =>
    ENNReal.measurable_ofReal.comp (measurable_pi_apply j)
  have he : η.map m = Measure.infinitePi (fun _ : ℕ => (S : Measure ℝ).map ENNReal.ofReal) :=
    Measure.infinitePi_map_pi _ (fun _ => ENNReal.measurable_ofReal)
  have hB : B.map (fun z => (z.1, m z.2)) = μ.prod (η.map m) := by
    have hh := Measure.map_prod_map μ η (measurable_id (α := Ω)) hm
    rw [Measure.map_id] at hh
    exact hh.symm
  let v (z : Ω × (ℕ → ℝ)) (j : ℕ) := W z.1 j * ENNReal.ofReal (z.2 j)
  have hv : Measurable (fun z => ∑' j, v z j) := hf.comp (measurable_id.prodMap hm)
  have hR : ((S : Measure ℝ).map ENNReal.ofReal) (Ioi r) = (S : Measure ℝ) (Ioi r.toReal) := by
    rw [Measure.map_apply ENNReal.measurable_ofReal measurableSet_Ioi]
    apply measure_congr
    filter_upwards [hS] with x hx
    apply propext
    change (r < ENNReal.ofReal x) ↔ r.toReal < x
    rw [← ENNReal.toReal_lt_toReal hr ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx]
  have hmap : Measurable (fun z : Ω × (ℕ → ℝ) => (z.1, m z.2)) :=
    measurable_id.prodMap hm
  rw [areaSmoothingLaw, hR, ← he, ← hB]
  change ((B.map (fun z => (z.1, m z.2))).map f) (Ioi r) ≤ _
  rw [Measure.map_map hf hmap]
  change (B.map (fun z => ∑' j, v z j)) (Ioi r) ≤ _
  rw [Measure.map_apply hv measurableSet_Ioi]
  let τ (z : Ω × (ℕ → ℝ)) (j : ℕ) := negJumpTime (Z z.1) j
  have hsize' : ∀ᵐ z ∂B, ∀ j, W z.1 j = ENNReal.ofReal (negJumpSize (Z z.1) j ^ β) :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := η)).ae hsize
  have hcad' : ∀ᵐ z ∂B, ⇑(CadlagPath.ofFun (Z z.1)) = Z z.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := η)).ae hZ.ofFun_ae_eq
  refine measure_tsum_tail_le_of_horizons B τ v r _ ?_ ?_
  · filter_upwards [hsize'] with z hz j hj
    have hu : ¬ ∃ s, IsRankedNegJump (Z z.1) j s := fun ⟨s, hs⟩ =>
      (N6.negJumpTime_ne_top_iff.mpr ⟨s, hs⟩) hj
    simp [v, hz j, N20.negJumpSize_eq_zero_of_unranked hu, Real.zero_rpow hβ.ne']
  · intro T k
    let a (w : Ω) (j : Fin k) := rankedHorizonWeight β (T : ℝ≥0) (CadlagPath.ofFun (Z w)) j.val
    have ha (j : Fin k) : AEMeasurable (fun w => a w j) μ :=
      (measurable_rankedHorizonWeight hβ.le _ _).comp_aemeasurable hZ.aemeasurable_ofFun
    have han (w : Ω) (j : Fin k) : 0 ≤ a w j := by
      unfold a rankedHorizonWeight
      split_ifs
      · rcases N20.negJumpSize_eq_zero_or_pos (CadlagPath.ofFun (Z w)) j.val with h | h
        · rw [h, Real.zero_rpow hβ.ne']
        · exact Real.rpow_nonneg h.le _
      · exact le_rfl
    have hh := finite_mark_tail_eq μ S hS a ha han hr
    refine le_trans (le_of_eq ?_) ((hh.trans_le (hbound (T : ℝ≥0) k r.toReal)))
    apply measure_congr
    filter_upwards [hsize', hcad'] with z hz hc
    apply propext
    rw [← Fin.sum_univ_eq_sum_range]
    suffices heq : (∑ j : Fin k, if τ z j.val < (T : ℝ≥0∞) then v z j.val else 0) =
        ∑ j : Fin k, ENNReal.ofReal (a z.1 j) * ENNReal.ofReal (z.2 j.val) by rw [heq]
    apply Finset.sum_congr rfl
    intro j _
    unfold a rankedHorizonWeight τ v
    rw [hc]
    rw [apply_ite ENNReal.ofReal, apply_ite (fun x => x * ENNReal.ofReal (z.2 j.val)),
      ENNReal.ofReal_zero, zero_mul, hz j.val]
    congr 1

end GrowthFragmentationMartingales.C67
