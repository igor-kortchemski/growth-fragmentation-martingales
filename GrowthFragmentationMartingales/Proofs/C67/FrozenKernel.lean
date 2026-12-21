/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.MovingVolume

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace GrowthFragmentationMartingales.C67

/-- Selecting distinct coordinates of independent marks gives the product
of their own marginal laws. -/
theorem pi_map_embedding {I J : Type*} [Fintype I] [Fintype J] {E : Type*}
    [MeasurableSpace E] (e : I ↪ J) (P : J → Measure E)
    [∀ j, IsProbabilityMeasure (P j)] :
    (Measure.pi P).map (fun v i => v (e i)) = Measure.pi (fun i => P (e i)) := by
  classical
  let R := Set.range e
  let : Fintype R := Subtype.fintype (· ∈ R)
  let er : I ≃ R := Equiv.ofInjective e e.injective
  have hp := measurePreserving_piEquivPiSubtypeProd P (· ∈ R)
  have hf := (measurePreserving_fst (μ := Measure.pi (fun j : R => P j.val))
    (ν := Measure.pi (fun j : {j // j ∉ R} => P j.val))).comp hp
  have hr := measurePreserving_piCongrLeft (fun i : I => P (er i).val) er.symm
  have hP : (fun r : R => P (er (er.symm r)).val) = fun r : R => P r.val := by
    funext r
    rw [er.apply_symm_apply]
  rw [hP] at hr
  have he :
      ((MeasurableEquiv.piCongrLeft (fun _ => E) er.symm) ∘
        Prod.fst ∘ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => E) (· ∈ R))) =
          (fun v i => v (e i)) := by
    funext v i
    simp [Function.comp_def, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, er]
    rfl
  rw [← he]
  exact (hr.comp hf).map_eq

/-- Reindexing independent filling slots leaves the weighted sum law unchanged. -/
theorem weightedVolumeLaw_reindex {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J)
    (P : J → ProbabilityMeasure ℝ) (a : J → ℝ) :
    weightedVolumeLaw (a ∘ e) (P ∘ e) = weightedVolumeLaw a P := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((Measure.pi (fun i => (P (e i) : Measure ℝ))).map
    (fun z : I → ℝ => ∑ i, a (e i) * z i)) =
    (Measure.pi (fun j => (P j : Measure ℝ))).map (fun z : J → ℝ => ∑ j, a j * z j)
  have he : Measurable (fun z : J → ℝ => fun i => z (e i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
  have hm : Measurable (fun z : I → ℝ => ∑ i, a (e i) * z i) := by fun_prop
  have hπ : (Measure.pi (fun j => (P j : Measure ℝ))).map (fun z i => z (e i)) =
      Measure.pi (fun i => (P (e i) : Measure ℝ)) :=
    pi_map_embedding e.toEmbedding (fun j => (P j : Measure ℝ))
  rw [← hπ, Measure.map_map hm he]
  congr 1
  funext z
  exact e.sum_comp (fun j => a j * z j)

/-- The selected part of a nonnegative weighted sum is stochastically
dominated by the full sum. -/
theorem weightedVolumeLaw_tail_le_of_embedding {I J : Type*} [Fintype I] [Fintype J]
    (e : I ↪ J) (P : J → ProbabilityMeasure ℝ)
    (hP : ∀ j, ∀ᵐ v ∂(P j : Measure ℝ), 0 ≤ v) (a : J → ℝ)
    (ha : ∀ j, 0 ≤ a j) (r : ℝ) :
    (weightedVolumeLaw (a ∘ e) (P ∘ e) : Measure ℝ) (Ioi r) ≤
      (weightedVolumeLaw a P : Measure ℝ) (Ioi r) := by
  classical
  let π := Measure.pi (fun j => (P j : Measure ℝ))
  have hm₁ : Measurable (fun v : I → ℝ => ∑ i, a (e i) * v i) := by fun_prop
  have hm₂ : Measurable (fun v : J → ℝ => ∑ j, a j * v j) := by fun_prop
  have he : Measurable (fun v : J → ℝ => fun i => v (e i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
  change ((Measure.pi (fun i => (P (e i) : Measure ℝ))).map
    (fun v : I → ℝ => ∑ i, a (e i) * v i)) (Ioi r) ≤
    (π.map fun v : J → ℝ => ∑ j, a j * v j) (Ioi r)
  rw [← pi_map_embedding e (fun j => (P j : Measure ℝ)), Measure.map_map hm₁ he,
    Measure.map_apply (hm₁.comp he) measurableSet_Ioi, Measure.map_apply hm₂ measurableSet_Ioi]
  have hv : ∀ᵐ v ∂π, ∀ j, 0 ≤ v j :=
    ae_all_iff.mpr fun j => (Measure.quasiMeasurePreserving_eval _ j).ae (hP j)
  apply measure_mono_ae
  filter_upwards [hv] with v hv'
  intro h
  change r < ∑ i, a (e i) * v (e i) at h
  change r < ∑ j, a j * v j
  refine h.trans_le ?_
  calc
    _ = ∑ j ∈ Finset.univ.map e, a j * v j :=
      (Finset.sum_map Finset.univ e (fun j => a j * v j)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
      mul_nonneg (ha j) (hv' j)

/-- Filling kernel for a finite tuple of observed discrete perimeters.
The one-hole law may include the whole disk's normalization. -/
noncomputable def frozenVolumeKernel {N : ℕ} (P : ℕ → ProbabilityMeasure ℝ)
    (code : Fin N → ℕ) : ProbabilityMeasure ℝ :=
  weightedVolumeLaw (fun _ => 1) (fun j => P (code j))

theorem measurable_frozenVolumeKernel_tail {N : ℕ} (P : ℕ → ProbabilityMeasure ℝ) (r : ℝ) :
    Measurable (fun code : Fin N → ℕ => (frozenVolumeKernel P code : Measure ℝ) (Ioi r)) :=
  measurable_of_countable _

/-- Summing a conditional tail estimate over the disjoint history fibres
bounds the mean tail of the kernel by the corresponding whole-volume tail. -/
theorem lintegral_frozenVolumeKernel_tail_le {Ω I : Type*} [MeasurableSpace Ω]
    [Countable I] (μ : Measure Ω) {H : I → Set Ω}
    (hm : ∀ i, MeasurableSet (H i)) (hd : Pairwise fun i j => Disjoint (H i) (H j))
    (hc : ∀ᵐ w ∂μ, w ∈ ⋃ i, H i)
    {C : Type*} {F : Ω → C} (K : C → ℝ≥0∞)
    (code : I → C) (hF : ∀ i, ∀ᵐ w ∂μ.restrict (H i), F w = code i)
    (g : Ω → ℝ≥0∞) (hdom : ∀ i, μ (H i) * K (code i) ≤ ∫⁻ w in H i, g w ∂μ) :
    (∫⁻ w, K (F w) ∂μ) ≤ ∫⁻ w, g w ∂μ := by
  have he : μ.restrict (⋃ i, H i) = μ := Measure.restrict_eq_self_of_ae_mem hc
  calc
    _ = ∑' i, ∫⁻ w in H i, K (F w) ∂μ := by
      rw [← lintegral_iUnion hm hd, he]
    _ ≤ ∑' i, ∫⁻ w in H i, g w ∂μ := by
      apply ENNReal.tsum_le_tsum
      intro i
      rw [lintegral_congr_ae (hF i |>.mono fun w hw => congrArg K hw), lintegral_const,
        Measure.restrict_apply MeasurableSet.univ, univ_inter, mul_comm]
      exact hdom i
    _ = _ := by rw [← lintegral_iUnion hm hd, he]

/-- Average a test of the frontier fillings over a fibre of a countable
perimeter observation. Zero-mass fibres have value zero. -/
noncomputable def perimeterFibreAverage {Ω C : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D : Ω → C) (f : Ω → ℝ≥0∞) (c : C) : ℝ≥0∞ :=
  (μ (D ⁻¹' {c}))⁻¹ * ∫⁻ w in D ⁻¹' {c}, f w ∂μ

/-- If a selected filling tail is bounded by the frontier tail everywhere
on the observed fibre up to a null set, the same bound holds for the fibre
average. No measurable choice of individual holes is required. -/
theorem le_perimeterFibreAverage {Ω C : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (D : Ω → C) (f : Ω → ℝ≥0∞)
    {c : C} (hc : μ (D ⁻¹' {c}) ≠ 0)
    {r : ℝ≥0∞} (h : ∀ᵐ w ∂μ.restrict (D ⁻¹' {c}), r ≤ f w) :
    r ≤ perimeterFibreAverage μ D f c := by
  have hh := lintegral_mono_ae h
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter] at hh
  calc
    r = (μ (D ⁻¹' {c}))⁻¹ * (r * μ (D ⁻¹' {c})) := by
      rw [mul_left_comm, ENNReal.inv_mul_cancel hc (measure_ne_top μ _), mul_one]
    _ ≤ _ := mul_le_mul_right hh _

/-- An observation sampled under the same law visits only positive-mass
fibres almost surely. -/
theorem ae_perimeterFibre_nonzero {Ω Ω' C : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C]
    {μ : Measure Ω} {ν : Measure Ω'} {D : Ω → C} {D' : Ω' → C}
    (hD : Measurable D) (hD' : Measurable D') (heq : ν.map D' = μ.map D) :
    ∀ᵐ w ∂ν, μ (D ⁻¹' {D' w}) ≠ 0 := by
  apply (ae_map_iff (p := fun c => μ (D ⁻¹' {c}) ≠ 0) hD'.aemeasurable
    (Set.to_countable _).measurableSet).mp
  rw [heq]
  have h (c : C) : ∀ᵐ y ∂μ.map D, μ (D ⁻¹' {c}) = 0 → y ≠ c := by
    by_cases hc : μ (D ⁻¹' {c}) = 0
    · have hzero : (μ.map D) {c} = 0 := (Measure.map_apply hD (measurableSet_singleton c)).trans hc
      simp only [hc, true_implies, ae_iff, not_not]
      exact hzero
    · exact ae_of_all _ fun _ he => (hc he).elim
  filter_upwards [ae_all_iff.mpr h] with y hy hn
  exact hy y hn rfl

/-- Transport the frontier tail bound through equality in law of a finite
perimeter observation, by conditioning on its countable fibres. -/
theorem lintegral_perimeterFibreAverage_eq {Ω Ω' C : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace C] [MeasurableSingletonClass C]
    [Countable C] {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure Ω'}
    {D : Ω → C} {D' : Ω' → C}
    (hD : Measurable D) (hD' : Measurable D') (heq : ν.map D' = μ.map D)
    (f : Ω → ℝ≥0∞) :
    (∫⁻ w, perimeterFibreAverage μ D f (D' w) ∂ν) = ∫⁻ w, f w ∂μ := by
  have hm (c : C) : MeasurableSet (D ⁻¹' {c}) := hD (measurableSet_singleton c)
  have hd : Pairwise fun c c' : C => Disjoint (D ⁻¹' {c}) (D ⁻¹' {c'}) := by
    intro c c' hcc
    exact Set.disjoint_left.mpr fun w hw hw' =>
      hcc ((Set.mem_singleton_iff.mp hw).symm.trans (Set.mem_singleton_iff.mp hw'))
  have hu : (⋃ c : C, D ⁻¹' {c}) = univ := by
    ext w
    simp
  have hsum := lintegral_iUnion hm hd f (μ := μ)
  rw [hu, Measure.restrict_univ] at hsum
  rw [← lintegral_map (measurable_of_countable (perimeterFibreAverage μ D f)) hD', heq,
    lintegral_countable', hsum]
  apply tsum_congr
  intro c
  rw [Measure.map_apply hD (measurableSet_singleton _), perimeterFibreAverage]
  by_cases hc : μ (D ⁻¹' {c}) = 0
  · rw [Measure.restrict_eq_zero.mpr hc, lintegral_zero_measure, hc, mul_zero]
  · rw [mul_right_comm, ENNReal.inv_mul_cancel hc (measure_ne_top μ _), one_mul]

/-- Transfer a whole-disk bound to the coupled perimeter space and pass to
the selected filling limits. The selected laws can depend pointwise on the
coupled sequence, as long as they are bounded on its observed fibres. -/
theorem integrated_volume_tail_le_of_fibre_selection {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) {Ωₙ C : ℕ → Type*} [∀ n, MeasurableSpace (Ωₙ n)]
    [∀ n, MeasurableSpace (C n)] [∀ n, MeasurableSingletonClass (C n)] [∀ n, Countable (C n)]
    (μ : ∀ n, Measure (Ωₙ n)) [∀ n, IsFiniteMeasure (μ n)]
    {D : ∀ n, Ωₙ n → C n} {D' : ∀ n, Ω → C n}
    (hD : ∀ n, Measurable (D n)) (hD' : ∀ n, Measurable (D' n))
    (hlaw : ∀ n, ν.map (D' n) = (μ n).map (D n))
    {F : ∀ n, Ωₙ n → ℝ → ℝ≥0∞}
    {V : ℕ → ProbabilityMeasure ℝ} {S : ProbabilityMeasure ℝ}
    (hV : Tendsto V atTop (𝓝 S))
    (hdom : ∀ n r, (∫⁻ v, F n v r ∂μ n) ≤ (V n : Measure ℝ) (Ioi r))
    {Q : Ω → ProbabilityMeasure ℝ} (hQ : ∀ r, Measurable (fun w => (Q w : Measure ℝ) (Ioi r)))
    (hsel : ∀ r, ∀ᵐ w ∂ν, ∃ R : ℕ → ProbabilityMeasure ℝ,
      Tendsto R atTop (𝓝 (Q w)) ∧ ∀ᶠ n in atTop,
        ∀ᵐ v ∂(μ n).restrict ((D n) ⁻¹' {D' n w}),
          (R n : Measure ℝ) (Ioi r) ≤ F n v r) (r : ℝ) :
    (∫⁻ w, (Q w : Measure ℝ) (Ioi r) ∂ν) ≤ (S : Measure ℝ) (Ioi r) := by
  let G (n : ℕ) (w : Ω) (r : ℝ) :=
    perimeterFibreAverage (μ n) (D n) (fun v => F n v r) (D' n w)
  refine integrated_volume_tail_le_of_liminf_test ν (F := G) ?_ ?_ hQ hV ?_ r
  · intro s
    have hc (n : ℕ) := ae_perimeterFibre_nonzero (hD n) (hD' n) (hlaw n)
    filter_upwards [hsel s, ae_all_iff.mpr hc] with w hw hw'
    obtain ⟨R, hR, h⟩ := hw
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hR isOpen_Ioi).trans
      (liminf_le_liminf (h.mono fun n hn => ?_))
    exact le_perimeterFibreAverage (μ n) (D n) (fun v => F n v s) (hw' n) hn
  · intro n s
    exact ((measurable_of_countable (perimeterFibreAverage (μ n) (D n)
      (fun v => F n v s))).comp (hD' n)).aemeasurable
  · intro n s
    change (∫⁻ w, perimeterFibreAverage (μ n) (D n) (fun v => F n v s) (D' n w) ∂ν) ≤ _
    rw [lintegral_perimeterFibreAverage_eq (hD n) (hD' n) (hlaw n)]
    exact hdom n s

end GrowthFragmentationMartingales.C67
