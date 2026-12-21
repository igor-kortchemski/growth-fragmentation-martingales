/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.RandomRestartClock
public import PlanarMapsGrowthFragmentations.Proofs.Proposition12Coupling

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations Topology
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

private theorem lift_observation_ae {C S Ω : Type*}
    [MeasurableSpace C] [MeasurableSpace S] [MeasurableSpace Ω]
    [TopologicalSpace S] [TopologicalSpace.MetrizableSpace S]
    [BorelSpace S] [SecondCountableTopology S]
    {μ : Measure C} {P : Measure Ω}
    {f : C → S} (hf : AEMeasurable f μ)
    {X : Ω → C} {Y : Ω → S} (hX : Measurable X) (hY : Measurable Y)
    (h : P.map (fun w => (X w, Y w)) = μ.map (fun c => (c, f c))) :
    MeasurePreserving X P μ ∧ ∀ᵐ w ∂P, Y w = f (X w) := by
  have hf' : AEMeasurable (fun c => (c, f c)) μ := aemeasurable_id.prodMk hf
  have hmap : P.map X = μ := by
    have H := congrArg (Measure.map Prod.fst) h
    rw [Measure.map_map measurable_fst (hX.prodMk hY),
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        hf'] at H
    simpa only [Function.comp_def, Measure.map_id'] using H
  let g := hf.mk f
  have hset : MeasurableSet {z : C × S | z.2 = g z.1} :=
    measurableSet_eq_fun measurable_snd (hf.measurable_mk.comp measurable_fst)
  have he := (ae_map_iff hf' hset).2 hf.ae_eq_mk
  rw [← h] at he
  have hpres : MeasurePreserving X P μ := ⟨hX, hmap⟩
  refine ⟨hpres, ?_⟩
  filter_upwards [(ae_map_iff (hX.prodMk hY).aemeasurable hset).1 he,
    hpres.quasiMeasurePreserving.ae hf.ae_eq_mk] with w h₁ h₂
  exact h₁.trans h₂.symm

/-- A joint path representation keeps both input carriers. A real mark
can record a vanishing clock error simultaneously with the peeling path. -/
theorem exists_restart_input_coupling_with_mark
    {C D : Type} [MeasurableSpace C] [StandardBorelSpace C]
    [MeasurableSpace D] [StandardBorelSpace D]
    {μ : ℕ → Measure C} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure D} [IsProbabilityMeasure ν]
    {Y : ℕ → C → Path} {S : ℕ → C → ℝ} {Z : D → Path} {R : D → ℝ}
    (h : TendstoInLawJoint atTop μ Y S ν Z R) :
    let P := (volume : Measure unitInterval).prod (volume : Measure unitInterval)
    ∃ (X : ℕ → unitInterval × unitInterval → C) (L : unitInterval × unitInterval → D),
      (∀ n, MeasurePreserving (X n) P (μ n)) ∧ MeasurePreserving L P ν ∧
      ∀ᵐ w ∂P, J1Tendsto (fun n => Y n (X n w)) (Z (L w)) ∧
        Tendsto (fun n => S n (X n w)) atTop (𝓝 (R (L w))) := by
  intro P
  let f n := pairPath (Y n) (S n)
  let g := pairPath Z R
  have hf n : AEMeasurable (f n) (μ n) := (h.aePath n).aemeasurable_pairPath (h.aemeasurable_mark n)
  have hg : AEMeasurable g ν := h.aePath_limit.aemeasurable_pairPath h.aemeasurable_mark_limit
  let J (n : ℕ) := ProbabilityMeasure.map ⟨μ n, inferInstance⟩ (fun c => (c, f n c))
  let Q := ProbabilityMeasure.map ⟨ν, inferInstance⟩ (fun d => (d, g d))
  have hJ (n) : ProbabilityMeasure.map (J n) Prod.snd = jointLaw (μ n) (Y n) (S n) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((μ n).map (fun c => (c, f n c))).map Prod.snd = _
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (show AEMeasurable (fun c => (c, f n c)) (μ n) from aemeasurable_id.prodMk (hf n))]
    rfl
  have hQ : ProbabilityMeasure.map Q Prod.snd = jointLaw ν Z R := by
    apply ProbabilityMeasure.toMeasure_injective
    change (ν.map (fun d => (d, g d))).map Prod.snd = _
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (show AEMeasurable (fun d => (d, g d)) ν from aemeasurable_id.prodMk hg)]
    rfl
  have H := h.tendsto_jointLaw
  simp_rw [← hJ, ← hQ] at H
  obtain ⟨X, L, U, V, hX, hL, hU, hV, hXu, hLv, hlim⟩ :=
    Proposition12Node.exists_joint_observation_representation J Q H
  have hx n := lift_observation_ae (hf n) (hX n) (hU n) (hXu n)
  have hl := lift_observation_ae hg hL hV hLv
  refine ⟨X, L, fun n => (hx n).1, hl.1, ?_⟩
  have hEq n := (hx n).2.and ((hx n).1.quasiMeasurePreserving.ae (h.aePath n).ofFun_ae_eq)
  have hEq' := hl.2.and (hl.1.quasiMeasurePreserving.ae h.aePath_limit.ofFun_ae_eq)
  filter_upwards [hlim, ae_all_iff.mpr hEq, hEq'] with w hw h₁ h₂
  have hp := CadlagPath.tendsto_nhds_iff_j1Tendsto.1 ((continuous_fst.tendsto _).comp hw)
  have hs := (continuous_snd.tendsto _).comp hw
  have h₃ (n) : (U n w).1.toFun = Y n (X n w) :=
    (congrArg (fun z : CadlagPath ℝ × ℝ => (z.1 : Path)) (h₁ n).1).trans (h₁ n).2
  have h₄ : (V w).1.toFun = Z (L w) :=
    (congrArg (fun z : CadlagPath ℝ × ℝ => (z.1 : Path)) h₂.1).trans h₂.2
  refine ⟨?_, ?_⟩
  · change J1Tendsto (fun n => (U n w).1.toFun) (V w).1.toFun at hp
    simpa only [h₃, h₄] using hp
  · change Tendsto (fun n => (U n w).2) atTop (𝓝 (V w).2) at hs
    have h₅ (n) : (U n w).2 = S n (X n w) := congrArg Prod.snd (h₁ n).1
    have h₆ : (V w).2 = R (L w) := congrArg Prod.snd h₂.1
    simpa only [h₅, h₆] using hs

end GrowthFragmentationMartingales.T68W
