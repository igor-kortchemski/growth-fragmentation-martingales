/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.OrdinaryInputCoupling
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitGlue

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles K4InverseSampling
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

private structure PointedMapCode where
  perimeter : ℕ
  cls : allMapClasses perimeter
  vertex : (Quotient.out cls.val).Vertex

private noncomputable def PointedMapCode.map (z : PointedMapCode) : PMap :=
  ⟨Quotient.out z.cls.val, z.vertex⟩

private instance : Countable PointedMapCode := by
  let : ∀ p : ℕ, Countable (allMapClasses p) := countable_allMapClasses
  let h (z : Σ p : ℕ, allMapClasses p) : Finite (Quotient.out z.2.val).Vertex := by
    let : Finite (Quotient.out z.2.val).Dart := allMapClasses_out_finite _
    exact inferInstanceAs (Finite (Quotient _))
  let : ∀ z : Σ p : ℕ, allMapClasses p, Finite (Quotient.out z.2.val).Vertex := h
  let f (z : PointedMapCode) := (⟨⟨z.perimeter,z.cls⟩,z.vertex⟩ :
    Σ w : (Σ p : ℕ, allMapClasses p), (Quotient.out w.2.val).Vertex)
  apply Function.Injective.countable (f := f)
  rintro ⟨p,x,v⟩ ⟨l,y,w⟩ he
  cases he
  rfl

private instance : MeasurableSpace PointedMapCode := ⊤

private instance : DiscreteMeasurableSpace PointedMapCode := ⟨fun _ => trivial⟩

private noncomputable def pointedCodeLaw (q : ℕ → NNReal) (p : ℕ) : Measure PointedMapCode :=
  Measure.sum (fun x : allMapClasses p => Measure.sum (fun v : (Quotient.out x.val).Vertex =>
    ((Quotient.out x.val).weight q / partWpt q p) • Measure.dirac ⟨p,x,v⟩))

private theorem pointedCodeLaw_map (q : ℕ → NNReal) (p : ℕ) :
    (pointedCodeLaw q p).map PointedMapCode.map = pointedBoltzmannLaw q p := by
  have hm : Measurable PointedMapCode.map := measurable_from_top
  unfold pointedCodeLaw pointedBoltzmannLaw
  rw [Measure.map_sum hm.aemeasurable]
  congr 1
  funext x
  rw [Measure.map_sum hm.aemeasurable]
  congr 1
  funext v
  rw [Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm]
  rfl

/-- The peeling-time limit for pointed maps admits a Skorokhod coupling
that retains the full maps and the limiting input. -/
theorem exists_pointed_input_coupling {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Ω → Path}
    (p : ℕ → ℕ) (hp : ∀ n, 0 < p n) (a : ℕ → ℝ≥0)
    (h : TendstoInLaw atTop (fun n => pointedBoltzmannLaw q (p n))
      (fun n m => meshPath (a n) (fun i => (layerAlgorithm.perimPointed m i : ℝ) / p n)) ν X) :
    ∃ μ : Measure (unitInterval × Ω), IsProbabilityMeasure μ ∧ MeasurePreserving Prod.snd μ ν ∧
      ∃ m : ℕ → unitInterval × Ω → PMap,
        (∀ n, Measurable (m n)) ∧ (∀ n, μ.map (m n) = pointedBoltzmannLaw q (p n)) ∧
          ∀ᵐ w ∂μ, J1Tendsto
            (fun n => meshPath (a n) (fun i => (layerAlgorithm.perimPointed (m n w) i : ℝ) / p n))
            (X w.2) := by
  let μ n := pointedCodeLaw q (p n)
  have fmeas : Measurable PointedMapCode.map := measurable_from_top
  have hmap (n : ℕ) : (μ n).map PointedMapCode.map = pointedBoltzmannLaw q (p n) :=
    pointedCodeLaw_map q (p n)
  let hprob (n : ℕ) : IsProbabilityMeasure (μ n) := by
    constructor
    have H := Measure.map_apply fmeas (μ := μ n) MeasurableSet.univ
    rw [hmap n,preimage_univ] at H
    exact H.symm.trans (N12.pointedBoltzmannLaw_prob q (hp n) (partWpt_pos hq (hp n))
      (partWpt_ne_top hq (hp n)).lt_top).measure_univ
  let : ∀ n, IsProbabilityMeasure (μ n) := hprob
  let : Nonempty PointedMapCode := nonempty_of_isProbabilityMeasure (μ 0)
  let Y n m := meshPath (a n) (fun i => (layerAlgorithm.perimPointed m i : ℝ) / p n)
  have hL : TendstoInLaw atTop μ (fun n z => Y n z.map) ν X := by
    refine ⟨fun n => ⟨fun _ => measurable_from_top.aemeasurable,aemeasurable_const⟩,
      h.2.1,(fun n => ?_),h.2.2.2.1,?_⟩
    · have H : ∀ᵐ m ∂(μ n).map PointedMapCode.map, IsCadlag (Y n m) :=
        (hmap n).symm ▸ h.2.2.1 n
      exact ae_of_ae_map fmeas.aemeasurable H
    · intro F hF hb hc
      apply (h.2.2.2.2 F hF hb hc).congr
      intro n
      have hY : AEPath ((μ n).map PointedMapCode.map) (Y n) :=
        (hmap n).symm ▸ h.aePath n
      change (∫ m, F (Y n m,()) ∂pointedBoltzmannLaw q (p n)) = ∫ z, F (Y n z.map,()) ∂μ n
      rw [← hmap n]
      exact integral_map (f := fun m => F (Y n m,())) fmeas.aemeasurable
        ((hF.comp_aemeasurable (hY.aemeasurable.prodMk aemeasurable_const)).aestronglyMeasurable)
  obtain ⟨P,hP,hPr,W,hW,hconv⟩ := Lemma17Node.exists_input_driver_coupling hL
  let M n := PointedMapCode.map ∘ W n
  exact ⟨P,hP,hPr,M,fun n => fmeas.comp (hW n).measurable,
    fun n => by rw [← Measure.map_map fmeas (hW n).measurable,(hW n).map_eq,hmap n],hconv⟩

end GrowthFragmentationMartingales.T68
