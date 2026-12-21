/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.DaughterWindow
public import GrowthFragmentationMartingales.Proofs.Proposition6_6
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitGlue
public import PlanarMapsGrowthFragmentations.Paths.InverseSamplingClockBasic

public section

open Filter MeasureTheory Set PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.T68W

open T68 K4InverseSampling

/-- A root peeling-time limit yields a coupling of the exact conditional
daughter perimeter paths, even when the birth histories vary with scale. -/
theorem exists_ordinary_daughter_scaling_coupling
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (m : ℕ → BMap) [∀ n, Finite (m n).Dart]
    (ℓ birth slot : ℕ → ℕ) (hℓ : ∀ n, 0 < ℓ n)
    (hpos : ∀ n, boltzmannLaw q (ℓ n)
      {u | (layerAlgorithm.explore (m n) (birth n)).Same (layerAlgorithm.explore u (birth n))} ≠ 0)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Ω → Path} (a : ℕ → ℝ≥0)
    (hp : ∀ n, 0 < daughterHalfPerim (m n) (birth n) (slot n) 0)
    (h : let p n := daughterHalfPerim (m n) (birth n) (slot n) 0
      TendstoInLaw atTop (fun n => boltzmannLaw q (p n))
        (fun n u => meshPath (a n) (fun i => (layerAlgorithm.perimLargest u i : ℝ) / p n))
        ν X) :
    let p n := daughterHalfPerim (m n) (birth n) (slot n) 0
    ∃ μ : Measure (unitInterval × Ω), IsProbabilityMeasure μ ∧ MeasurePreserving Prod.snd μ ν ∧
      ∃ V : ℕ → unitInterval × Ω → ℕ → ℕ,
        (∀ n, MeasurePreserving (V n) μ
          ((daughterConditionalLaw q (ℓ n) (m n) (birth n)).map
            (fun u i => daughterPerim u (birth n) (slot n) i))) ∧
        ∀ᵐ w ∂μ, J1Tendsto (fun n => meshPath (a n) (fun i => (V n w i : ℝ) / p n)) (X w.2) := by
  dsimp only at h ⊢
  let p n := daughterHalfPerim (m n) (birth n) (slot n) 0
  let G (u : BMap) i := layerAlgorithm.perimLargest u i
  let η n := (boltzmannLaw q (p n)).map G
  let Y (n : ℕ) (z : ℕ → ℕ) := meshPath (a n) (fun i => (z i : ℝ) / p n)
  have hG (n : ℕ) : AEMeasurable G (boltzmannLaw q (p n)) := aemeasurable_pi_iff.mpr
    (P66.aemeasurable_perimLargest layerAlgorithm_exhaustive (p n))
  let (n : ℕ) : IsProbabilityMeasure (boltzmannLaw q (p n)) :=
    P64.isProbabilityMeasure_boltzmannLaw hq (hp n)
  let (n : ℕ) : IsProbabilityMeasure (η n) := (Measure.isProbabilityMeasure_map_iff (hG n)).mpr inferInstance
  have hm (n : ℕ) (t : ℝ≥0) : Measurable (fun z => Y n z t) :=
    (measurable_of_countable (fun k : ℕ => (k : ℝ) / p n)).comp (measurable_pi_apply ⌊a n*t⌋₊)
  have hL : TendstoInLaw atTop η Y ν X := by
    refine ⟨fun n => ⟨fun t => (hm n t).aemeasurable,aemeasurable_const⟩,
      h.2.1,fun n => ae_of_all _ (fun z => ?_),h.2.2.2.1,?_⟩
    · exact K4Clocks.isCadlag_natFloorPath (a n : ℝ) (a n).2 (fun i => (z i : ℝ) / p n)
    · intro F hF hb hc
      apply (h.2.2.2.2 F hF hb hc).congr
      intro n
      symm
      exact integral_map (hG n) ((hF.comp ((measurable_pi_iff.mpr (hm n)).prodMk
        measurable_const)).aestronglyMeasurable)
  obtain ⟨μ,hμ,hν,V,hV,hconv⟩ := Lemma17Node.exists_input_driver_coupling hL
  refine ⟨μ,hμ,hν,V,fun n => ?_,hconv⟩
  rw [daughterConditionalLaw_map_perim hq (hℓ n) (hpos n) (hp n)]
  exact hV n

/-- The conditional daughter scaling coupling with the peeling-time
limit of Proposition 6.6. -/
theorem exists_ordinary_daughter_scaling_coupling_of_peeling
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (m : ℕ → BMap) [∀ n, Finite (m n).Dart]
    (ℓ birth slot : ℕ → ℕ) (hℓ : ∀ n, 0 < ℓ n)
    (hpos : ∀ n, boltzmannLaw q (ℓ n)
      {u | (layerAlgorithm.explore (m n) (birth n)).Same (layerAlgorithm.explore u (birth n))} ≠ 0)
    (hp : ∀ n, 0 < daughterHalfPerim (m n) (birth n) (slot n) 0)
    (hpInf : Tendsto (fun n => daughterHalfPerim (m n) (birth n) (slot n) 0) atTop atTop)
    {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hup : cp.IsShiftOf cL (θ+3/2)) (hdown : cm.IsShiftOf cL (θ+1/2))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {ν : Measure Ω} {X : Ω → Path} {ζ : Ω → ℝ≥0∞} (hX : IsDriver cL X ζ ν)
    {Ωp : Type} [MeasurableSpace Ωp] {νp : Measure Ωp} {Xp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hXp : IsDriver cp Xp ζp νp)
    {Ωm : Type} [MeasurableSpace Ωm] {νm : Measure Ωm} {Xm : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hXm : IsDriver cm Xm ζm νm) :
    let p n := daughterHalfPerim (m n) (birth n) (slot n) 0
    ∃ μ : Measure (unitInterval × Ω), IsProbabilityMeasure μ ∧ MeasurePreserving Prod.snd μ ν ∧
      ∃ V : ℕ → unitInterval × Ω → ℕ → ℕ,
        (∀ n, MeasurePreserving (V n) μ
          ((daughterConditionalLaw q (ℓ n) (m n) (birth n)).map
            (fun u i => daughterPerim u (birth n) (slot n) i))) ∧
        ∀ᵐ w ∂μ, J1Tendsto
          (fun n => meshPath (Real.toNNReal ((p n : ℝ) ^ θ))
            (fun i => (V n w i : ℝ) / p n))
          (fun t => cellProcess (-θ) 1 (X w.2) (ζ w.2) (Real.toNNReal (cq c θ * t))) := by
  dsimp only
  let : IsProbabilityMeasure ν := hX.isProbabilityMeasure
  refine exists_ordinary_daughter_scaling_coupling hq m ℓ birth slot hℓ hpos (ν := ν)
    (X := fun w t => cellProcess (-θ) 1 (X w) (ζ w) (Real.toNNReal (cq c θ * t)))
    (fun n => Real.toNNReal ((daughterHalfPerim (m n) (birth n) (slot n) 0 : ℝ) ^ θ)) hp ?_
  have h := (proposition6_6_proof q c γ θ hq cL hL cp cm hup hdown layerAlgorithm
    layerAlgorithm_exhaustive Ω ν X ζ hX Ωp νp Xp ζp hXp Ωm νm Xm ζm hXm).2.1
  have H := h.comp_tendsto hpInf
  let p n := daughterHalfPerim (m n) (birth n) (slot n) 0
  have he : (fun n (u : BMap) => meshPath (Real.toNNReal ((p n : ℝ)^θ))
        (fun i => (layerAlgorithm.perimLargest u i : ℝ) / p n)) =
      (fun n (u : BMap) (t : ℝ≥0) =>
        (layerAlgorithm.perimLargest u ⌊(p n : ℝ)^θ * (t : ℝ)⌋₊ : ℝ) / p n) := by
    funext n u t
    change (layerAlgorithm.perimLargest u
        ⌊(((Real.toNNReal ((p n : ℝ)^θ)) * t : ℝ≥0) : ℝ)⌋₊ : ℝ) / p n =
      (layerAlgorithm.perimLargest u ⌊(p n : ℝ)^θ * (t : ℝ)⌋₊ : ℝ) / p n
    rw [NNReal.coe_mul,Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  change TendstoInLaw atTop (fun n => boltzmannLaw q (p n))
    (fun n u => meshPath (Real.toNNReal ((p n : ℝ)^θ))
      (fun i => (layerAlgorithm.perimLargest u i : ℝ) / p n))
    ν (fun w t => cellProcess (-θ) 1 (X w) (ζ w) (Real.toNNReal (cq c θ * t)))
  rw [he]
  exact H

end GrowthFragmentationMartingales.T68W
