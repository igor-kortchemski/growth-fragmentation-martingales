/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.InfiniteMapCarrier
public import GrowthFragmentationMartingales.Proofs.T68.PointedInputCoupling
public import GrowthFragmentationMartingales.Statements.Section6

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open K4InverseSampling
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68W

open T68

private theorem j1Tendsto_at_positive_indices {E : Type*} [PseudoMetricSpace E]
    {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E} (h : J1Tendsto (fun n => f (n+1)) g)
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) : J1Tendsto (fun n => f (p n)) g := by
  obtain ⟨clock,hclock,hfg⟩ := h
  let k n := p n - 1
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.mpr fun b => (hp.eventually_ge_atTop (b+1)).mono fun _ hb => ?_
    dsimp [k]
    omega
  refine ⟨fun n => clock (k n),?_,fun T => ?_⟩
  · rw [Metric.tendstoUniformly_iff] at hclock ⊢
    exact fun ε hε => hk.eventually (hclock ε hε)
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hk.eventually (Metric.tendstoUniformlyOn_iff.mp (hfg T) ε hε),
      hp.eventually_gt_atTop 0] with n hn hn₀ t ht
    simpa only [k,Nat.sub_add_cancel (Nat.succ_le_iff.mpr hn₀)] using hn t ht
/-- A single seed realizes all positive infinite perimeters and
gives peeling convergence even along perimeters selected on that seed. -/
theorem exists_infinite_peeling_seed_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ+3/2)) (hm : cm.IsShiftOf cL (θ+1/2))
    (U : ℕ → Measure BMap) (hU : ∀ l ≥ 1, IsInfiniteBoltzmann q l (U l))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver cp y ζ μ)
    {ΩL : Type} [MeasurableSpace ΩL] {μL : Measure ΩL} {yL : ΩL → Path} {ζL : ΩL → ℝ≥0∞}
    (hyL : IsDriver cL yL ζL μL)
    {Ωm : Type} [MeasurableSpace Ωm] {μm : Measure Ωm} {ym : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hym : IsDriver cm ym ζm μm) :
    ∃ (P : Measure (unitInterval × Ω)), IsProbabilityMeasure P ∧ MeasurePreserving Prod.snd P μ ∧
      ∃ M : ℕ → unitInterval × Ω → BMap,
        (∀ l > 0, MeasurePreserving (M l) P ((U) l)) ∧
        ∀ᵐ w ∂P, ∀ p : ℕ → ℕ, Tendsto p atTop atTop →
          J1Tendsto (fun n => meshPath ((p n : ℝ)^θ).toNNReal
            (fun i => (layerAlgorithm.perimInf (M (p n) w) i : ℝ) / p n))
            (fun t => cellProcess (-θ) 1 (y w.2) (ζ w.2) (Real.toNNReal (cq c θ * t))) := by
  let : IsProbabilityMeasure μ := hy.isProbabilityMeasure
  let X w (t : ℝ≥0) := cellProcess (-θ) 1 (y w) (ζ w) (Real.toNNReal (cq c θ * t))
  let Y (l : ℕ) (u : BMap) := meshPath ((l : ℝ)^θ).toNNReal
    (fun i => (layerAlgorithm.perimInf u i : ℝ) / l)
  have he (l : ℕ) (u : BMap) (t : ℝ≥0) : Y l u t =
      (layerAlgorithm.perimInf u ⌊(l : ℝ)^θ * (t : ℝ)⌋₊ : ℝ) / l := by
    change (layerAlgorithm.perimInf u
      ⌊((((l : ℝ)^θ).toNNReal * t : ℝ≥0) : ℝ)⌋₊ : ℝ) / l = _
    rw [NNReal.coe_mul,Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

  have H := (h66 q c γ θ hq cL hL cp cm hp hm layerAlgorithm layerAlgorithm_exhaustive
    ΩL μL yL ζL hyL Ω μ y ζ hy Ωm μm ym ζm hym).1 U hU
  have hL : TendstoInLaw atTop (fun n : ℕ => U (n+1)) (fun n => Y (n+1)) μ X := by
    rw [show (fun n : ℕ => Y (n+1)) = (fun n (m : BMap) (t : ℝ≥0) =>
      (layerAlgorithm.perimInf m ⌊((n+1 : ℕ) : ℝ)^θ * (t : ℝ)⌋₊ : ℝ) / (n+1 : ℕ)) from
        funext fun n => funext fun m => funext fun t => he _ m t]
    exact H.comp_tendsto (tendsto_add_atTop_nat 1)
  let (n : ℕ) : IsProbabilityMeasure (U (n+1)) := (hU _ (Nat.succ_pos n)).1
  obtain ⟨P,hP,hpr,m,hM,hJ⟩ := exists_bmap_input_coupling _ hL

  let M l := m (l-1)
  refine ⟨P,hP,hpr,M,fun l hl => ?_,?_⟩
  · simpa only [M,Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)] using hM (l-1)
  · filter_upwards [hJ] with w hw
    intro p hpInf
    apply j1Tendsto_at_positive_indices (f := fun l => Y l (M l w)) _ hpInf
    simpa only [M,Nat.add_sub_cancel] using hw


/-- A single seed realizes all positive pointed perimeters and
gives peeling convergence even along perimeters selected on that seed. -/
theorem exists_pointed_peeling_seed_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ+3/2)) (hm : cm.IsShiftOf cL (θ+1/2))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver cm y ζ μ)
    {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} {yp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hyp : IsDriver cp yp ζp μp)
    {ΩL : Type} [MeasurableSpace ΩL] {μL : Measure ΩL} {yL : ΩL → Path} {ζL : ΩL → ℝ≥0∞}
    (hyL : IsDriver cL yL ζL μL) :
    ∃ (P : Measure (unitInterval × Ω)), IsProbabilityMeasure P ∧ MeasurePreserving Prod.snd P μ ∧
      ∃ M : ℕ → unitInterval × Ω → PMap,
        (∀ l > 0, MeasurePreserving (M l) P ((pointedBoltzmannLaw q) l)) ∧
        ∀ᵐ w ∂P, ∀ p : ℕ → ℕ, Tendsto p atTop atTop →
          J1Tendsto (fun n => meshPath ((p n : ℝ)^θ).toNNReal
            (fun i => (layerAlgorithm.perimPointed (M (p n) w) i : ℝ) / p n))
            (fun t => cellProcess (-θ) 1 (y w.2) (ζ w.2) (Real.toNNReal (cq c θ * t))) := by
  let : IsProbabilityMeasure μ := hy.isProbabilityMeasure
  let X w (t : ℝ≥0) := cellProcess (-θ) 1 (y w) (ζ w) (Real.toNNReal (cq c θ * t))
  let Y (l : ℕ) (u : PMap) := meshPath ((l : ℝ)^θ).toNNReal
    (fun i => (layerAlgorithm.perimPointed u i : ℝ) / l)
  have he (l : ℕ) (u : PMap) (t : ℝ≥0) : Y l u t =
      (layerAlgorithm.perimPointed u ⌊(l : ℝ)^θ * (t : ℝ)⌋₊ : ℝ) / l := by
    change (layerAlgorithm.perimPointed u
      ⌊((((l : ℝ)^θ).toNNReal * t : ℝ≥0) : ℝ)⌋₊ : ℝ) / l = _
    rw [NNReal.coe_mul,Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

  have H := (h66 q c γ θ hq cL hL cp cm hp hm layerAlgorithm layerAlgorithm_exhaustive
    ΩL μL yL ζL hyL Ωp μp yp ζp hyp Ω μ y ζ hy).2.2
  have hL : TendstoInLaw atTop (fun n : ℕ => pointedBoltzmannLaw q (n+1))
      (fun n => Y (n+1)) μ X := by
    rw [show (fun n : ℕ => Y (n+1)) = (fun n (m : PMap) (t : ℝ≥0) =>
      (layerAlgorithm.perimPointed m ⌊((n+1 : ℕ) : ℝ)^θ * (t : ℝ)⌋₊ : ℝ) / (n+1 : ℕ)) from
        funext fun n => funext fun m => funext fun t => he _ m t]
    exact H.comp_tendsto (tendsto_add_atTop_nat 1)
  obtain ⟨P,hP,hpr,m,hmeas,hm,hJ⟩ := exists_pointed_input_coupling hq (fun n => n+1)
    Nat.succ_pos (fun n => (((n+1 : ℕ) : ℝ)^θ).toNNReal) hL
  have hM (n : ℕ) : MeasurePreserving (m n) P (pointedBoltzmannLaw q (n+1)) :=
    ⟨hmeas n,hm n⟩

  let M l := m (l-1)
  refine ⟨P,hP,hpr,M,fun l hl => ?_,?_⟩
  · simpa only [M,Nat.sub_add_cancel (Nat.succ_le_iff.mpr hl)] using hM (l-1)
  · filter_upwards [hJ] with w hw
    intro p hpInf
    apply j1Tendsto_at_positive_indices (f := fun l => Y l (M l w)) _ hpInf
    simpa only [M,Nat.add_sub_cancel] using hw

end GrowthFragmentationMartingales.T68W
