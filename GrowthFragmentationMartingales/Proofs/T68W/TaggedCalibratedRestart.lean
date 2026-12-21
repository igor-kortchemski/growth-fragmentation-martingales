/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.CalibratedMapRestart
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedPeelingSeeds
public import GrowthFragmentationMartingales.Proofs.T68W.PointedFullMesh
public import GrowthFragmentationMartingales.Proofs.T68W.InfiniteFullMesh

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.K4InverseSampling
open PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Classical Topology GrowthFragmentationMartingales.InfBoltzmann

namespace GrowthFragmentationMartingales.T68W

open T68

/-- The infinite restart seed keeps actual map samples and calibrates the
height clock simultaneously at all diverging selections of perimeters. -/
theorem exists_infinite_calibrated_restart_seed_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ+3/2)) (hm : cm.IsShiftOf cL (θ+1/2))
    (U : ℕ → Measure BMap) (hU : ∀ l ≥ 1, IsInfiniteBoltzmann q l (U l))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver cp y ζ μ)
    {ΩL : Type} [MeasurableSpace ΩL] {μL : Measure ΩL} {yL : ΩL → Path} {ζL : ΩL → ℝ≥0∞}
    (hyL : IsDriver cL yL ζL μL)
    {Ωm : Type} [MeasurableSpace Ωm] {μm : Measure Ωm} {ym : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hym : IsDriver cm ym ζm μm) :
    let P := (volume : Measure unitInterval).prod (volume : Measure unitInterval)
    let d (l : ℕ) := (l : ℝ) ^ (θ-1)
    let a (l : ℕ) := Real.toNNReal ((l : ℝ) * d l)
    let f := layerAlgorithm.perimInf
    let H : BMap → ℕ → ℕ := (fun u => layerWatchHeight u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap))
    let qtime := (cq c θ).toNNReal
    let speed := (2 * cq c θ / aq q γ).toNNReal
    let τ w := lampertiTotal (-θ) (y w) (ζ w) / (qtime : ℝ≥0∞)
    let Z w t := cellProcess (-θ) 1 (y w) (ζ w) (qtime*t)
    ∃ (M : ℕ → unitInterval × unitInterval → BMap) (L : unitInterval × unitInterval → Ω),
      (∀ l > 0, MeasurePreserving (M l) P (U l)) ∧ MeasurePreserving L P μ ∧
      ∀ᵐ w ∂P, ∀ {p : ℕ → ℕ}, Tendsto p atTop atTop →
        J1Tendsto (fun n => meshPath (a (p n)) (fun i => (f (M (p n) w) i : ℝ) / p n)) (Z (L w)) ∧
        ∀ T ∈ beforeAbsorption (τ (L w)), TendstoUniformlyOn
          (fun n => meshPath (a (p n)) (fun j => (H (M (p n) w) j : ℝ≥0) / (d (p n)).toNNReal))
          (calibratedHeight θ (y (L w)) qtime speed) atTop (Iic T) := by
  dsimp only
  let : IsProbabilityMeasure μ := hy.isProbabilityMeasure
  let a := (cq c θ).toNNReal
  let d (l : ℕ) := (l : ℝ) ^ (θ-1)
  have hd : Tendsto d atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < θ-1)).comp tendsto_natCast_atTop_atTop
  have hdpos (l : ℕ) (hl : 0 < l) : 0 < d l := Real.rpow_pos_of_pos (by exact_mod_cast hl) _
  let X w t := cellProcess (-θ) 1 (y w) (ζ w) (a*t)
  have hpeel : TendstoInLaw atTop U
      (fun l (m : BMap) => meshPath (Real.toNNReal ((l:ℝ)*d l)) (fun i => (layerAlgorithm.perimInf m i:ℝ)/l)) μ X := by
    have H := (h66 q c γ θ hq cL hL cp cm hp hm layerAlgorithm layerAlgorithm_exhaustive
      ΩL μL yL ζL hyL Ω μ y ζ hy Ωm μm ym ζm hym).1 U hU
    have hd' (l : ℕ) : (l : ℝ)*d l = (l : ℝ)^θ := by
      by_cases hl : l = 0
      · simp [d,hl,Real.zero_rpow (by linarith : θ ≠ 0)]
      · have hr : 0 < (l : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hl
        calc
          (l : ℝ) * d l = (l : ℝ) ^ (1 : ℝ) * (l : ℝ) ^ (θ-1) := by
            rw [Real.rpow_one]
          _ = (l : ℝ) ^ θ := by rw [← Real.rpow_add hr, show (1 : ℝ)+(θ-1) = θ by ring]
    have hpath :
        (fun (l : ℕ) (m : BMap) => meshPath (Real.toNNReal ((l:ℝ)*d l))
          (fun i => (layerAlgorithm.perimInf m i:ℝ)/l)) =
        (fun (l : ℕ) (m : BMap) (t : ℝ≥0) =>
          (layerAlgorithm.perimInf m ⌊(l : ℝ)^θ * (t : ℝ)⌋₊ : ℝ)/l) := by
      funext l m t
      change (layerAlgorithm.perimInf m
        ⌊(((Real.toNNReal ((l:ℝ)*d l)) * t : ℝ≥0):ℝ)⌋₊ : ℝ)/l = _
      rw [NNReal.coe_mul, hd', Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    rw [hpath]
    simpa only [Real.toNNReal_mul (P66.cq_pos hq).le,Real.toNNReal_coe] using H
  have hprofile := ae_upper_driver_lifetime_top hq hL hp hm hy (by linarith : 0 < θ)
  have hcad : ∀ᵐ w ∂μ, IsCadlag (y w) ∧ IsCadlag (cellProcess (-θ) 1 (y w) (ζ w)) := by
    filter_upwards [hprofile] with w ⟨hz,hfin⟩
    have hc : IsCadlag (fun t => SelfSimilarMarkovChains.lamperti θ (y w) t) :=
      SelfSimilarMarkovChains.isCadlag_lamperti (hy.cadlag w) θ (Or.inr hfin)
    exact ⟨hy.cadlag w, by simpa only [P66.lamperti_eq_cellProcess_top, ← hz] using hc⟩
  obtain ⟨s,hs,_,M,hM,_⟩ := exists_infinite_peeling_seed_of_proposition6_6 h66 hq hL hp hm U hU hy hyL hym
  let : IsProbabilityMeasure s := hs
  exact exists_calibrated_map_restart_seed hq hθ U M hM d hdpos
    (fun u => layerAlgorithm.perimInf u)
    (fun u => layerWatchHeight u (EdgePeelingAlgorithm.pickInfinite u.toRootedMap))
    y ζ hcad (fun hf hb hT hε => tendsto_infinite_reciprocalClock_on_band hq hθ U hU hf hb hT d hd hε) hpeel

/-- The pointed restart seed keeps actual map samples and calibrates the
height clock simultaneously at all diverging selections of perimeters. -/
theorem exists_pointed_calibrated_restart_seed_of_proposition6_6
    (h66 : Proposition6_6) {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hθ : 1 < θ) {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ+3/2)) (hm : cm.IsShiftOf cL (θ+1/2))
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver cm y ζ μ)
    {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} {yp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}
    (hyp : IsDriver cp yp ζp μp)
    {ΩL : Type} [MeasurableSpace ΩL] {μL : Measure ΩL} {yL : ΩL → Path} {ζL : ΩL → ℝ≥0∞}
    (hyL : IsDriver cL yL ζL μL) :
    let P := (volume : Measure unitInterval).prod (volume : Measure unitInterval)
    let d (l : ℕ) := (l : ℝ) ^ (θ-1)
    let a (l : ℕ) := Real.toNNReal ((l : ℝ) * d l)
    let f := layerAlgorithm.perimPointed
    let H : PMap → ℕ → ℕ := (fun u => layerWatchHeight u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt))
    let qtime := (cq c θ).toNNReal
    let speed := (2 * cq c θ / aq q γ).toNNReal
    let τ w := lampertiTotal (-θ) (y w) (ζ w) / (qtime : ℝ≥0∞)
    let Z w t := cellProcess (-θ) 1 (y w) (ζ w) (qtime*t)
    ∃ (M : ℕ → unitInterval × unitInterval → PMap) (L : unitInterval × unitInterval → Ω),
      (∀ l > 0, MeasurePreserving (M l) P ((pointedBoltzmannLaw q) l)) ∧ MeasurePreserving L P μ ∧
      ∀ᵐ w ∂P, ∀ {p : ℕ → ℕ}, Tendsto p atTop atTop →
        J1Tendsto (fun n => meshPath (a (p n)) (fun i => (f (M (p n) w) i : ℝ) / p n)) (Z (L w)) ∧
        ∀ T ∈ beforeAbsorption (τ (L w)), TendstoUniformlyOn
          (fun n => meshPath (a (p n)) (fun j => (H (M (p n) w) j : ℝ≥0) / (d (p n)).toNNReal))
          (calibratedHeight θ (y (L w)) qtime speed) atTop (Iic T) := by
  dsimp only
  let : IsProbabilityMeasure μ := hy.isProbabilityMeasure
  let a := (cq c θ).toNNReal
  let d (l : ℕ) := (l : ℝ) ^ (θ-1)
  have hd : Tendsto d atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < θ-1)).comp tendsto_natCast_atTop_atTop
  have hdpos (l : ℕ) (hl : 0 < l) : 0 < d l := Real.rpow_pos_of_pos (by exact_mod_cast hl) _
  let X w t := cellProcess (-θ) 1 (y w) (ζ w) (a*t)
  have hθI : θ ∈ Ioo (1/2 : ℝ) (3/2) := ⟨hq.2.2.2.1,hq.2.2.2.2.1⟩
  obtain ⟨_,⟨hσ,hk,_,_⟩⟩ := P66.kappaTheta_shifts_data hθI hL hp hm
  have ⟨_,_,hLevy⟩ := P66.perimeterJumpMeasure_eq_characteristics hq hL hp hm
  have hneg := (P66.largest_lower_Psi_neg hθI.1 hL hm).2
  have hprofile := ae_finite_driver_absorption hq .pointed hσ hk hLevy
    (by norm_num : 0 < (1/2 : ℝ)) hneg hy (by linarith : 0 < θ)
  let Y (l : ℕ) (m : PMap) := meshPath (Real.toNNReal ((l:ℝ)*d l))
    (fun i => (layerAlgorithm.perimPointed m i:ℝ)/l)
  have hpeel : TendstoInLaw atTop (pointedBoltzmannLaw q) Y μ X := by
    have H := (h66 q c γ θ hq cL hL cp cm hp hm layerAlgorithm layerAlgorithm_exhaustive
      ΩL μL yL ζL hyL Ωp μp yp ζp hyp Ω μ y ζ hy).2.2
    have hd' (l : ℕ) : (l : ℝ)*d l = (l : ℝ)^θ := by
      by_cases hl : l = 0
      · simp [d,hl,Real.zero_rpow (by linarith : θ ≠ 0)]
      · have hr : 0 < (l : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hl
        calc
          (l : ℝ) * d l = (l : ℝ) ^ (1 : ℝ) * (l : ℝ) ^ (θ-1) := by
            rw [Real.rpow_one]
          _ = (l : ℝ) ^ θ := by rw [← Real.rpow_add hr, show (1 : ℝ)+(θ-1) = θ by ring]
    have hpath :
        (fun (l : ℕ) (m : PMap) => meshPath (Real.toNNReal ((l:ℝ)*d l))
          (fun i => (layerAlgorithm.perimPointed m i:ℝ)/l)) =
        (fun (l : ℕ) (m : PMap) (t : ℝ≥0) =>
          (layerAlgorithm.perimPointed m ⌊(l : ℝ)^θ * (t : ℝ)⌋₊ : ℝ)/l) := by
      funext l m t
      change (layerAlgorithm.perimPointed m
        ⌊(((Real.toNNReal ((l:ℝ)*d l)) * t : ℝ≥0):ℝ)⌋₊ : ℝ)/l = _
      rw [NNReal.coe_mul, hd', Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    dsimp only [Y]
    rw [hpath]
    simpa only [Real.toNNReal_mul (P66.cq_pos hq).le,Real.toNNReal_coe] using H
  have hcad : ∀ᵐ w ∂μ, IsCadlag (y w) ∧ IsCadlag (cellProcess (-θ) 1 (y w) (ζ w)) := by
    filter_upwards [hprofile] with w ⟨hz,hdecay,_⟩
    have hc : IsCadlag (fun t => SelfSimilarMarkovChains.lamperti θ (y w) t) :=
      SelfSimilarMarkovChains.isCadlag_lamperti (hy.cadlag w) θ (Or.inl hdecay)
    exact ⟨hy.cadlag w, by simpa only [P66.lamperti_eq_cellProcess_top, ← hz] using hc⟩
  obtain ⟨s,hs,_,M,hM,_⟩ := exists_pointed_peeling_seed_of_proposition6_6 h66 hq hL hp hm hy hyp hyL
  let : IsProbabilityMeasure s := hs
  exact exists_calibrated_map_restart_seed hq hθ (pointedBoltzmannLaw q) M hM d hdpos
    (fun u => layerAlgorithm.perimPointed u)
    (fun u => layerWatchHeight u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt))
    y ζ hcad (fun hf hb hT hε => tendsto_pointed_reciprocalClock_on_band hq hθ hf hb hT d hd hε) hpeel

end GrowthFragmentationMartingales.T68W
