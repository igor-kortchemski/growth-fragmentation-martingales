/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68P.CutoffSibling
public import GrowthFragmentationMartingales.Proofs.T68P.MapMixture
public import GrowthFragmentationMartingales.Proofs.T68R.ConditionalMapJoin

/-!
Sample the exact cutoff-cylinder readouts in the common height units.
Combine the join with the three filling terms of the pointed map law.
-/

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68P

open T68 T68R P63

private theorem coe_sampledMarkedPath_of_finite (m : BMap) [Finite m.Dart] (θ : ℝ)
    (ℓ K D : ℕ) :
    ⇑(sampledMarkedPath θ ℓ D (finiteRetainedMarkedReadout ℓ K m)) =
      fun t a => retainedLabelPathAt θ K ℓ m t a.val :=
  sampleMarkedBinary_eq_retainedLabelPathAt θ ℓ K D m

private theorem markedReadoutAt_finite (m : BMap) [Finite m.Dart] (ℓ K : ℕ) :
    (finiteRetainedMarkedReadout ℓ K m).1 = fun h a => retainedLabelAt ℓ K h m a := by
  simp only [finiteRetainedMarkedReadout, finiteRetainedMarkedReadoutAt,
    ite_eq_left (inferInstance : Finite m.Dart), retainedMarkedReadout, zero_add, List.nil_append]

set_option maxHeartbeats 600000 in
/-- On an actual cutoff sibling cylinder the full pointed finite-depth
readout has the three-term conditional join. The selected restarts
use the original integer cutoff at their own actual perimeters. -/
theorem lintegral_joinedSiblingDepth_on_cutoffCylinder_with_geometry
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (D : ℕ)
    {m : BMap} [Finite m.Dart] {K ℓ n j : ℕ} (hℓ : 0 < ℓ) (hp : m.perimeter = 2 * ℓ)
    (hs : CutoffSiblingStop K [] m n j) :
    let C := cutoffLayerAlgorithm K
    let e := C.explore m n
    let S := {u | e.Same (C.explore u n)}
    ∃ (r : ℕ) (I : Bool ↪ Fin e.holes.length), 0 < r ∧
      FirstActiveSettled m K r n ∧
      (∀ b, (e.holes[(I b).val], some [b]) ∈ retainedAddresses C m K n ∧
        ∀ x ∈ e.holes[(I b).val], exploredHeight e (m.edge x) = (r : WithTop ℕ)) ∧
      (∀ b, K < e.holes[(I b).val].length / 2) ∧
      ∀ (f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞), Measurable f →
        let L (i : Fin e.holes.length) := e.holes[i].length / 2
        let p (b : Bool) := L (I b)
        let P : StoppedRestartParent := (true, Real.toNNReal ((r : ℝ) / (ℓ : ℝ) ^ (θ - 1)),
          fun b => (p b : ℝ) / ℓ,
          ⟨fun t => if ⌊(ℓ : ℝ) ^ (θ - 1) * (t : ℝ)⌋₊ < r then
              retainedLabelAt ℓ K ⌊(ℓ : ℝ) ^ (θ - 1) * (t : ℝ)⌋₊ m [] else 0,
            K4Clocks.isCadlag_natFloorPath _ (by positivity)
              (fun h => if h < r then retainedLabelAt ℓ K h m [] else 0)⟩)
        let v (k : Fin e.holes.length) :=
          ENNReal.ofReal (fDown q γ (L k)) / ENNReal.ofReal (fDown q γ ℓ)
        let T (b b' : Bool) :=
          ∫⁻ z : BMap × BMap, f (joinedRestartPath θ D (P,
            sampledMarkedPath θ (p false) D (finiteRetainedMarkedReadout (p false) K z.1),
            sampledMarkedPath θ (p true) D (finiteRetainedMarkedReadout (p true) K z.2)))
            ∂((fillingMapLaw q (p false) b).prod (fillingMapLaw q (p true) b'))
        (∫⁻ u in S, f (sampledMarkedPath θ ℓ (D + 1) (finiteRetainedMarkedReadout ℓ K u))
          ∂(pointedBoltzmannLaw q ℓ).map PMap.map) =
          boltzmannLaw q ℓ S * (((internalVertices e : ℝ≥0∞) / ENNReal.ofReal (fDown q γ ℓ) +
            ∑ k ∈ (Finset.univ.erase (I false)).erase (I true), v k) * T false false +
            v (I false) * T true false + v (I true) * T false true) := by
  intro C e S
  obtain ⟨r, I, hset, hgeo, hbig, hread⟩ := exists_cutoffSibling_filling_readout_with_geometry hp hs
  refine ⟨r + 1, I, Nat.succ_pos _, hset, hgeo, hbig, ?_⟩
  intro f hf L p P v T
  have hpos (b : Bool) : 0 < p b := (Nat.zero_le K).trans_lt (hbig b)
  let A : (ℕ → ℝ) × (Bool → ℕ → ℕ → Bool) :=
    (fun h => if h < r + 1 then retainedLabelAt ℓ K h m [] else 0, fun _ _ _ => false)
  let F (u : BMap) := f (sampledMarkedPath θ ℓ (D + 1) (finiteRetainedMarkedReadout ℓ K u))
  let G (z : BMap × BMap) := f (joinedRestartPath θ D (P,
    sampledMarkedPath θ (p false) D (finiteRetainedMarkedReadout (p false) K z.1),
    sampledMarkedPath θ (p true) D (finiteRetainedMarkedReadout (p true) K z.2)))
  have hF : Measurable F := hf.comp ((measurable_sampledMarkedPath θ ℓ _).comp
    (measurable_finiteRetainedMarkedReadout ℓ K))
  have hZm (b : Bool) : Measurable (fun u =>
      sampledMarkedPath θ (p b) D (finiteRetainedMarkedReadout (p b) K u)) :=
    (measurable_sampledMarkedPath θ (p b) D).comp (measurable_finiteRetainedMarkedReadout _ _)
  have hG : Measurable G := hf.comp ((measurable_joinedRestartPath θ D).comp
    (measurable_const.prodMk (((hZm false).comp measurable_fst).prodMk ((hZm true).comp measurable_snd))))
  refine setLIntegral_pointed_map_twoFillingMixture hq C hp (I false) (I true)
    (fun h => Bool.false_ne_true (I.injective h)) hF hG ?_
  intro x
  let u := Quotient.out x.val.val
  let child (b : Bool) := Quotient.out ((fillingEquiv C n ℓ hp x) (I b)).val
  let Z (b : Bool) := finiteRetainedMarkedReadout (p b) K (child b)
  let : Finite u.Dart := allMapClasses_out_finite x.val
  let (b : Bool) : Finite (child b).Dart := allMapClasses_out_finite _
  change F u = G (child false, child true)
  dsimp only [F, G]
  apply congrArg f
  rw [← sampledMarkedPath_assemble_eq_joinedRestartPath θ D hℓ (Nat.succ_pos r) hpos A Z]
  apply CadlagPath.ext
  intro t
  funext a
  obtain ⟨i, rfl⟩ := (cutoffAddresses_succ_equiv D).symm.surjective a
  rw [coe_sampledMarkedPath_of_finite]
  let hgt := ⌊(ℓ : ℝ) ^ (θ - 1) * (t : ℝ)⌋₊
  cases i with
  | none =>
    exact (hread x hgt).1
  | some i =>
    obtain ⟨b, v⟩ := i
    simp only [sampledMarkedPath, CadlagPath.coe_mk, sampleMarkedBinary,
      cutoffAddresses_succ_equiv_symm_some_val, assembleMarkedSiblingRow,
      ambientizeMarkedReadout, scaleMarkedReadoutMass]
    change retainedLabelAt ℓ K hgt u (b :: v.val) =
      (if r + 1 ≤ hgt then ((p b : ℝ) / ℓ) * (Z b).1 (hgt - (r + 1)) v.val else 0)
    dsimp only [Z]
    rw [markedReadoutAt_finite (child b)]
    exact ((hread x hgt).2 b v.val).trans (by
      split_ifs
      · exact retainedLabelAt_change_normalization (hpos b) ℓ K _ _ _
      · rfl)


set_option maxHeartbeats 600000 in
theorem lintegral_joinedSiblingDepth_on_cutoffCylinder
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (D : ℕ)
    {m : BMap} [Finite m.Dart] {K ℓ n j : ℕ} (hℓ : 0 < ℓ) (hp : m.perimeter = 2 * ℓ)
    (hs : CutoffSiblingStop K [] m n j) :
    let C := cutoffLayerAlgorithm K
    let e := C.explore m n
    let S := {u | e.Same (C.explore u n)}
    ∃ (r : ℕ) (I : Bool ↪ Fin e.holes.length), 0 < r ∧
      (∀ b, K < e.holes[(I b).val].length / 2) ∧
      ∀ (f : CadlagPath (cutoffAddresses (D + 1) → ℝ) → ℝ≥0∞), Measurable f →
        let L (i : Fin e.holes.length) := e.holes[i].length / 2
        let p (b : Bool) := L (I b)
        let P : StoppedRestartParent := (true, Real.toNNReal ((r : ℝ) / (ℓ : ℝ) ^ (θ - 1)),
          fun b => (p b : ℝ) / ℓ,
          ⟨fun t => if ⌊(ℓ : ℝ) ^ (θ - 1) * (t : ℝ)⌋₊ < r then
              retainedLabelAt ℓ K ⌊(ℓ : ℝ) ^ (θ - 1) * (t : ℝ)⌋₊ m [] else 0,
            K4Clocks.isCadlag_natFloorPath _ (by positivity)
              (fun h => if h < r then retainedLabelAt ℓ K h m [] else 0)⟩)
        let v (k : Fin e.holes.length) :=
          ENNReal.ofReal (fDown q γ (L k)) / ENNReal.ofReal (fDown q γ ℓ)
        let T (b b' : Bool) :=
          ∫⁻ z : BMap × BMap, f (joinedRestartPath θ D (P,
            sampledMarkedPath θ (p false) D (finiteRetainedMarkedReadout (p false) K z.1),
            sampledMarkedPath θ (p true) D (finiteRetainedMarkedReadout (p true) K z.2)))
            ∂((fillingMapLaw q (p false) b).prod (fillingMapLaw q (p true) b'))
        (∫⁻ u in S, f (sampledMarkedPath θ ℓ (D + 1) (finiteRetainedMarkedReadout ℓ K u))
          ∂(pointedBoltzmannLaw q ℓ).map PMap.map) =
          boltzmannLaw q ℓ S * (((internalVertices e : ℝ≥0∞) / ENNReal.ofReal (fDown q γ ℓ) +
            ∑ k ∈ (Finset.univ.erase (I false)).erase (I true), v k) * T false false +
            v (I false) * T true false + v (I true) * T false true) := by
  intro C e S
  obtain ⟨r, I, hr, _, _, hbig, htest⟩ :=
    lintegral_joinedSiblingDepth_on_cutoffCylinder_with_geometry hq D hℓ hp hs
  exact ⟨r, I, hr, hbig, htest⟩

end GrowthFragmentationMartingales.T68P
