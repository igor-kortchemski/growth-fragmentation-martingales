/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.Projective
public import GrowthFragmentationMartingales.Proofs.P63.MarkedPushforward
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import PlanarMapsGrowthFragmentations.Limit.TwigLimitGlue

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.UIPT
open scoped ENNReal NNReal Classical GrowthFragmentationMartingales.InfBoltzmann

namespace GrowthFragmentationMartingales.T68W

open P63 InfBoltzmann

/-- A standard Borel carrier of rooted ball observations. Decoding the
image of an actual map preserves every rooted ball cylinder. -/
abbrev TaggedBallCode := ∀ r, Ball r

@[expose] def taggedBallEncode (u : BMap) : TaggedBallCode :=
  fun r => Quotient.mk (allBallSetoid r) u

private def taggedBallCodeValid (x : TaggedBallCode) : Prop :=
  (∀ r, ballParent r (x (r+1)) = x r) ∧
  ∀ s, ∃ r ≥ s, ∀ d ∈ near (x (r+1)).out.toRootedMap s, FaceVisible (x (r+1)).out.toRootedMap r d

private theorem measurableSet_taggedBallCode_valid : MeasurableSet {x : TaggedBallCode | taggedBallCodeValid x} := by
  have he : {x : TaggedBallCode | taggedBallCodeValid x} =
      (⋂ r : ℕ, {x : TaggedBallCode | ballParent r (x (r+1)) = x r}) ∩
        (⋂ s : ℕ, {x : TaggedBallCode | ∃ r ≥ s, ∀ d ∈ near
          (x (r+1)).out.toRootedMap s, FaceVisible (x (r+1)).out.toRootedMap r d}) := by
    ext x
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,taggedBallCodeValid]
  rw [he]
  refine (MeasurableSet.iInter fun r => ?_).inter (MeasurableSet.iInter fun s => ?_)
  · exact measurableSet_eq_fun ((measurable_of_countable (ballParent r : Ball (r+1) → Ball r)).comp (measurable_pi_apply (r+1)))
      (measurable_pi_apply r)
  · have he : {x : TaggedBallCode | ∃ r ≥ s, ∀ d ∈ near
        (x (r+1)).out.toRootedMap s, FaceVisible (x (r+1)).out.toRootedMap r d} =
      ⋃ r : {r : ℕ // s ≤ r}, {x : TaggedBallCode | ∀ d ∈ near
        (x (r.val+1)).out.toRootedMap s, FaceVisible (x (r.val+1)).out.toRootedMap r.val d} := by
      ext x
      simp only [mem_ofPred_eq,mem_iUnion]
      exact ⟨fun ⟨r,hr,h⟩ => ⟨⟨r,hr⟩,h⟩,fun ⟨r,h⟩ => ⟨r,r.2,h⟩⟩
    rw [he]
    refine MeasurableSet.iUnion fun r => ?_
    exact (show MeasurableSet {b : Ball (r.val+1) | ∀ d ∈ near b.out.toRootedMap s,
      FaceVisible b.out.toRootedMap r.val d} from MeasurableSpace.measurableSet_top).preimage
      (measurable_pi_apply (r.val+1))

private theorem taggedBallEncode_valid (u : BMap) : taggedBallCodeValid (taggedBallEncode u) := by
  refine ⟨fun _ => rfl,fun s => ?_⟩
  obtain ⟨r,hr,hvisible⟩ := faces_eventually_visible u s
  refine ⟨r,hr,fun d hd => ?_⟩
  have H := Quotient.exact (s := allBallSetoid (r+1)) (Quotient.out_eq (taggedBallEncode u (r+1)))
  obtain ⟨f⟩ := BallIso.nonempty_iff.mpr H
  have hds := f.mapsTo_near (hr.trans (Nat.le_succ r)) hd
  have hf := faceVisible_of_ballIso (f.symm.restrict (Nat.le_succ r)) (hvisible _ hds)
  have he := f.symm_darts_apply (near_mono (hr.trans (Nat.le_succ r)) hd)
  change FaceVisible _ r (f.symm.darts (f.darts d)) at hf
  exact he ▸ hf

private theorem exists_taggedBallDecode {x : TaggedBallCode} (h : taggedBallCodeValid x) :
    ∃ m : BMap, taggedBallEncode m = x := by
  let T (i : ℕ) := (x (i+1)).out
  have hparent (r : ℕ) : taggedBallEncode (T r) r = x r := by
    rw [← h.1 r,← Quotient.out_eq (x (r+1))]
    rfl
  have hstep (i : ℕ) : (T i).toRootedMap.AgreeUpTo (i+1) (T (i+1)).toRootedMap := by
    apply Quotient.exact (s := allBallSetoid (i+1))
    exact (Quotient.out_eq (x (i+1))).trans (hparent (i+1)).symm
  obtain ⟨m,hm⟩ := exists_bmap_of_agree T hstep h.2
  exact ⟨m,funext fun r => (Quotient.sound (s := allBallSetoid r) (hm r)).symm.trans (hparent r)⟩

/-- Realize a coherent code displaying its face cycles. The value on
invalid codes plays no role for a pushforward of a map law. -/
noncomputable def taggedBallDecode [Nonempty BMap] (x : TaggedBallCode) : BMap :=
  if h : taggedBallCodeValid x then (exists_taggedBallDecode h).choose else Classical.arbitrary BMap

theorem taggedBallEncode_decode_encode [Nonempty BMap] (u : BMap) :
    taggedBallEncode (taggedBallDecode (taggedBallEncode u)) = taggedBallEncode u := by
  unfold taggedBallDecode
  rw [dite_eq_left (taggedBallEncode_valid u)]
  exact (exists_taggedBallDecode (taggedBallEncode_valid u)).choose_spec

theorem measurable_taggedBallEncode : Measurable taggedBallEncode := by
  apply measurable_pi_iff.mpr
  intro r
  apply measurable_to_countable'
  intro b
  have he : (fun u => taggedBallEncode u r) ⁻¹' {b} = mapCylinder r b.out := by
    ext u
    change taggedBallEncode u r = b ↔ b.out.toRootedMap.AgreeUpTo r u.toRootedMap
    constructor
    · exact fun h => Quotient.exact (s := allBallSetoid r) ((Quotient.out_eq b).trans h.symm)
    · exact fun h => (Quotient.sound (s := allBallSetoid r) h).symm.trans (Quotient.out_eq b)
  rw [he]
  exact MeasurableSpace.measurableSet_generateFrom ⟨r,b.out,rfl⟩

theorem measurable_taggedBallDecode [Nonempty BMap] : Measurable taggedBallDecode := by
  apply measurable_generateFrom
  rintro _ ⟨r,m,rfl⟩
  let B : Set TaggedBallCode := {x | x r = taggedBallEncode m r}
  have hB : MeasurableSet B := (measurable_pi_apply r) (measurableSet_singleton _)
  have he : taggedBallDecode ⁻¹' mapCylinder r m =
      ({x | taggedBallCodeValid x} ∩ B) ∪
        ({x | ¬ taggedBallCodeValid x} ∩ (fun _ : TaggedBallCode => Classical.arbitrary BMap) ⁻¹' mapCylinder r m) := by
    ext x
    by_cases h : taggedBallCodeValid x
    · have hcode : taggedBallEncode (taggedBallDecode x) = x := by
        rw [taggedBallDecode,dite_eq_left h]
        exact (exists_taggedBallDecode h).choose_spec
      have hh : m.toRootedMap.AgreeUpTo r (taggedBallDecode x).toRootedMap ↔ x r = taggedBallEncode m r :=
        ⟨fun he => (congrFun hcode r).symm.trans (Quotient.sound (s := allBallSetoid r) he).symm,
          fun he => Quotient.exact (s := allBallSetoid r) ((congrFun hcode r).trans he).symm⟩
      simp [h,B,mapCylinder,hh]
    · simp [h,taggedBallDecode]
  change MeasurableSet (taggedBallDecode ⁻¹' mapCylinder r m)
  rw [he]
  have hm : MeasurableSet (mapCylinder r m) := MeasurableSpace.measurableSet_generateFrom ⟨r,m,rfl⟩
  exact (measurableSet_taggedBallCode_valid.inter hB).union
    (measurableSet_taggedBallCode_valid.compl.inter (measurable_const hm))

/-- The decoder recovers the original map law, since balls generate the
map sigma-algebra. -/
theorem map_taggedBallDecode_map_taggedBallEncode [Nonempty BMap] (μ : Measure BMap)
    [IsFiniteMeasure μ] : (μ.map taggedBallEncode).map taggedBallDecode = μ := by
  rw [Measure.map_map measurable_taggedBallDecode measurable_taggedBallEncode]
  apply ext_of_generate_finite (m0 := BMap.instMeasurableSpace)
    {B : Set BMap | ∃ r t, B = mapCylinder r t} rfl mapCylinder_isPiSystem
  · rintro B ⟨r,t,rfl⟩
    have ht : MeasurableSet (mapCylinder r t) := MeasurableSpace.measurableSet_generateFrom ⟨r,t,rfl⟩
    rw [Measure.map_apply (measurable_taggedBallDecode.comp measurable_taggedBallEncode) ht]
    congr 1
    ext u
    change t.toRootedMap.AgreeUpTo r (taggedBallDecode (taggedBallEncode u)).toRootedMap ↔
      t.toRootedMap.AgreeUpTo r u.toRootedMap
    constructor <;> intro H
    · apply Quotient.exact (s := allBallSetoid r)
      have H' := Quotient.sound (s := allBallSetoid r) H
      change taggedBallEncode t r = taggedBallEncode (taggedBallDecode (taggedBallEncode u)) r at H'
      rw [taggedBallEncode_decode_encode] at H'
      exact H'
    · apply Quotient.exact (s := allBallSetoid r)
      change taggedBallEncode t r = taggedBallEncode (taggedBallDecode (taggedBallEncode u)) r
      rw [taggedBallEncode_decode_encode]
      exact Quotient.sound (s := allBallSetoid r) H
  · simp [Measure.map_apply (measurable_taggedBallDecode.comp measurable_taggedBallEncode)]

/-- Realize a peeling-path representation by actual maps, including
infinite maps, and retain the limiting input on its original carrier. -/
theorem exists_bmap_input_coupling
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {X : Ω → Path}
    (law : ℕ → Measure BMap) [∀ n, IsProbabilityMeasure (law n)]
    {Y : ℕ → BMap → Path} (H : TendstoInLaw atTop law Y ν X) :
    ∃ (P : Measure (unitInterval × Ω)), IsProbabilityMeasure P ∧ MeasurePreserving Prod.snd P ν ∧
      ∃ m : ℕ → unitInterval × Ω → BMap, (∀ n, MeasurePreserving (m n) P (law n)) ∧
        ∀ᵐ w ∂P, J1Tendsto (fun n => Y n (m n w)) (X w.2) := by
  let : Nonempty BMap := nonempty_of_isProbabilityMeasure (law 0)
  let C n := (law n).map taggedBallEncode
  let (n : ℕ) : IsProbabilityMeasure (C n) :=
    (Measure.isProbabilityMeasure_map_iff measurable_taggedBallEncode.aemeasurable).mpr inferInstance
  let : Nonempty TaggedBallCode := ⟨taggedBallEncode (Classical.arbitrary BMap)⟩
  have hdecode (n : ℕ) : MeasurePreserving taggedBallDecode (C n) (law n) :=
    ⟨measurable_taggedBallDecode,map_taggedBallDecode_map_taggedBallEncode _⟩
  have hlaw : TendstoInLaw atTop C (fun n => Y n ∘ taggedBallDecode) ν X := by
    refine ⟨fun n => ⟨fun t => ((hdecode n).map_eq.symm ▸ (H.aePath n).1 t).comp_aemeasurable
      (hdecode n).measurable.aemeasurable,aemeasurable_const⟩,H.2.1,
      fun n => (hdecode n).quasiMeasurePreserving.ae (H.aePath n).2,H.2.2.2.1,?_⟩
    intro F hF hb hc
    apply (H.2.2.2.2 F hF hb hc).congr
    intro n
    change (∫ u, F (Y n u, ()) ∂law n) = ∫ w, F (Y n (taggedBallDecode w), ()) ∂C n
    have hF' : AEMeasurable (fun u => F (Y n u, ())) (law n) :=
      hF.comp_aemeasurable ((H.aePath n).aemeasurable.prodMk aemeasurable_const)
    rw [← (hdecode n).map_eq]
    exact integral_map (hdecode n).measurable.aemeasurable
      ((hdecode n).map_eq.symm ▸ hF'.aestronglyMeasurable)
  obtain ⟨P,hP,hpr,mC,hmC,hJ⟩ := Lemma17Node.exists_input_driver_coupling hlaw
  let : IsProbabilityMeasure P := hP
  let m n := taggedBallDecode ∘ mC n
  have hm (n : ℕ) : MeasurePreserving (m n) P (law n) := (hdecode n).comp (hmC n)
  exact ⟨P,hP,hpr,m,hm,hJ⟩


end GrowthFragmentationMartingales.T68W
