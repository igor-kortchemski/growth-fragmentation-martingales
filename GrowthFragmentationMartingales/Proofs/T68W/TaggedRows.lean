/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.RestartDepthInduction
public import GrowthFragmentationMartingales.Proofs.T68R.SiblingAmbientLaw
public import GrowthFragmentationMartingales.Proofs.T68R.RetainedSplitStop
public import GrowthFragmentationMartingales.Proofs.T68W.InfiniteRestartReadout
public import GrowthFragmentationMartingales.Proofs.T68W.PointedRestartReadout
public import GrowthFragmentationMartingales.Proofs.T68W.CellTaggedFreeze
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedSpineSeparation
public import GrowthFragmentationMartingales.Proofs.T42.OriginalSwitchLaw
public import GrowthFragmentationMartingales.Proofs.T42.WeightedPopulation
public import PlanarMapsGrowthFragmentations.Paths.InverseSamplingClock

/-!
# Tagged restart rows for Theorem 6.8 (`thm:GF`)

1. Select the continuous first event on measurable date pieces. Use the
   stopped cylinders for the actual conditional tests.
2. Match the activation, stopped prefixes, and fallback paths at depth zero.
3. Identify the successor and absorption readouts, then use the ordinary
   moving-cutoff convergence to integrate the conditional continuations.
4. Remove the depth and mass cutoffs and prove `PointedClause68` with
   Proposition 6.6 explicit.
-/

public section

namespace GrowthFragmentationMartingales.T68W

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open P63 WithHoles T68 T68R
open scoped ENNReal NNReal Classical GrowthFragmentationMartingales.InfBoltzmann

/-- Select the point by the origin of a revealed side. A representative
for an internal point can therefore retain its identity at absorption. -/
@[expose] def pointAtRevealedSide (A : EdgePeelingAlgorithm) {m : BMap} (n : ℕ)
    (d : m.Dart) (u : PMap) : Prop :=
  ∃ f : m.Dart → u.map.Dart, IsIso f (A.explore m n) (A.explore u.map n) ∧
    u.map.origin (f d) = u.pt

/-- A point internal to the current exploration can be recorded by
a revealed side of any representative of that history. -/
theorem exists_pointAtRevealedSide_of_internal
    (A : EdgePeelingAlgorithm) {m : BMap} {u : PMap} {n : ℕ}
    (hs : (A.explore m n).Same (A.explore u.map n))
    (hu : u.pt ∈ internalVertexSet (A.explore u.map n)) :
    ∃ d ∈ (A.explore m n).sides, pointAtRevealedSide A n d u := by
  obtain ⟨f, hf⟩ := hs
  let b := Quotient.out u.pt
  have hb : u.map.origin b = u.pt := Quotient.out_eq u.pt
  obtain ⟨d, hd, he⟩ := hf.bijOn.surjOn (hu b hb).1
  exact ⟨d, hd, f, hf, he ▸ hb⟩

/-- Once there is no pointed slot at the frontier, its history can
record the point by the origin of a revealed side. -/
theorem exists_pointAtRevealedSide_of_pointed_frontier_absorbed
    (A : EdgePeelingAlgorithm) {m : BMap} {u : PMap} [Finite u.map.Dart] {n : ℕ}
    (hs : (A.explore m n).Same (A.explore u.map n))
    (habs : EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt (A.explore u.map n).holes = none) :
    ∃ d ∈ (A.explore m n).sides, pointAtRevealedSide A n d u := by
  apply exists_pointAtRevealedSide_of_internal A hs
  by_contra h
  have hf := frontier_of_reachable (perimeter_pos u.map) (explore_reachable A u.map n)
  obtain ⟨c, hc, hpt⟩ := (not_internalVertexSet_iff hf u.pt).mp h
  exact List.find?_eq_none.mp habs c hc (decide_eq_true hpt)

/-- The transition to an internal point occurs on a hit of the marked
hole, and the next pointed watch index is the cemetery state. -/
theorem pointed_distSeq_at_frontier_absorption
    (A : EdgePeelingAlgorithm) {u : PMap} [Finite u.map.Dart] {n : ℕ}
    {d : u.map.Dart} {c : List u.map.Dart}
    (hc : c ∈ (A.explore u.map n).holes) (hpoint : u.pt ∈ fillingVertices c)
    (hd : A.next u.map (A.explore u.map n) = some d)
    (habs : EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt (A.explore u.map (n+1)).holes = none) :
    let T := P66.pointedFrontierMark A u hc hpoint
    d ∈ c ∧
      A.distSeq u.map (EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt) (T.peels n + 1) =
        (n + 1, none) := by
  intro T
  have ht : d ∈ c := by
    by_contra hn
    have hc' : c ∈ (A.explore u.map (n+1)).holes := by
      rw [EdgePeelingAlgorithm.explore, hd]
      exact List.mem_flatMap.mpr ⟨c, hc, by simp only [ite_eq_right hn, List.mem_singleton]⟩
    exact List.find?_eq_none.mp habs c hc' (decide_eq_true hpoint)
  refine ⟨ht, ?_⟩
  let pick := EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt
  have he := T.unique n le_rfl c hc hpoint
  obtain ⟨s, hs, hseq, hfirst⟩ := T.distSeq_at (s := n) le_rfl
  change A.distSeq u.map pick (T.peels n) = (s, some (T.hole n)) at hseq
  rw [← he] at hseq hfirst
  have hstep := distSeq_succ_of_first A u.map pick hseq hs hd ht hfirst
  have hpick : pick (peelHole (A.explore u.map n).faces d (after d c)) = none := by
    apply List.find?_eq_none.mpr
    intro b hb
    have hb' : b ∈ (A.explore u.map (n+1)).holes := by
      rw [EdgePeelingAlgorithm.explore, hd]
      exact List.mem_flatMap.mpr ⟨c, hc, by simpa only [ite_eq_left ht] using hb⟩
    exact List.find?_eq_none.mp habs b hb'
  simpa only [hpick] using hstep

/-- Discovering a face cannot make a visible point internal. Both
endpoints of the peeled edge still meet the new frontier. -/
theorem pointed_frontier_absorption_is_gluing
    (A : EdgePeelingAlgorithm) {u : PMap} [Finite u.map.Dart] {n : ℕ}
    {d : u.map.Dart} {c : List u.map.Dart}
    (hc : c ∈ (A.explore u.map n).holes) (hpoint : u.pt ∈ fillingVertices c)
    (hd : A.next u.map (A.explore u.map n) = some d)
    (habs : EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt (A.explore u.map (n+1)).holes = none) :
    u.map.leftFace d ∈ (A.explore u.map n).faces := by
  let m := u.map
  let e := A.explore m n
  let e' := edgePeel e d
  have ht := (pointed_distSeq_at_frontier_absorption A hc hpoint hd habs).1
  have hF := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  have he' : A.explore m (n+1) = e' := by rw [EdgePeelingAlgorithm.explore, hd]
  have hF' : Frontier e' := he' ▸ frontier_of_reachable (perimeter_pos m) (explore_reachable A m (n+1))
  have hi : u.pt ∈ internalVertexSet e' := by
    by_contra h
    obtain ⟨b, hb, hpt⟩ := (not_internalVertexSet_iff hF' u.pt).mp h
    exact List.find?_eq_none.mp habs b (he'.symm ▸ hb) (decide_eq_true hpt)
  have hg (b : m.Dart) (hb : m.origin b = u.pt) : IsGlued e' b := by
    obtain ⟨hs, hh⟩ := hi b hb
    refine ⟨hs, ?_, ?_⟩
    · intro hb'
      obtain ⟨z, hz, hzb⟩ := List.mem_flatten.mp hb'
      exact (hh z hz).1 hzb
    · intro hb'
      obtain ⟨z, hz, hzb⟩ := List.mem_flatten.mp hb'
      exact (hh z hz).2 hzb
  have hold := (not_internalVertexSet_iff hF u.pt).mpr ⟨c, hc, hpoint⟩
  by_contra hf
  have hside : m.leftFace (m.edge d) ∈ e.faces := hF.valid.right_side c hc d ht
  have hface : m.face d ≠ d := by
    intro he
    have hper := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr he
    obtain ⟨j, hj⟩ := m.even_degree d
    omega
  have hnew (b : m.Dart) (hb : m.leftFace b = m.leftFace d) (hne : b ≠ d) : ¬ IsGlued e' b := by
    intro h
    have hne' : b ≠ m.edge d := fun he => hf (hb ▸ he.symm ▸ hside)
    have h' := (P64.isGlued_of_peel_of_ne ⟨c, hc, ht⟩ h hne hne').1
    exact hf (hb ▸ h')
  have hp₁ : m.origin d ≠ u.pt := by
    intro he
    have H := hg (m.edge (m.face.symm d))
      (by change m.target (m.face.symm d) = _; rw [← origin_face_eq_target, Equiv.apply_symm_apply, he])
    exact hnew _ (leftFace_face_symm d)
      (fun hh => by
        change m.face.symm d = d at hh
        exact hface ((congrArg m.face hh).symm.trans (m.face.apply_symm_apply d)))
      ((isGlued_edge hF' _).mp H)
  have hp₂ : m.origin (m.edge d) ≠ u.pt := by
    intro he
    exact hnew _ (leftFace_face d) hface (hg _ ((origin_face_eq_target d).trans he))
  apply hold
  intro b hb
  obtain ⟨hs, ha, he⟩ := P64.isGlued_of_peel_of_ne ⟨c, hc, ht⟩ (hg b hb)
    (fun h => hp₁ (h ▸ hb)) (fun h => hp₂ (h ▸ hb))
  exact ⟨hs, fun z hz => ⟨fun h => ha (List.mem_flatten.mpr ⟨z, hz, h⟩),
    fun h => he (List.mem_flatten.mpr ⟨z, hz, h⟩)⟩⟩

/-- On a fixed history with the point specified by a revealed side,
any measurable test of the completion has the corresponding ordinary
cylinder mass times the ratio of partition functions. -/
theorem measure_pointed_revealed_history_test
    (A : EdgePeelingAlgorithm) {m : BMap} [Finite m.Dart] {n l : ℕ}
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (hp : m.perimeter = 2 * l) {d : m.Dart} (hd : d ∈ (A.explore m n).sides)
    {S : Set BMap} (hS : MeasurableSet S) :
    pointedBoltzmannLaw q l {u | u.map ∈ S ∧ pointAtRevealedSide A n d u} =
      (partWfull q l / partWpt q l) *
        boltzmannLaw q l {u | (A.explore m n).Same (A.explore u n) ∧ u ∈ S} := by
  let E : Set BMap := {u | (A.explore m n).Same (A.explore u n) ∧ u ∈ S}
  have hE : MeasurableSet E := by
    obtain ⟨r, hr⟩ := exploreEvent_ball_invariant A m n
    exact (measurableSet_of_ball_invariant r hr).inter hS
  have he : {u : PMap | u.map ∈ S ∧ pointAtRevealedSide A n d u} =
      {u : PMap | u.map ∈ E ∧ pointAtRevealedSide A n d u} := by
    ext u
    constructor
    · rintro ⟨h, f, hf, he⟩
      exact ⟨⟨⟨f, hf⟩, h⟩, f, hf, he⟩
    · exact fun ⟨⟨_, h⟩, hf⟩ => ⟨h, hf⟩
  let T : Set PMap := {u | pointAtRevealedSide A n d u}
  rw [he]
  change pointedBoltzmannLaw q l {u | u.map ∈ E ∧ u ∈ T} = _ * boltzmannLaw q l E
  rw [pointedBoltzmannLaw_apply_fibre q l E T, boltzmannLaw_apply q l hE]
  have hc (x : {x : allMapClasses l // Quotient.out x.val ∈ E}) :
      (∑' v : {v : (Quotient.out x.val.val).Vertex //
        pointAtRevealedSide A n d ⟨Quotient.out x.val.val, v⟩}, (Quotient.out x.val.val).weight q) =
      (Quotient.out x.val.val).weight q := by
    let u := Quotient.out x.val.val
    let H := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
    obtain ⟨f, hf⟩ := x.property.1
    let v : {v : u.Vertex // pointAtRevealedSide A n d ⟨u, v⟩} :=
      ⟨u.origin (f d), ⟨f, hf, rfl⟩⟩
    let : Unique {v : u.Vertex // pointAtRevealedSide A n d ⟨u, v⟩} :=
      ⟨⟨v⟩, fun w => by
        obtain ⟨g, hg, hw⟩ := w.property
        exact Subtype.ext (hw.symm.trans (congrArg u.origin (H.isIso_eqOn hg hf hd)))⟩
    simp [tsum_fintype]
  change (∑' x : {x : allMapClasses l // Quotient.out x.val ∈ E},
      ∑' v : {v : (Quotient.out x.val.val).Vertex //
        pointAtRevealedSide A n d ⟨Quotient.out x.val.val, v⟩},
        (Quotient.out x.val.val).weight q) / partWpt q l = _
  simp_rw [hc]
  have hl : 0 < l := by have := perimeter_pos m; omega
  have hfull := ENNReal.mul_inv_cancel (partWfull_pos hq hl).ne' (partWfull_ne_top hq hl)
  let w := ∑' x : {x : allMapClasses l // Quotient.out x.val ∈ E}, (Quotient.out x.val.val).weight q
  change w / partWpt q l = partWfull q l / partWpt q l * (w / partWfull q l)
  simp only [div_eq_mul_inv]
  calc
    _ = (w * (partWpt q l)⁻¹) * (partWfull q l * (partWfull q l)⁻¹) := by
      rw [hfull, mul_one]
    _ = _ := by ac_rfl

/-- The selected ordinary readouts at a fixed revealed-point history have
their product law, with the original absolute cutoff and normalization. -/
theorem measure_pointed_revealed_restart_rectangle
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {m : BMap} [Finite m.Dart] {l n cutoff : ℕ} (hp : m.perimeter = 2 * l)
    {d : m.Dart} (hd : d ∈ (layerAlgorithm.explore m n).sides)
    {I : Type*} [Fintype I] (j : I ↪ Fin (layerAlgorithm.explore m n).holes.length)
    (a : I → List Bool) (r : I → ℕ)
    (hlabel : ∀ i, retainedSlotAddress layerAlgorithm m cutoff n (j i).val = some (a i))
    (hr : ∀ i, ∀ d ∈ (layerAlgorithm.explore m n).holes[(j i).val], boundarySideHeight m d = r i)
    (hbefore : ∀ i, ∀ t < n, ¬ LayerSettled (r i) (layerAlgorithm.explore m t))
    (B : I → Set RetainedMarkedReadout) (hB : ∀ i, MeasurableSet (B i)) :
    let E := {u : PMap | pointAtRevealedSide layerAlgorithm n d u}
    pointedBoltzmannLaw q l {u | u ∈ E ∧
      ∀ i, retainedMarkedReadout l cutoff n (r i) (a i) u.map ∈ B i} =
      pointedBoltzmannLaw q l E * ∏ i,
        ((boltzmannLaw q ((layerAlgorithm.explore m n).holes[(j i).val].length / 2)).map
          (finiteRetainedMarkedReadout l cutoff)) (B i) := by
  intro E
  let S : Set BMap := {u | ∀ i, finiteRetainedMarkedReadoutAt l cutoff n (r i) (a i) u ∈ B i}
  have hS : MeasurableSet S := by
    have he : S = ⋂ i, (finiteRetainedMarkedReadoutAt l cutoff n (r i) (a i)) ⁻¹' B i :=
      Set.ext fun u => by simp only [S, mem_ofPred_eq, mem_iInter, mem_preimage]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      measurable_finiteRetainedMarkedReadoutAt l cutoff n (r i) (a i) (hB i)
  let C := {u : BMap | (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n)}
  have hm := measure_pointed_revealed_history_test layerAlgorithm hq hp hd hS
  have hm0 := measure_pointed_revealed_history_test layerAlgorithm hq hp hd (S := univ) MeasurableSet.univ
  simp only [mem_univ, true_and, and_true] at hm0
  change pointedBoltzmannLaw q l E = _ * boltzmannLaw q l C at hm0
  have hpoint : pointedBoltzmannLaw q l {u | u ∈ E ∧
        ∀ i, retainedMarkedReadout l cutoff n (r i) (a i) u.map ∈ B i} =
      pointedBoltzmannLaw q l {u | u.map ∈ S ∧ pointAtRevealedSide layerAlgorithm n d u} := by
    apply measure_congr
    filter_upwards [ae_pointedBoltzmann_finiteDart q l] with u hu
    simp only [E, S, Set.mem_ofPred_eq, finiteRetainedMarkedReadoutAt, ite_eq_left hu]
    exact propext and_comm
  have he : boltzmannLaw q l {u | (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n) ∧
        u ∈ S} = boltzmannLaw q l {u | u ∈ C ∧
        ∀ i, retainedMarkedReadout l cutoff n (r i) (a i) u ∈ B i} := by
    apply measure_congr
    filter_upwards [P64.ae_finiteDart_boltzmannLaw q l] with u hu
    simp only [C, S, Set.mem_ofPred_eq, finiteRetainedMarkedReadoutAt, ite_eq_left hu]
  rw [hpoint, hm, he, measure_ordinary_uniformCut_marked_row_rectangle hq hp j a r hlabel hr hbefore B hB,
    ← mul_assoc, ← hm0]

/-- The conditional law for a positive-mass revealed-point cylinder
is the joint ordinary law of the selected descendant readouts. -/
theorem map_pointed_revealed_restart_row
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {m : BMap} [Finite m.Dart] {l n cutoff : ℕ} (hp : m.perimeter = 2 * l)
    {d : m.Dart} (hd : d ∈ (layerAlgorithm.explore m n).sides)
    {I : Type*} [Fintype I] (j : I ↪ Fin (layerAlgorithm.explore m n).holes.length)
    (a : I → List Bool) (r : I → ℕ)
    (hlabel : ∀ i, retainedSlotAddress layerAlgorithm m cutoff n (j i).val = some (a i))
    (hr : ∀ i, ∀ b ∈ (layerAlgorithm.explore m n).holes[(j i).val], boundarySideHeight m b = r i)
    (hbefore : ∀ i, ∀ t < n, ¬ LayerSettled (r i) (layerAlgorithm.explore m t))
    (hmass : pointedBoltzmannLaw q l {u | pointAtRevealedSide layerAlgorithm n d u} ≠ 0) :
    let E := {u : PMap | pointAtRevealedSide layerAlgorithm n d u}
    let μ := pointedBoltzmannLaw q l
    (((μ E)⁻¹ • μ.restrict E).map
      (fun u i => retainedMarkedReadout l cutoff n (r i) (a i) u.map)) =
      Measure.pi (fun i =>
        (boltzmannLaw q ((layerAlgorithm.explore m n).holes[(j i).val].length / 2)).map
          (finiteRetainedMarkedReadout l cutoff)) := by
  intro E μ
  let L (i : I) := (layerAlgorithm.explore m n).holes[(j i).val].length / 2
  let Q (i : I) := (boltzmannLaw q (L i)).map (finiteRetainedMarkedReadout l cutoff)
  let Y (u : PMap) (i : I) := retainedMarkedReadout l cutoff n (r i) (a i) u.map
  have hl : 0 < l := by have := perimeter_pos m; omega
  let : IsProbabilityMeasure μ :=
    N12.pointedBoltzmannLaw_prob q hl (partWpt_pos hq hl) (partWpt_ne_top hq hl).lt_top
  let (i : I) : IsProbabilityMeasure (Q i) := by
    have hpos : 0 < L i := hole_halfPerimeter_pos
      (frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m n))
      (List.getElem_mem (j i).isLt)
    let : IsProbabilityMeasure (boltzmannLaw q (L i)) :=
      P64.isProbabilityMeasure_boltzmannLaw hq hpos
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_finiteRetainedMarkedReadout l cutoff).aemeasurable).mpr inferInstance
  change (((μ E)⁻¹ • μ.restrict E).map Y) = Measure.pi Q
  have hY : Measurable Y := fun _ _ => trivial
  have hE : MeasurableSet E := trivial
  symm
  apply Measure.pi_eq
  intro B hB
  have htest := MeasurableSet.pi countable_univ fun i (_ : i ∈ (univ : Set I)) => hB i
  rw [Measure.map_apply hY htest, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' hE]
  have he : Y ⁻¹' univ.pi B ∩ E =
      {u | u ∈ E ∧ ∀ i, retainedMarkedReadout l cutoff n (r i) (a i) u.map ∈ B i} := by
    ext u
    simp only [mem_preimage, mem_univ_pi, mem_inter_iff, mem_ofPred_eq, Y]
    exact and_comm
  change μ E ≠ 0 at hmass
  rw [he, measure_pointed_revealed_restart_rectangle hq hp hd j a r hlabel hr hbefore B hB,
    ← mul_assoc, ENNReal.inv_mul_cancel hmass (measure_ne_top μ E), one_mul]

/-- Restore the already observed height prefix at a live address.
Proper descendant birth marks come from the restarted readout. -/
@[expose] def restoreRestartPrefix (r : ℕ) (P : ℕ → List Bool → ℝ)
    (Y : RetainedMarkedReadout) : RetainedMarkedReadout :=
  let Z := ambientizeMarkedReadout r Y
  (fun h => if h < r then P h else Z.1 h, Z.2)

theorem measurable_restoreRestartPrefix (r : ℕ) (P : ℕ → List Bool → ℝ) :
    Measurable (restoreRestartPrefix r P) := by
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro h
    by_cases hh : h < r
    · simpa only [restoreRestartPrefix, ite_eq_left hh] using
        (measurable_const (a := P h) :
          Measurable (fun _ : RetainedMarkedReadout => P h))
    · simpa only [restoreRestartPrefix, ite_eq_right hh, Function.comp_def] using
        ((measurable_pi_apply h).comp
          ((measurable_ambientizeMarkedReadout r).fst))
  · exact (measurable_ambientizeMarkedReadout r).snd

/-- Recover a child observation in the units of its own perimeter
by reading the ambient path from its activation layer. -/
@[expose] def recoverRestartObservation (r : ℕ) (factor : ℝ)
    (Z : RetainedMarkedReadout) : RetainedMarkedReadout :=
  (fun h a => factor * Z.1 (r + h) a, fun a b h p => Z.2 a b (r + h) p)

theorem measurable_recoverRestartObservation (r : ℕ) (factor : ℝ) :
    Measurable (recoverRestartObservation r factor) := by
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro h
    apply Measurable.of_eval
    intro a
    exact measurable_const.mul ((measurable_pi_apply a).comp
      ((measurable_pi_apply (r + h)).comp measurable_fst))
  · apply Measurable.of_eval
    intro a
    apply Measurable.of_eval
    intro b
    apply Measurable.of_eval
    intro h
    simpa only [recoverRestartObservation, Function.comp_def] using
      (measurable_pi_apply (r + h)).comp ((measurable_pi_apply b).comp
        ((measurable_pi_apply a).comp (measurable_snd :
          Measurable (Prod.snd : RetainedMarkedReadout → List Bool → Bool → ℕ → ℕ → Bool))))

theorem recoverRestartObservation_restoreRestartPrefix
    (r : ℕ) (P : ℕ → List Bool → ℝ) (factor : ℝ) (Z : RetainedMarkedReadout) :
    recoverRestartObservation r factor (restoreRestartPrefix r P Z) =
      (fun h a => factor * Z.1 h a, Z.2) := by
  apply Prod.ext
  · funext h a
    have hh := Nat.le_add_right r h
    simp only [recoverRestartObservation, restoreRestartPrefix, not_lt_of_ge hh, ite_false,
      ambientizeMarkedReadout, ite_eq_left hh, Nat.add_sub_cancel_left]
  · funext a b h p
    have hh := Nat.le_add_right r h
    simp only [recoverRestartObservation, restoreRestartPrefix, ambientizeMarkedReadout,
      ite_eq_left hh, Nat.add_sub_cancel_left]

/-- At a settled layer the old prefix can come from the finite stopped
history. This also applies when an ordinary sibling takes over a
retained address formerly occupied by the tag. -/
theorem retainedMarkedReadout_eq_restoreRestartPrefix
    {m u : BMap} [Finite m.Dart] (hu : HasFiniteApproximants u)
    {l cutoff n r : ℕ} (hn : FirstSettled m r n)
    (hs : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n))
    {a : List Bool} {c : List u.Dart}
    (hc : (c, some a) ∈ retainedAddresses layerAlgorithm u cutoff n) :
    retainedMarkedReadout l cutoff 0 0 a u =
      restoreRestartPrefix r (fun h v => retainedLabelAt l cutoff h m (a ++ v))
        (retainedMarkedReadout l cutoff n r a u) := by
  have hn' := (firstSettled_iff_of_same hs).mp hn
  apply Prod.ext
  · funext h v
    by_cases hh : h < r
    · simp only [retainedMarkedReadout, zero_add, restoreRestartPrefix, ite_eq_left hh]
      obtain ⟨k, hk⟩ := exists_firstSettled m (finite_hasFiniteApproximants m) h
      have hkn : k ≤ n := by
        by_contra! hnk
        exact hk.2 _ hnk (fun b hb d hd => (WithTop.coe_le_coe.mpr hh.le).trans (hn.1 b hb d hd))
      exact (retainedLabelAt_eq_of_same hk (InfBoltzmann.explore_same_prefix layerAlgorithm hkn hs)
        l cutoff (a ++ v)).symm
    · have hle : r ≤ h := Nat.le_of_not_gt hh
      simp only [retainedMarkedReadout, zero_add, restoreRestartPrefix, ambientizeMarkedReadout,
        ite_eq_right hh, ite_eq_left hle, add_tsub_cancel_of_le hle]
  · funext v bit h p
    by_cases hh : r ≤ h
    · simp only [retainedMarkedReadout, restoreRestartPrefix, ambientizeMarkedReadout,
        ite_eq_left hh, zero_add, add_tsub_cancel_of_le hh]
      exact decide_eq_decide.mpr (retainedBirthMark_iff_of_live_cut hc bit h p)
    · simp only [retainedMarkedReadout, restoreRestartPrefix, ambientizeMarkedReadout,
        ite_eq_right hh, zero_add]
      apply decide_eq_false
      intro hx
      obtain ⟨t, hnt, d, hd, hheight, _⟩ := (retainedBirthMark_iff_of_live_cut hc bit h p).mp hx
      have htr := (peel_before_firstSettled_iff hu hn' hd).mpr (hheight.trans_lt (lt_of_not_ge hh))
      exact htr.not_ge hnt

/-- Transfer a conditional filling law to ambient readouts with the
prefix fixed by the revealed history. The samples may be infinite. -/
theorem map_restoreRestartPrefix_of_history
    {W : Type*} [MeasurableSpace W] {μ : Measure W} {u : W → BMap}
    {m : BMap} [Finite m.Dart] {l cutoff n : ℕ} {I : Type*}
    (j : I → ℕ) (a : I → List Bool) (r : I → ℕ)
    (hlabel : ∀ i, retainedSlotAddress layerAlgorithm m cutoff n (j i) = some (a i))
    (hn : ∀ i, FirstSettled m (r i) n)
    (ha : ∀ᵐ w ∂μ, HasFiniteApproximants (u w) ∧
      (layerAlgorithm.explore m n).Same (layerAlgorithm.explore (u w) n))
    (hY : AEMeasurable (fun w i => retainedMarkedReadout l cutoff n (r i) (a i) (u w)) μ) :
    μ.map (fun w i => retainedMarkedReadout l cutoff 0 0 (a i) (u w)) =
      (μ.map (fun w i => retainedMarkedReadout l cutoff n (r i) (a i) (u w))).map
        (fun z i => restoreRestartPrefix (r i)
          (fun h v => retainedLabelAt l cutoff h m (a i ++ v)) (z i)) := by
  let Y (w : W) (i : I) := retainedMarkedReadout l cutoff n (r i) (a i) (u w)
  let G (z : I → RetainedMarkedReadout) (i : I) :=
    restoreRestartPrefix (r i) (fun h v => retainedLabelAt l cutoff h m (a i ++ v)) (z i)
  have he : (fun w i => retainedMarkedReadout l cutoff 0 0 (a i) (u w)) =ᵐ[μ] G ∘ Y := by
    filter_upwards [ha] with w ⟨hu, f, hf⟩
    funext i
    obtain ⟨hl, he⟩ := retainedSlotAddress_spec (hlabel i)
    let b := (retainedAddresses layerAlgorithm m cutoff n)[j i].1
    have hb : (b, some (a i)) ∈ retainedAddresses layerAlgorithm m cutoff n := by
      rw [← he, Prod.mk.eta]
      exact List.getElem_mem hl
    have hc : (b.map (across f), some (a i)) ∈ retainedAddresses layerAlgorithm (u w) cutoff n := by
      rw [retainedAddresses_map_of_history_iso layerAlgorithm cutoff hf n le_rfl]
      exact List.mem_map_of_mem hb
    exact retainedMarkedReadout_eq_restoreRestartPrefix hu (hn i) ⟨f, hf⟩ hc
  change μ.map _ = (μ.map Y).map G
  have hG : Measurable G := Measurable.of_eval fun i =>
    (measurable_restoreRestartPrefix _ _).comp (measurable_pi_apply i)
  rw [Measure.map_congr he, hG.aemeasurable.map_map_of_aemeasurable hY]

/-- The selected infinite and ordinary cut readouts restore the exact
ambient row on a stopped infinite marked history. -/
theorem map_infinite_markedDaughter_ambient_row
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (U : ℕ → Measure BMap) (hU : ∀ l ≥ 1, IsInfiniteBoltzmann q l (U l))
    {l birth slot r₀ n cutoff : ℕ} {m : BMap} [Finite m.Dart] (hl : 0 < l) (hp : m.perimeter = 2*l)
    (j : Fin (layerAlgorithm.explore m n).holes.length)
    {v : BMap} (hv : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore v n))
    (hmark : InfiniteLayerSupport v ∧ infiniteSlot layerAlgorithm v n j.val)
    (hstop : MarkedDaughterStop (fun d => (v.inside d).Infinite) birth slot r₀ n j.val)
    {I : Type*} [Fintype I] (k : I ↪ Fin (layerAlgorithm.explore m n).holes.length)
    (hk : ∀ i, k i ≠ j) (a : Fin (layerAlgorithm.explore m n).holes.length → List Bool)
    (r : Fin (layerAlgorithm.explore m n).holes.length → ℕ)
    (hlabel : ∀ i, (i = j ∨ i ∈ range k) → retainedSlotAddress layerAlgorithm m cutoff n i.val = some (a i))
    (hr : ∀ i, (i = j ∨ i ∈ range k) → ∀ d ∈ (layerAlgorithm.explore m n).holes[i], boundarySideHeight m d = r i)
    (hn : ∀ i, (i = j ∨ i ∈ range k) → FirstSettled m (r i) n)
    (hmass : U l {u : BMap | u ∈ IndexedFillingEvent (m := m) layerAlgorithm n j (fun _ => univ) ∧
      MarkedDaughterStop (fun d => (u.inside d).Infinite) birth slot r₀ n j.val} ≠ 0) :
    let E := {u : BMap | u ∈ IndexedFillingEvent (m := m) layerAlgorithm n j (fun _ => univ) ∧
      MarkedDaughterStop (fun d => (u.inside d).Infinite) birth slot r₀ n j.val}
    let L (i : Fin (layerAlgorithm.explore m n).holes.length) :=
      (layerAlgorithm.explore m n).holes[i].length / 2
    let J (i : Option I) := i.elim j k
    let Q (i : Option I) : Measure RetainedMarkedReadout :=
      i.elim ((U (L j)).map (retainedMarkedReadout l cutoff 0 0 []))
        (fun i => (boltzmannLaw q (L (k i))).map (finiteRetainedMarkedReadout l cutoff))
    ((((U l) E)⁻¹ • (U l).restrict E).map (fun u i =>
      retainedMarkedReadout l cutoff 0 0 (a (J i)) u)) =
      (Measure.pi Q).map (fun z i => restoreRestartPrefix (r (J i))
        (fun h v => retainedLabelAt l cutoff h m (a (J i) ++ v)) (z i)) := by
  intro E L J Q
  let ρ := ((U l) E)⁻¹ • (U l).restrict E
  let C : Set BMap := {u | (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n)}
  have hC : MeasurableSet C := by
    obtain ⟨R, hR⟩ := exploreEvent_ball_invariant layerAlgorithm m n
    exact measurableSet_of_ball_invariant R hR
  have hEC : E ⊆ C := fun _ h => h.1.1
  have happrox := ae_hasFiniteApproximants (hU l hl)
  have hs : ∀ᵐ u ∂ρ, HasFiniteApproximants u ∧ u.perimeter = 2 * l :=
    Measure.ae_smul_measure
      (ae_restrict_of_ae (happrox.and (P66.ae_perimeter_infiniteBoltzmann hq layerAlgorithm hl (hU l hl)))) _
  have ha : ∀ᵐ u ∂ρ, HasFiniteApproximants u ∧
      (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n) :=
    (hs.mono fun _ h => h.1).and (Measure.ae_smul_measure
      (ae_restrict_of_ae_restrict_of_subset hEC (ae_restrict_mem hC)) _)
  have hJ (i : Option I) : J i = j ∨ J i ∈ range k := by
    cases i with
    | none => exact Or.inl rfl
    | some i => exact Or.inr ⟨i, rfl⟩
  have hY : AEMeasurable (fun (u : BMap) (i : Option I) =>
      retainedMarkedReadout l cutoff n (r (J i)) (a (J i)) u) ρ :=
    aemeasurable_pi_iff.mpr fun i => aemeasurable_retainedMarkedReadout hs l cutoff n (r (J i)) (a (J i))
  change ρ.map _ = _
  rw [map_restoreRestartPrefix_of_history (fun i => (J i).val) (fun i => a (J i)) (fun i => r (J i))
    (fun i => hlabel _ (hJ i)) (fun i => hn _ (hJ i)) ha hY]
  have hQ := map_infinite_markedDaughter_readout_row hq U hU hl hp j hv hmark hstop k hk a r
    hlabel hr (fun i hi => (hn i hi).2) hmass
  have he : (fun (u : BMap) (i : Option I) => retainedMarkedReadout l cutoff n (r (J i)) (a (J i)) u) =
      fun u i => i.elim (retainedMarkedReadout l cutoff n (r j) (a j) u)
        (fun i => retainedMarkedReadout l cutoff n (r (k i)) (a (k i)) u) := by
    funext u i
    cases i <;> rfl
  rw [he, hQ]

/-- The selected live pointed and ordinary cuts recover the full
ambient row on the stopped pointed history. -/
theorem map_pointed_markedDaughter_ambient_row
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {l birth slot r₀ n cutoff : ℕ} {m : BMap} [Finite m.Dart] (hp : m.perimeter = 2*l)
    (j : Fin (layerAlgorithm.explore m n).holes.length)
    {v : PMap} (hv : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore v.map n))
    (hmark : Finite v.map.Dart ∧ pointedSlot layerAlgorithm v n j.val)
    (hstop : MarkedDaughterStop (fun d => v.pt ∈ fillingVertices d) birth slot r₀ n j.val)
    {I : Type*} [Fintype I] (k : I ↪ Fin (layerAlgorithm.explore m n).holes.length)
    (hk : ∀ i, k i ≠ j) (a : Fin (layerAlgorithm.explore m n).holes.length → List Bool)
    (r : Fin (layerAlgorithm.explore m n).holes.length → ℕ)
    (hlabel : ∀ i, (i = j ∨ i ∈ range k) → retainedSlotAddress layerAlgorithm m cutoff n i.val = some (a i))
    (hr : ∀ i, (i = j ∨ i ∈ range k) → ∀ d ∈ (layerAlgorithm.explore m n).holes[i], boundarySideHeight m d = r i)
    (hn : ∀ i, (i = j ∨ i ∈ range k) → FirstSettled m (r i) n)
    (hmass : pointedBoltzmannLaw q l {u : PMap |
      (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u.map n) ∧
        PointedInHole layerAlgorithm n j.val univ u ∧
        MarkedDaughterStop (fun d => u.pt ∈ fillingVertices d) birth slot r₀ n j.val} ≠ 0) :
    let E := {u : PMap | (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u.map n) ∧
      PointedInHole layerAlgorithm n j.val univ u ∧
      MarkedDaughterStop (fun d => u.pt ∈ fillingVertices d) birth slot r₀ n j.val}
    let L (i : Fin (layerAlgorithm.explore m n).holes.length) :=
      (layerAlgorithm.explore m n).holes[i].length / 2
    let J (i : Option I) := i.elim j k
    let F := finiteRetainedMarkedReadout l cutoff
    let Q (i : Option I) : Measure RetainedMarkedReadout :=
      i.elim ((pointedBoltzmannLaw q (L j)).map (fun p => F p.map))
        (fun i => (boltzmannLaw q (L (k i))).map F)
    let μ := pointedBoltzmannLaw q l
    (((μ E)⁻¹ • μ.restrict E).map (fun u i =>
      retainedMarkedReadout l cutoff 0 0 (a (J i)) u.map)) =
      (Measure.pi Q).map (fun z i => restoreRestartPrefix (r (J i))
        (fun h v => retainedLabelAt l cutoff h m (a (J i) ++ v)) (z i)) := by
  intro E L J F Q μ
  let ρ := (μ E)⁻¹ • μ.restrict E
  have hE : MeasurableSet E := trivial
  have hsupport : ∀ᵐ u ∂ρ, u ∈ E ∧ Finite u.map.Dart :=
    Measure.ae_smul_measure
      ((ae_restrict_mem hE).and (ae_restrict_of_ae (ae_pointedBoltzmann_finiteDart q l))) _
  have ha : ∀ᵐ u ∂ρ, HasFiniteApproximants u.map ∧
      (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u.map n) := by
    filter_upwards [hsupport] with u hu
    let : Finite u.map.Dart := hu.2
    exact ⟨finite_hasFiniteApproximants u.map, hu.1.1⟩
  have hJ (i : Option I) : J i = j ∨ J i ∈ range k := by
    cases i with
    | none => exact Or.inl rfl
    | some i => exact Or.inr ⟨i, rfl⟩
  have hY : Measurable (fun (u : PMap) (i : Option I) =>
      retainedMarkedReadout l cutoff n (r (J i)) (a (J i)) u.map) := fun _ _ => trivial
  change ρ.map _ = _
  rw [map_restoreRestartPrefix_of_history (fun i => (J i).val) (fun i => a (J i)) (fun i => r (J i))
    (fun i => hlabel _ (hJ i)) (fun i => hn _ (hJ i)) ha hY.aemeasurable]
  have hQ := map_pointed_markedDaughter_readout_row hq hp j hv hmark hstop k hk a r
    hlabel hr (fun i hi => (hn i hi).2) hmass
  have he : (fun (u : PMap) (i : Option I) => retainedMarkedReadout l cutoff n (r (J i)) (a (J i)) u.map) =ᵐ[ρ]
      fun u i => i.elim (finiteRetainedMarkedReadoutAt l cutoff n (r j) (a j) u.map)
        (fun i => finiteRetainedMarkedReadoutAt l cutoff n (r (k i)) (a (k i)) u.map) := by
    filter_upwards [hsupport] with u hu
    funext i
    cases i <;> simp only [J, Option.elim, finiteRetainedMarkedReadoutAt, ite_eq_left hu.2]
  rw [Measure.map_congr he, hQ]

/-- The restarted readouts and the fixed pre-restart observations
recover the full ambient row on a revealed-point cylinder. -/
theorem map_pointed_revealed_restart_ambient_row
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {m : BMap} [Finite m.Dart] {l n cutoff : ℕ} (hp : m.perimeter = 2 * l)
    {d : m.Dart} (hd : d ∈ (layerAlgorithm.explore m n).sides)
    {I : Type*} [Fintype I] (j : I ↪ Fin (layerAlgorithm.explore m n).holes.length)
    (a : I → List Bool) (r : I → ℕ)
    (hlabel : ∀ i, retainedSlotAddress layerAlgorithm m cutoff n (j i).val = some (a i))
    (hr : ∀ i, ∀ b ∈ (layerAlgorithm.explore m n).holes[(j i).val], boundarySideHeight m b = r i)
    (hn : ∀ i, FirstSettled m (r i) n)
    (hmass : pointedBoltzmannLaw q l {u | pointAtRevealedSide layerAlgorithm n d u} ≠ 0) :
    let E := {u : PMap | pointAtRevealedSide layerAlgorithm n d u}
    let μ := pointedBoltzmannLaw q l
    let Q (i : I) := (boltzmannLaw q ((layerAlgorithm.explore m n).holes[(j i).val].length / 2)).map
      (finiteRetainedMarkedReadout l cutoff)
    (((μ E)⁻¹ • μ.restrict E).map (fun u i => retainedMarkedReadout l cutoff 0 0 (a i) u.map)) =
      (Measure.pi Q).map (fun z i => restoreRestartPrefix (r i)
        (fun h v => retainedLabelAt l cutoff h m (a i ++ v)) (z i)) := by
  intro E μ Q
  let ρ := (μ E)⁻¹ • μ.restrict E
  have hE : MeasurableSet E := trivial
  have ha : ∀ᵐ u ∂ρ, HasFiniteApproximants u.map ∧
      (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u.map n) := by
    have H := Measure.ae_smul_measure
      ((ae_restrict_mem hE).and (ae_restrict_of_ae (ae_pointedBoltzmann_finiteDart q l))) ((μ E)⁻¹)
    filter_upwards [H] with u hu
    let : Finite u.map.Dart := hu.2
    obtain ⟨f, hf, _⟩ := hu.1
    exact ⟨finite_hasFiniteApproximants u.map, f, hf⟩
  have hY : Measurable (fun (u : PMap) i => retainedMarkedReadout l cutoff n (r i) (a i) u.map) :=
    fun _ _ => trivial
  rw [map_restoreRestartPrefix_of_history (fun i => (j i).val) a r hlabel hn ha hY.aemeasurable,
    map_pointed_revealed_restart_row hq hp hd j a r hlabel hr (fun i => (hn i).2) hmass]

/-- Assemble the exact law of a seeded row on countably many stopped
histories. The selector may specify a mode as well as a perimeter, so a
slot can use the tagged seed, an ordinary seed, or a deterministic empty
readout. The conditional laws are only needed on positive-mass histories. -/
theorem measurePreserving_selected_restart_row
    {W A E I K : Type*} [Fintype I] [MeasurableSpace W] [MeasurableSpace A]
    [Countable A] [MeasurableSingletonClass A] [MeasurableSpace E]
    [Encodable K] [Nonempty K]
    {V : I → Type*} [∀ i, MeasurableSpace (V i)]
    (μ : Measure W) [IsProbabilityMeasure μ] (σ : ∀ i, Measure (V i))
    [∀ i, IsProbabilityMeasure (σ i)]
    {H : W → A} (hH : Measurable H) {Y : W → I → E} (hY : AEMeasurable Y μ)
    (mode : A → I → K) (Q : I → K → Measure E)
    [∀ i k, IsProbabilityMeasure (Q i k)] (X : ∀ i, K → V i → E)
    (hX : ∀ i k, MeasurePreserving (X i k) (σ i) (Q i k))
    (hcond : ∀ a, μ (H ⁻¹' {a}) ≠ 0 →
      (((μ (H ⁻¹' {a}))⁻¹ • μ.restrict (H ⁻¹' {a})).map Y) =
        Measure.pi (fun i => Q i (mode a i))) :
    MeasurePreserving (fun w : A × ((i : I) → V i) =>
      (w.1, fun i => X i (mode w.1 i) (w.2 i))) ((μ.map H).prod (Measure.pi σ))
      (μ.map (fun w => (H w, Y w))) := by
  let decode (k : ℕ) : K := (Encodable.decode (α := K) k).getD (Classical.choice inferInstance)
  have hdecode (k : K) : decode (Encodable.encode k) = k := by
    simp [decode]
  let p (a : A) (i : I) := Encodable.encode (mode a i)
  let Y' := hY.mk Y
  have hY' : Measurable Y' := hY.measurable_mk
  have hreplace : (fun w => (H w, Y w)) =ᵐ[μ] fun w => (H w, Y' w) :=
    hY.ae_eq_mk.mono fun w hw => congrArg (fun y => (H w, y)) hw
  rw [Measure.map_congr hreplace]
  have he (a : A) (i : I) : decode (p a i) = mode a i := hdecode _
  have law := measurePreserving_appendRestartRow_of_cylinders μ σ hH hY'
    (measurable_of_countable p) (fun i k => Q i (decode k))
    (fun i k => X i (decode k)) (fun i k => hX i (decode k))
  have hupdate : appendRestartRow p (fun i k => X i (decode k)) =
      (fun w : A × ((i : I) → V i) => (w.1, fun i => X i (mode w.1 i) (w.2 i))) := by
    funext w
    change (w.1, fun i => X i (decode (p w.1 i)) (w.2 i)) = _
    simp only [he]
  rw [hupdate] at law
  simp only [he] at law
  apply law
  intro a T hT
  let C := H ⁻¹' {a}
  let B := univ.pi T
  have hB : MeasurableSet B := MeasurableSet.pi countable_univ fun i _ => hT i
  have htest : {w | H w = a ∧ Y' w ∈ B} = Y' ⁻¹' B ∩ C := by
    ext w
    exact and_comm
  change μ {w | H w = a ∧ Y' w ∈ B} = μ C * ∏ i, Q i (mode a i) (T i)
  rw [htest, ← Measure.restrict_apply (hY' hB), ← Measure.map_apply hY' hB]
  by_cases h0 : μ C = 0
  · simp [Measure.restrict_eq_zero.mpr h0, h0]
  · have hh := hcond a h0
    have hy : Y =ᵐ[(μ C)⁻¹ • μ.restrict C] Y' :=
      Measure.ae_smul_measure (ae_restrict_of_ae hY.ae_eq_mk) _
    rw [Measure.map_congr hy, Measure.map_smul _ hY'.aemeasurable] at hh
    have H := congrArg (fun m : Measure (I → E) => m B) hh
    rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi] at H
    rw [← H, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top μ C), one_mul]

open BGW.Skorokhod (DLoc)
open N6 N21 N28

/-- The selected live switch on the original cell array has the full
driving-array law. Tests can keep the stopped history and the tagged
row while reading the retained genealogy from the continuing mother. -/
theorem lintegral_original_switch_readouts
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    {α x q : ℝ} (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    (e : ℕ → JumpCutIndex) (n : ℕ)
    {F : (ℝ≥0 × DLoc) × (DrivingArray × DrivingArray × (ℕ → DrivingArray)) → ℝ≥0∞}
    (hF : Measurable F)
    (hrows : ∀ (H : ℝ≥0 × DLoc) (R : KilledDriver) (D D' : SwitchSlot → DrivingArray),
      (∀ k, switchActive (switchAge α x H) (switchPrefix α hx H).1
        (motherPath α (switchMass x H) R) k → D k = D' k) →
        F (H, switchTrees R D) = F (H, switchTrees R D')) :
    let d (w : Ω) : KilledDriver := drivingArray hξ w []
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    let D (w : Ω) (j : ℕ) (u : Ulam) := drivingArray hξ w (u ++ [j])
    let U := {w | firstLiveJump e n (d w)}
    let M := μ.map (drivingArray hξ)
    (∫⁻ w in U, F (H w, originalSwitchTrees α hx D₀ (e n) (d w) (D w)) ∂μ) =
      ∫⁻ p, F p ∂(((μ.restrict U).map H).prod (M.prod (M.prod (Measure.infinitePi fun _ : ℕ => M)))) := by
  have hG : Measurable (fun p : KilledDriver × (ℕ → DrivingArray) =>
      F (jumpCutHistory (e n) p.1.1, originalSwitchTrees α hx D₀ (e n) p.1 p.2)) :=
    hF.comp (((measurable_jumpCutHistory (e n)).comp measurable_fst.fst).prodMk
      (measurable_originalSwitchTrees α hx D₀ (e n)))
  exact (lintegral_rootRows_firstLiveJump hξ e n hG).trans
    (lintegral_liveSwitchTrees hξ D₀ hx hq hneg e n hF hrows)

/-- The continuous same-address cutoff handoff applies almost surely
at every live label under the genealogical tilt. The lower-root area
tilt can use its generational cylinder law here as well. -/
theorem ae_tilted_cell_tagged_freeze_switch_of_label
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {α x ω : ℝ} {P : Measure (Ω × (ℕ → ℕ))}
    (h : IsCellDriving c ξ ζ μ) (hP : IsTiltedLaw α x ξ ζ μ ω P)
    (hc : c.levy (Iic (-Real.log 2)) = 0) :
    ∀ᵐ w ∂P, ∀ n r j, labelDaughter α x (ξ w.1) (ζ w.1) w.2 n r = some j →
      let t := (labelBirthTime α x (ξ w.1) (ζ w.1) w.2 n r).toNNReal
      let g s := (taggedPath α x (ξ w.1) (ζ w.1) w.2 s).1
      let f := cell α x (ξ w.1) (ζ w.1) (leafAncestor w.2 n)
      ∀ b : ℝ, g t ≤ b → b < drop g t →
        j = w.2 n ∧ f (negJumpTime f j).toNNReal = drop g t ∧
          ∀ s, leafAncestor w.2 (n+1) ∉ retainedBirths α x b (ξ w.1) (ζ w.1) s := by
  filter_upwards [ae_leafAncestor_birthTime_ne_top h hP, ae_tilted_strictDaughter h hP hc]
    with w hfin hstrict
  intro n r j hj
  dsimp only
  intro b hb hside
  let f := cell α x (ξ w.1) (ζ w.1) (leafAncestor w.2 n)
  have he := hfin (n+1)
  rw [leafAncestor_succ, birthTime, ENNReal.add_ne_top] at he
  have hjf : negJumpTime f j ≠ ⊤ := ne_top_of_le_ne_top he.2 (N28.labelDaughter_some_spec hj).1
  have hpos : 0 < negJump f (negJumpTime f j).toNNReal := by
    obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp hjf
    rw [negJumpTime_of_rank hs, ENNReal.toNNReal_coe]
    exact hs.1
  exact cell_tagged_freeze_switch_of_label (fun u => (h.isDriver u).cadlag w.1)
    (fun u => (h.isDriver u).zero w.1) hfin hj (hstrict _ _ hpos) hb hside

open Filter K4InverseSampling
open scoped Topology

/-- Under the pointed peeling-mesh coupling, the last pre-absorption
perimeter vanishes in the original mass scale. -/
theorem tendsto_pointed_perimeter_before_absorption
    (A : EdgePeelingAlgorithm) (m : ℕ → PMap) (l : ℕ → ℕ) (k : ℕ → ℕ)
    (a : ℕ → ℝ≥0) (X : Path) (τ : ℝ≥0∞)
    (hJ : J1Tendsto (fun n => meshPath (a n) (fun j => (A.perimPointed (m n) j : ℝ) / l n)) X)
    (hsmall : SmallBeforeAbsorption τ X)
    (hpos : ∀ t ∈ beforeAbsorption τ, 0 < X t)
    (hstay : SmallAfterEntrance (fun n j => (A.perimPointed (m n) j : ℝ) / l n))
    (hdeath : ∀ n, (A.distSeq (m n).map
      (EdgePeelingAlgorithm.pickPointed (m n).map.toRootedMap (m n).pt) (k n + 1)).2 = none) :
    Tendsto (fun n => (A.perimPointed (m n) (k n) : ℝ) / l n) atTop (𝓝 0) := by
  let U (n j : ℕ) := (A.perimPointed (m n) j : ℝ) / l n
  let pick (n : ℕ) := EdgePeelingAlgorithm.pickPointed (m n).map.toRootedMap (m n).pt
  have hzero (n j : ℕ) (hj : k n + 1 ≤ j) : U n j = 0 := by
    have H (j : ℕ) (hj : k n + 1 ≤ j) : (A.distSeq (m n).map (pick n) j).2 = none := by
      induction j, hj using Nat.le_induction with
      | base => exact hdeath n
      | succ j _ ih =>
        rw [EdgePeelingAlgorithm.distSeq]
        have he : A.distSeq (m n).map (pick n) j = ((A.distSeq (m n).map (pick n) j).1, none) :=
          Prod.ext rfl ih
        rw [he]
        rfl
    have H' := H j hj
    dsimp only [pick] at H'
    simp [U, EdgePeelingAlgorithm.perimPointed, EdgePeelingAlgorithm.distHalfPerim, H']
  obtain ⟨c, _, hc⟩ := hJ
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨ε, hε, htail⟩ := hstay (δ / 2) (by positivity)
  obtain ⟨T, hT, _, hTε⟩ := hsmall (ε / 2) (by positivity)
  have hXT : 0 < X T := hpos T hT
  let e := min (X T) (ε / 2)
  have he : 0 < e := lt_min hXT (by positivity)
  filter_upwards [htail, Metric.tendstoUniformlyOn_iff.mp (hc T) e he] with n hn hnear
  let i := ⌊(((a n) * (c n T) : ℝ≥0) : ℝ)⌋₊
  have hi : dist (X T) (U n i) < e := hnear T le_rfl
  rw [Real.dist_eq, abs_lt] at hi
  have hXi : 0 < U n i := by linarith [hi.2, min_le_left (X T) (ε / 2)]
  have hik : i ≤ k n := by
    by_contra! h
    exact hXi.ne' (hzero n i (Nat.succ_le_of_lt h))
  have hiε : U n i ≤ ε := by
    have hT' := hTε T le_rfl
    rw [abs_of_pos hXT] at hT'
    linarith [hi.1, min_le_right (X T) (ε / 2)]
  rw [Real.dist_eq, sub_zero]
  exact (hn i (k n) hik hiε).trans_lt (by linarith)

/-- On the pointed coupling, the peel that absorbs the mark has no
daughter above a positive macroscopic cutoff for all sufficiently
large perimeters. -/
theorem eventually_pointed_absorption_below_cutoff
    (A : EdgePeelingAlgorithm) (m : ℕ → PMap) [∀ i, Finite (m i).map.Dart]
    (l n cutoff : ℕ → ℕ) (hl : ∀ i, 0 < l i)
    (a : ℕ → ℝ≥0) (X : Path) (τ : ℝ≥0∞)
    (hJ : J1Tendsto (fun i => meshPath (a i) (fun j => (A.perimPointed (m i) j : ℝ) / l i)) X)
    (hsmall : SmallBeforeAbsorption τ X) (hpos : ∀ t ∈ beforeAbsorption τ, 0 < X t)
    (hstay : SmallAfterEntrance (fun i j => (A.perimPointed (m i) j : ℝ) / l i))
    {d : ∀ i, (m i).map.Dart} {c : ∀ i, List (m i).map.Dart}
    (hc : ∀ i, c i ∈ (A.explore (m i).map (n i)).holes)
    (hpoint : ∀ i, (m i).pt ∈ fillingVertices (c i))
    (hd : ∀ i, A.next (m i).map (A.explore (m i).map (n i)) = some (d i))
    (habs : ∀ i, EdgePeelingAlgorithm.pickPointed (m i).map.toRootedMap (m i).pt
      (A.explore (m i).map (n i + 1)).holes = none)
    {b : ℝ} (hb : 0 < b) (hcut : Tendsto (fun i => (cutoff i : ℝ) / l i) atTop (𝓝 b)) :
    ∀ᶠ i in atTop, ∀ z ∈ peelHole (A.explore (m i).map (n i)).faces (d i) (after (d i) (c i)),
      z.length / 2 ≤ cutoff i := by
  let T (i : ℕ) := P66.pointedFrontierMark A (m i) (hc i) (hpoint i)
  let k (i : ℕ) := (T i).peels (n i)
  have he (i : ℕ) := pointed_distSeq_at_frontier_absorption A (hc i) (hpoint i) (hd i) (habs i)
  have hdeath (i : ℕ) : (A.distSeq (m i).map
      (EdgePeelingAlgorithm.pickPointed (m i).map.toRootedMap (m i).pt) (k i + 1)).2 = none :=
    congrArg Prod.snd (he i).2
  have hlast (i : ℕ) : A.perimPointed (m i) (k i) = (c i).length / 2 := by
    obtain ⟨s, _, hseq, _⟩ := (T i).distSeq_at (s := n i) le_rfl
    have H := (T i).unique _ le_rfl _ (hc i) (hpoint i)
    rw [← H] at hseq
    change ((A.distSeq (m i).map
      (EdgePeelingAlgorithm.pickPointed (m i).map.toRootedMap (m i).pt) (k i)).2.map
      List.length).getD 0 / 2 = _
    rw [show A.distSeq (m i).map (EdgePeelingAlgorithm.pickPointed (m i).map.toRootedMap (m i).pt)
      (k i) = (s, some (c i)) from hseq]
    rfl
  have ht := tendsto_pointed_perimeter_before_absorption A m l k a X τ hJ hsmall hpos hstay hdeath
  filter_upwards [ht.eventually_lt hcut hb] with i hi z hz
  have hli : (0 : ℝ) < l i := Nat.cast_pos.mpr (hl i)
  have hmass := (div_lt_div_iff_of_pos_right hli).mp hi
  rw [hlast] at hmass
  have hc' : (c i).length / 2 < cutoff i := by exact_mod_cast hmass
  have hz' : z.length ≤ (after (d i) (c i)).length := by
    rw [peelHole_eq_gluingDaughters
      (pointed_frontier_absorption_is_gluing A (hc i) (hpoint i) (hd i) (habs i))] at hz
    rcases (show z = gluingFront (d i) (c i) ∨ z = gluingBack (d i) (c i) by simpa using
      (List.mem_filter.mp hz).1) with rfl | rfl
    · exact (List.takeWhile_sublist _).length_le
    · exact ((List.drop_sublist _ _).trans (List.dropWhile_sublist _)).length_le
  have ha := congrArg List.length (cons_after (he i).1)
  simp only [List.length_cons, List.length_rotate] at ha
  have hzle : z.length ≤ (c i).length := by omega
  exact (Nat.div_le_div_right hzle).trans hc'.le

end GrowthFragmentationMartingales.T68W
