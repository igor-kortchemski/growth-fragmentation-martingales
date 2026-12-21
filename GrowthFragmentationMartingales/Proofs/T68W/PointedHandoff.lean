/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.PointedSiblingObservation
public import GrowthFragmentationMartingales.Proofs.T68W.SettledTaggedRestart
public import GrowthFragmentationMartingales.Proofs.T68R.ContinuationScaling
public import GrowthFragmentationMartingales.Proofs.T68R.ConditionalMapJoin

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68W

open T68 T68R P66

/-- At the settled layer of a handoff, the root address remains
at its uniform continuation height in a slot distinct from the mark. -/
@[expose] def RootHandoffCandidate (cutoff : ℕ) (m : BMap) (n j : ℕ) : Prop :=
  ∃ r i, FirstSettled m (r + 1) n ∧ i ≠ j ∧
    retainedSlotAddress layerAlgorithm m cutoff n i = some [] ∧
    ∃ c, (layerAlgorithm.explore m n).holes[i]? = some c ∧
      ∀ d ∈ c, exploredHeight (layerAlgorithm.explore m n) (m.edge d) = ((r + 1 : ℕ) : WithTop ℕ)

/-- Take the first common settled layer exhibiting an ordinary
continuation of the root while the point is still in a live slot. -/
@[expose] def PointedRootHandoffStop (cutoff : ℕ) (u : PMap) (n j : ℕ) : Prop :=
  RootHandoffCandidate cutoff u.map n j ∧
    ∀ k < n, ∀ i, pointedSlot layerAlgorithm u k i → ¬ RootHandoffCandidate cutoff u.map k i

private theorem rootHandoffCandidate_of_same {m v : BMap} [Finite m.Dart] [Finite v.Dart]
    {cutoff n j : ℕ} (h : (layerAlgorithm.explore m n).Same (layerAlgorithm.explore v n))
    (hC : RootHandoffCandidate cutoff m n j) : RootHandoffCandidate cutoff v n j := by
  obtain ⟨r, i, hr, hij, ha, c, hc, hl⟩ := hC
  obtain ⟨f, hf⟩ := h
  let F := valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m n)
  refine ⟨r, i, (firstSettled_iff_of_same ⟨f, hf⟩).mp hr, hij,
    (retainedSlotAddress_eq_of_finite_history ⟨f, hf⟩).trans ha, c.map (across f), ?_, ?_⟩
  · rw [hf.holes, List.getElem?_map, hc, Option.map_some]
  · intro d hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
    exact (exploredHeight_across hf F (F.right_side c (List.mem_of_getElem? hc) d' hd')).trans (hl d' hd')

private theorem pointedSlot_unique {u : PMap} [Finite u.map.Dart] {n i j : ℕ}
    (hi : pointedSlot layerAlgorithm u n i) (hj : pointedSlot layerAlgorithm u n j) : i = j := by
  let c := (layerAlgorithm.explore u.map n).holes[i]'hi.1
  let d := (layerAlgorithm.explore u.map n).holes[j]'hj.1
  have hc : (layerAlgorithm.explore u.map n).holes[i]? = some c := List.getElem?_eq_getElem hi.1
  have hd : (layerAlgorithm.explore u.map n).holes[j]? = some d := List.getElem?_eq_getElem hj.1
  have he := pointed_hole_unique layerAlgorithm u n (List.mem_of_getElem? hc)
    (List.mem_of_getElem? hd) (hi.2 c hc).1 (hj.2 d hd).1
  exact frontier_slot_eq (frontier_of_reachable (perimeter_pos u.map) (explore_reachable layerAlgorithm u.map n))
    (he ▸ hc) hd

private theorem pointedSlot_of_same_prefix {u v : PMap} [Finite u.map.Dart] [Finite v.map.Dart]
    {n j k i : ℕ} (h : (layerAlgorithm.explore u.map n).Same (layerAlgorithm.explore v.map n))
    (hu : pointedSlot layerAlgorithm u n j) (hv : pointedSlot layerAlgorithm v n j)
    (hk : k ≤ n) (hi : pointedSlot layerAlgorithm u k i) : pointedSlot layerAlgorithm v k i := by
  obtain ⟨f, hf⟩ := h
  let c := (layerAlgorithm.explore u.map n).holes[j]'hu.1
  let d := (layerAlgorithm.explore v.map n).holes[j]'hv.1
  have hc : (layerAlgorithm.explore u.map n).holes[j]? = some c := List.getElem?_eq_getElem hu.1
  have hd : (layerAlgorithm.explore v.map n).holes[j]? = some d := List.getElem?_eq_getElem hv.1
  let T := pointedFrontierMark layerAlgorithm u (List.mem_of_getElem? hc) (hu.2 c hc).1
  let V := pointedFrontierMark layerAlgorithm v (List.mem_of_getElem? hd) (hv.2 d hd).1
  have hT : (layerAlgorithm.explore u.map n).holes[j]? = some (T.hole n) :=
    hc.trans (congrArg some (T.unique n le_rfl _ (List.mem_of_getElem? hc) (hu.2 c hc).1))
  have hV : (layerAlgorithm.explore v.map n).holes[j]? = some (V.hole n) :=
    hd.trans (congrArg some (V.unique n le_rfl _ (List.mem_of_getElem? hd) (hv.2 d hd).1))
  let H := peelHistoryMap_of_historyIso layerAlgorithm hf
  have hmatch : (T.hole n).map (across f) = V.hole n := by
    rw [H.holes n le_rfl, List.getElem?_map, hT, Option.map_some] at hV
    exact Option.some.inj hV
  let e := (layerAlgorithm.explore u.map k).holes[i]'hi.1
  have he : (layerAlgorithm.explore u.map k).holes[i]? = some e := List.getElem?_eq_getElem hi.1
  have hTk := he.trans (congrArg some (T.unique k hk _ (List.mem_of_getElem? he) (hi.2 e he).1))
  have hiV : (layerAlgorithm.explore v.map k).holes[i]? = some (V.hole k) := by
    rw [H.holes k hk, List.getElem?_map, hTk, Option.map_some, T.map_of_terminal H V hmatch k hk]
  exact ⟨(List.getElem?_eq_some_iff.mp hiV).1,
    (pointedInHole_univ_iff layerAlgorithm hiV).mpr (V.marked k hk)⟩

theorem isMarkedHistoryStop_pointedRootHandoff (cutoff : ℕ) :
    IsMarkedHistoryStop layerAlgorithm PMap.map
      (fun u n j => Finite u.map.Dart ∧ pointedSlot layerAlgorithm u n j)
      (PointedRootHandoffStop cutoff) := by
  refine ⟨?_, ?_, fun h => h.2.1⟩
  · intro u v n j h hu hv
    let : Finite u.map.Dart := hu.1
    let : Finite v.map.Dart := hv.1
    let F (z : BMap) := valid_of_edgeReachable (perimeter_pos z) (explore_reachable layerAlgorithm z n)
    have h' := same_symm (F u.map) (F v.map) h
    have H {w z : PMap} [Finite w.map.Dart] [Finite z.map.Dart]
        (h : (layerAlgorithm.explore w.map n).Same (layerAlgorithm.explore z.map n))
        (h' : (layerAlgorithm.explore z.map n).Same (layerAlgorithm.explore w.map n))
        (hu : pointedSlot layerAlgorithm w n j) (hv : pointedSlot layerAlgorithm z n j)
        (hp : PointedRootHandoffStop cutoff w n j) : PointedRootHandoffStop cutoff z n j := by
      refine ⟨rootHandoffCandidate_of_same h hp.1, fun k hk i hi hc => ?_⟩
      have hi' := pointedSlot_of_same_prefix (u := z) (v := w) h' hv hu hk.le hi
      obtain ⟨f, hf⟩ := h'
      exact hp.2 k hk i hi'
        (rootHandoffCandidate_of_same ⟨f, finite_history_prefix_iso layerAlgorithm hk.le hf⟩ hc)
    exact ⟨H h h' hu.2 hv.2, H h' h hv.2 hu.2⟩
  · intro u n j n' j' hu hs hv ht
    let : Finite u.map.Dart := hu.1
    have he : n = n' := le_antisymm
      (le_of_not_gt fun h => hs.2 n' h j' hv.2 ht.1)
      (le_of_not_gt fun h => ht.2 n h j hu.2 hs.1)
    subst n'
    exact ⟨rfl, pointedSlot_unique hu.2 hv.2⟩

/-- The selected handoff is a countable marked stopped cylinder. -/
abbrev PointedRootHandoffCylinder (l cutoff : ℕ) :=
  MarkedStopCylinder layerAlgorithm l PMap.map (fun u n j => Finite u.map.Dart ∧ pointedSlot layerAlgorithm u n j)
    (PointedRootHandoffStop cutoff)

theorem exists_measurable_pointedRootHandoff_code (q : ℕ → NNReal) (l cutoff : ℕ) :
    ∃ H : PMap → Unit ⊕ PointedRootHandoffCylinder l cutoff, Measurable H ∧
      ∀ᵐ u ∂pointedBoltzmannLaw q l, (∀ E, H u = Sum.inr E ↔ u ∈ E.val) ∧
        (H u ≠ Sum.inl () ↔ ∃ n j, (Finite u.map.Dart ∧ pointedSlot layerAlgorithm u n j) ∧
          PointedRootHandoffStop cutoff u n j) := by
  apply exists_measurable_markedStopCylinder_code (isMarkedHistoryStop_pointedRootHandoff cutoff)
  · filter_upwards [ae_pointedBoltzmann_finiteDart q l, ae_pointedBoltzmann_perimeter q l] with u hu hp
    let : Finite u.map.Dart := hu
    exact ⟨finite_hasFiniteApproximants u.map, hp⟩
  · intros
    exact MeasurableSet.nullMeasurableSet (by trivial)

private theorem retainedLabelAt_zero_off_root_before_cut
    {m : BMap} [Finite m.Dart] {l cutoff n r : ℕ} (hn : FirstSettled m r n)
    {c : List m.Dart} (hc : (c, some []) ∈ retainedAddresses layerAlgorithm m cutoff n)
    {h : ℕ} (hh : h < r) {a : List Bool} (ha : a ≠ []) :
    retainedLabelAt l cutoff h m a = 0 := by
  obtain ⟨k, hk⟩ := exists_firstSettled m (finite_hasFiniteApproximants m) h
  have hkn : k ≤ n := by
    by_contra! hnk
    exact hk.2 _ hnk (fun b hb d hd => (WithTop.coe_le_coe.mpr hh.le).trans (hn.1 b hb d hd))
  obtain ⟨v, w, hv, hw⟩ := exists_retainedAddress_prefix_of_le layerAlgorithm m cutoff hkn hc
  replace hv : (v, some []) ∈ retainedAddresses layerAlgorithm m cutoff k :=
    List.prefix_nil.mp hw ▸ hv
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hv
  have hI := (List.getElem?_eq_some_iff.mp hi).1
  have hi' := congrArg Prod.snd ((List.getElem?_eq_some_iff.mp hi).2)
  rw [retainedLabelAt_of_firstSettled hk, dite_eq_right]
  rintro ⟨j, hj⟩
  have H := List.pairwise_iff_getElem.mp (retainedAddresses_incomparable layerAlgorithm m cutoff k)
  rcases lt_trichotomy i j.val with hlt | he | hgt
  · exact (H _ _ hI j.isLt hlt [] a hi' hj).1 List.nil_prefix
  · exact ha (Option.some.inj (hj.symm.trans (he ▸ hi')))
  · exact (H _ _ j.isLt hI hgt a [] hj hi').2 List.nil_prefix

/-- The selected height prefix and the own-unit continuation recover
both coordinates of the entire ambient readout. -/
theorem restoreRestartPrefix_recover_own_units {l p : ℕ} (hl : 0 < l) (hp : 0 < p)
    (r : ℕ) (P : ℕ → List Bool → ℝ) (Z : RetainedMarkedReadout) :
    restoreRestartPrefix r P
      (scaleMarkedReadoutMass ((p : ℝ) / l)
        (recoverRestartObservation r ((l : ℝ) / p) (restoreRestartPrefix r P Z))) =
      restoreRestartPrefix r P Z := by
  rw [recoverRestartObservation_restoreRestartPrefix]
  have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hscale : ((p : ℝ) / l) * ((l : ℝ) / p) = 1 := by field_simp
  congr 1
  apply Prod.ext
  · funext h a
    change ((p : ℝ) / l) * (((l : ℝ) / p) * Z.1 h a) = Z.1 h a
    rw [← mul_assoc, hscale, one_mul]
  · rfl

/-- On a selected handoff cylinder the same root address has an
ordinary restart. Its old height prefix is measurable in the stopped
history, and the fresh observation is in the child's own units. -/
theorem measure_pointedRootHandoff_own_units_rectangle
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {l cutoff : ℕ} (hl : 0 < l) (E : PointedRootHandoffCylinder l cutoff) :
    ∃ (r n p i : ℕ) (prefixPath : ℕ → List Bool → ℝ), 0 < p ∧
      0 < r ∧ (∀ h < r, ∀ a ≠ [], prefixPath h a = 0) ∧
      (∀ u ∈ E.val, FirstSettled u.map r n ∧ slotHalfPerim layerAlgorithm u.map n i = p ∧
        retainedSlotAddress layerAlgorithm u.map cutoff n i = some [] ∧
        (∃ j, pointedSlot layerAlgorithm u n j ∧ PointedRootHandoffStop cutoff u n j) ∧
        (∀ c, (layerAlgorithm.explore u.map n).holes[i]? = some c → ∀ e ∈ c,
          exploredHeight (layerAlgorithm.explore u.map n) (u.map.edge e) = (r : WithTop ℕ)) ∧
        (∀ h < r, ∀ a, retainedLabelAt l cutoff h u.map a = prefixPath h a) ∧
        let Z := retainedMarkedReadout l cutoff 0 0 [] u.map
        Z = restoreRestartPrefix r prefixPath
          (scaleMarkedReadoutMass ((p : ℝ) / l) (recoverRestartObservation r ((l : ℝ) / p) Z))) ∧
      ∀ C : Set RetainedMarkedReadout, MeasurableSet C →
        pointedBoltzmannLaw q l {u | u ∈ E.val ∧
          recoverRestartObservation r ((l : ℝ) / p) (retainedMarkedReadout l cutoff 0 0 [] u.map) ∈ C} =
        pointedBoltzmannLaw q l E.val *
          ((boltzmannLaw q p).map (finiteRetainedMarkedReadout p cutoff)) C := by
  obtain ⟨x, n, j, ⟨v, hv, hmark, hroot, hfirst⟩, hE⟩ := E.property
  let m := Quotient.out x.val
  let : Finite m.Dart := allMapClasses_out_finite x
  let : Finite v.map.Dart := hmark.1
  let V (u : BMap) := valid_of_edgeReachable (perimeter_pos u) (explore_reachable layerAlgorithm u n)
  have hp : m.perimeter = 2*l := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp x.property
    exact (P61.mapClass_out_constraints (⟨x.val, hk⟩ : mapClasses l k)).2.1
  obtain ⟨r₀, i, hr, hij, ha, b, hb, hlevel⟩ :=
    rootHandoffCandidate_of_same (same_symm (V m) (V v.map) hv) hroot
  let r := r₀ + 1
  let J : Fin (layerAlgorithm.explore m n).holes.length := ⟨j, (same_hole_count hv).symm ▸ hmark.2.1⟩
  let I : Fin (layerAlgorithm.explore m n).holes.length := ⟨i, (List.getElem?_eq_some_iff.mp hb).1⟩
  let p := (layerAlgorithm.explore m n).holes[I.val].length / 2
  have hp₀ : 0 < p := hole_halfPerimeter_pos
    (frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m n)) (List.getElem_mem I.isLt)
  let prefixPath (h : ℕ) (a : List Bool) := retainedLabelAt l cutoff h m a
  let R := restoreRestartPrefix r prefixPath
  let T (u : PMap) := retainedMarkedReadout l cutoff n r [] u.map
  have hrestore (u : PMap) (hu : u ∈ E.val) : retainedMarkedReadout l cutoff 0 0 [] u.map = R (T u) := by
    rw [hE] at hu
    let : Finite u.map.Dart := hu.2.1
    have H := (retainedSlotAddress_eq_of_finite_history hu.1).trans ha
    obtain ⟨hi, haddr⟩ := retainedSlotAddress_spec H
    have hret : (((retainedAddresses layerAlgorithm u.map cutoff n)[i]'hi).1, some []) ∈
        retainedAddresses layerAlgorithm u.map cutoff n := by
      rw [← haddr, Prod.mk.eta]
      exact List.getElem_mem hi
    simpa only [R, T, prefixPath, List.nil_append] using
      retainedMarkedReadout_eq_restoreRestartPrefix (l := l) (finite_hasFiniteApproximants u.map) hr hu.1 hret
  have hroot_m : (b, some []) ∈ retainedAddresses layerAlgorithm m cutoff n := by
    obtain ⟨hi, ha'⟩ := retainedSlotAddress_spec ha
    have hbb : ((retainedAddresses layerAlgorithm m cutoff n)[i]'hi).1 = b := by
      have hh := congrArg (Option.map Prod.fst) (List.getElem?_eq_getElem hi)
      rw [← List.getElem?_map, retainedAddresses_map_fst layerAlgorithm m cutoff n, hb, Option.map_some] at hh
      exact (Option.some.inj hh).symm
    rw [← hbb, ← ha', Prod.mk.eta]
    exact List.getElem_mem hi
  refine ⟨r, n, p, i, prefixPath, hp₀, Nat.succ_pos _, ?_, ?_, ?_⟩
  · exact fun _ hh _ ha => retainedLabelAt_zero_off_root_before_cut hr hroot_m hh ha
  · intro u hu
    have he := hrestore u hu
    rw [hE] at hu
    refine ⟨(firstSettled_iff_of_same hu.1).mp hr, slotHalfPerim_eq_of_same hu.1 I,
      (retainedSlotAddress_eq_of_finite_history hu.1).trans ha, ?_, ?_, ?_, ?_⟩
    · have hpref := same_trans (V v.map) (same_symm (V m) (V v.map) hv) hu.1
      exact ⟨j, hu.2.2, ((isMarkedHistoryStop_pointedRootHandoff cutoff).invariant hpref hmark hu.2).mp
        ⟨hroot,hfirst⟩⟩
    · intro a ha' e he'
      obtain ⟨f,hf⟩ := hu.1
      rw [hf.holes, List.getElem?_map, hb, Option.map_some] at ha'
      rw [← Option.some.inj ha'] at he'
      obtain ⟨e₀,he₀,rfl⟩ := List.mem_map.mp he'
      exact (exploredHeight_across hf (V m) ((V m).right_side b (List.mem_of_getElem? hb) e₀ he₀)).trans
        (hlevel e₀ he₀)
    · intro h hh a
      have H := congrFun (congrFun (congrArg Prod.fst he) h) a
      simpa only [retainedMarkedReadout, zero_add, List.nil_append, R, restoreRestartPrefix,
        prefixPath, ite_eq_left hh] using H
    · change _ = R (scaleMarkedReadoutMass ((p : ℝ) / l) (recoverRestartObservation r ((l : ℝ) / p) _))
      rw [he]
      exact (restoreRestartPrefix_recover_own_units hl hp₀ r prefixPath (T u)).symm
  intro C hC
  let F := recoverRestartObservation r ((l : ℝ) / p)
  let D := R ⁻¹' (F ⁻¹' C)
  have hD : MeasurableSet D := measurable_restoreRestartPrefix r prefixPath
    (measurable_recoverRestartObservation r ((l : ℝ) / p) hC)
  let k : Unit ↪ Fin (layerAlgorithm.explore m n).holes.length :=
    ⟨fun _ => I, fun _ _ _ => Subsingleton.elim _ _⟩
  have hk (i : Unit) : k i ≠ J := fun h => hij (congrArg (fun z : Fin _ => z.val) h)
  let B := {u : PMap | (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u.map n) ∧
    PointedInHole layerAlgorithm n J.val univ u ∧
    MarkedDaughterStop (fun d => u.pt ∈ fillingVertices d) n J.val r₀ n J.val}
  have hB : E.val =ᵐ[pointedBoltzmannLaw q l] B := by
    filter_upwards [ae_pointedBoltzmann_finiteDart q l] with u hu
    rw [hE]
    let : Finite u.map.Dart := hu
    apply propext
    constructor
    · rintro ⟨hs, _, hm⟩
      exact ⟨hs, hm.2, pointed_markedDaughterStop_of_settled hm ((firstSettled_iff_of_same hs).mp hr).1⟩
    · rintro ⟨hs, hm, _⟩
      exact ⟨hs, hu, (same_hole_count hs) ▸ J.isLt, hm⟩
  have htest := measure_pointed_markedDaughter_readout_rectangle_optional_tag hq hp J hv hmark
    (pointed_markedDaughterStop_of_settled hmark.2 ((firstSettled_iff_of_same hv).mp hr).1)
    k hk (fun _ => ([] : List Bool)) (fun _ => r) (MeasurableSet.univ : MeasurableSet (univ : Set RetainedMarkedReadout))
    (fun s hs => by
      obtain ⟨_, h⟩ | ⟨_, rfl⟩ := hs
      · exact (h rfl).elim
      · exact ha)
    (fun s hs d hd => by
      obtain ⟨_, h⟩ | ⟨_, rfl⟩ := hs
      · exact (h rfl).elim
      · have hb' : (layerAlgorithm.explore m n).holes[I.val] = b :=
          Option.some.inj ((List.getElem?_eq_getElem I.isLt).symm.trans hb)
        apply WithTop.coe_injective
        change ((faceHeight m.toRootedMap (m.leftFace (m.edge d)) : ℕ) : WithTop ℕ) = _
        rw [← exploredHeight_eq (layerAlgorithm_exploredPath m n _
          ((V m).right_side _ (List.getElem_mem I.isLt) d hd))]
        exact hlevel d (hb' ▸ hd))
    (fun _ _ => hr.2) (fun _ => D) (fun _ => hD)
  let : IsProbabilityMeasure (pointedBoltzmannLaw q ((layerAlgorithm.explore m n).holes[J.val].length / 2)) := by
    have hpos := hole_halfPerimeter_pos
      (frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m n)) (List.getElem_mem J.isLt)
    exact N12.pointedBoltzmannLaw_prob q hpos (partWpt_pos hq hpos) (partWpt_ne_top hq hpos).lt_top
  have hm : Measurable (fun u : PMap => finiteRetainedMarkedReadout l cutoff u.map) := fun _ _ => trivial
  have hone : ((pointedBoltzmannLaw q ((layerAlgorithm.explore m n).holes[J.val].length / 2)).map
      (fun u => finiteRetainedMarkedReadout l cutoff u.map)) univ = 1 := by
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]
  have htest' : pointedBoltzmannLaw q l {u | u ∈ B ∧ T u ∈ D} =
      pointedBoltzmannLaw q l B * ((boltzmannLaw q p).map (finiteRetainedMarkedReadout l cutoff)) D := by
    simp only [mem_univ, true_and, forall_const, Fintype.prod_unique] at htest
    change pointedBoltzmannLaw q l {u | u ∈ B ∧ T u ∈ D} = pointedBoltzmannLaw q l B *
      (((pointedBoltzmannLaw q ((layerAlgorithm.explore m n).holes[J.val].length / 2)).map
        (fun u => finiteRetainedMarkedReadout l cutoff u.map)) univ *
        ((boltzmannLaw q p).map (finiteRetainedMarkedReadout l cutoff)) D) at htest
    simpa only [hone, one_mul] using htest
  calc
    _ = pointedBoltzmannLaw q l {u | u ∈ B ∧ T u ∈ D} := by
      apply measure_congr
      filter_upwards [hB] with u hu
      apply propext
      change (u ∈ E.val) = (u ∈ B) at hu
      change (u ∈ E.val ∧ _) ↔ (u ∈ B ∧ _)
      rw [← hu]
      exact and_congr_right (fun h => by rw [hrestore u h]; rfl)
    _ = _ := by
      rw [htest', ← measure_congr hB]
      apply congrArg (pointedBoltzmannLaw q l E.val * ·)
      rw [Measure.map_apply (measurable_finiteRetainedMarkedReadout l cutoff) hD,
        Measure.map_apply (measurable_finiteRetainedMarkedReadout p cutoff) hC]
      apply congrArg (boltzmannLaw q p)
      ext z
      change recoverRestartObservation r ((l : ℝ) / p)
        (restoreRestartPrefix r prefixPath (finiteRetainedMarkedReadout l cutoff z)) ∈ C ↔
          finiteRetainedMarkedReadout p cutoff z ∈ C
      rw [recoverRestartObservation_own_units hl hp₀]

/-- On each measured handoff cylinder the continuation kernel is the
ordinary moving-depth observation law, tested in the child's own units. -/
theorem lintegral_pointedRootHandoff_ordinaryBinaryDepthObservation
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {l cutoff : ℕ} (hl : 0 < l) (E : PointedRootHandoffCylinder l cutoff) :
    ∃ (r n p i : ℕ) (prefixPath : ℕ → List Bool → ℝ), 0 < p ∧
      0 < r ∧ (∀ h < r, ∀ a ≠ [], prefixPath h a = 0) ∧
      (∀ u ∈ E.val, FirstSettled u.map r n ∧ slotHalfPerim layerAlgorithm u.map n i = p ∧
        retainedSlotAddress layerAlgorithm u.map cutoff n i = some [] ∧
        (∃ j, pointedSlot layerAlgorithm u n j ∧ PointedRootHandoffStop cutoff u n j) ∧
        (∀ c, (layerAlgorithm.explore u.map n).holes[i]? = some c → ∀ e ∈ c,
          exploredHeight (layerAlgorithm.explore u.map n) (u.map.edge e) = (r : WithTop ℕ)) ∧
        (∀ h < r, ∀ a, retainedLabelAt l cutoff h u.map a = prefixPath h a) ∧
        let Z := retainedMarkedReadout l cutoff 0 0 [] u.map
        Z = restoreRestartPrefix r prefixPath
          (scaleMarkedReadoutMass ((p : ℝ) / l) (recoverRestartObservation r ((l : ℝ) / p) Z))) ∧
      ∀ (D : ℕ) (F : CadlagPath (cutoffAddresses D → ℝ) × Unit → ℝ≥0∞), Measurable F →
        (∫⁻ u in E.val, F (sampledMarkedPath θ p D (recoverRestartObservation r ((l : ℝ) / p)
          (retainedMarkedReadout l cutoff 0 0 [] u.map)), ()) ∂pointedBoltzmannLaw q l) =
          pointedBoltzmannLaw q l E.val *
            ∫⁻ z, F z ∂(ordinaryBinaryDepthObservationLaw hq D p cutoff : Measure _) := by
  obtain ⟨r, n, p, i, V, hp, hr, hpre, hV, hrect⟩ :=
    measure_pointedRootHandoff_own_units_rectangle hq hl E
  refine ⟨r, n, p, i, V, hp, hr, hpre, ?_, ?_⟩
  · intro u hu
    exact hV u hu
  · intro D F hF
    let obs (u : PMap) := recoverRestartObservation r ((l : ℝ) / p)
      (retainedMarkedReadout l cutoff 0 0 [] u.map)
    let μ := pointedBoltzmannLaw q l
    let ν := (boltzmannLaw q p).map (finiteRetainedMarkedReadout p cutoff)
    let Y (Z : RetainedMarkedReadout) := (sampledMarkedPath θ p D Z, ())
    have hobs : Measurable obs := fun _ _ => trivial
    have hE : MeasurableSet E.val := trivial
    have hY : Measurable Y := (measurable_sampledMarkedPath θ p D).prodMk measurable_const
    have hmap : (μ.restrict E.val).map obs = μ E.val • ν := by
      ext C hC
      rw [Measure.map_apply hobs hC, Measure.restrict_apply' hE, inter_comm, Measure.smul_apply, smul_eq_mul]
      exact hrect C hC
    change (∫⁻ u, (F ∘ Y) (obs u) ∂μ.restrict E.val) = _
    rw [← lintegral_map (hF.comp hY) hobs, hmap, lintegral_smul_measure, smul_eq_mul]
    exact congrArg (μ E.val * ·)
      ((measurePreserving_sampledMarkedPath_ordinaryBinaryDepthObservationLaw hq D p cutoff hp).lintegral_comp hF)

end GrowthFragmentationMartingales.T68W
