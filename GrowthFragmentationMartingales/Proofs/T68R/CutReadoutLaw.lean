/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.CutHeightReadout
public import GrowthFragmentationMartingales.Proofs.T68W.DaughterStop
public import GrowthFragmentationMartingales.Proofs.P61.FiniteBipartite

public section

open BGW.RandomMaps PlanarMapsGrowthFragmentations.Counting
open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical ENNReal NNReal

namespace GrowthFragmentationMartingales.T68R

open T68 T68W

/-- An isomorphism-invariant test on finite maps is measurable after
restricting it to the finite maps. The classes are encoded by finite
rotation systems of arbitrary size. -/
theorem measurableSet_finite_of_invariant {B : Set BMap} (hB : FiniteIsoInvariant B) :
    MeasurableSet {u : BMap | Finite u.Dart ∧ u ∈ B} := by
  let I := Σ k : ℕ, RawOrientedRootedMap k
  let : ∀ k : ℕ, Finite (RawOrientedRootedMap k) := fun k =>
    Finite.of_injective (fun r => (r.rotation.edge, r.rotation.vertex, r.rootDart)) (by
      rintro ⟨⟨a, v, _, _, _, _, _⟩, r⟩ ⟨⟨a', v', _, _, _, _, _⟩, r'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl)
  let F (i : I) := P61.ofRawBipartite i.2
  let J := {i : I // F i ∈ B}
  have he : {u : BMap | Finite u.Dart ∧ u ∈ B} = ⋃ i : J, {u | (F i.val).Iso u} := by
    ext u
    constructor
    · rintro ⟨hu, hBu⟩
      let : Finite u.Dart := hu
      obtain ⟨i, hi⟩ := P61.finiteBMap_raw u
      exact mem_iUnion.mpr ⟨⟨⟨_, i⟩, (hB hu hi).mp hBu⟩, (@Setoid.symm BMap BMap.isoSetoid _ _ hi)⟩
    · intro hu
      obtain ⟨i, hi⟩ := mem_iUnion.mp hu
      let : Finite (F i.val).Dart := inferInstanceAs (Finite (Fin (2 * i.val.1)))
      have hf : Finite u.Dart := by
        obtain ⟨f, _⟩ := hi
        exact Finite.of_equiv _ f
      exact ⟨hf, (hB ‹Finite (F i.val).Dart› hi).mp i.property⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => by
    let : Finite (F i.val).Dart := inferInstanceAs (Finite (Fin (2 * i.val.1)))
    exact measurable_finiteIsoClass (F i.val)

/-- A finite-map readout extends as a measurable function by setting
its value on infinite maps to a constant. -/
theorem measurable_finite_readout {E : Type*} [MeasurableSpace E]
    (F : BMap → E) (default : E)
    (hF : ∀ {m u : BMap}, Finite m.Dart → m.Iso u → F m = F u) :
    Measurable (fun u : BMap => if Finite u.Dart then F u else default) := by
  intro B _
  have hB := measurableSet_finite_of_invariant (B := F ⁻¹' B)
    (fun m u hm h => by change F m ∈ B ↔ F u ∈ B; rw [hF hm h])
  have hfin : MeasurableSet {u : BMap | Finite u.Dart} := by
    simpa using measurableSet_finite_of_invariant (B := univ) (fun _ _ _ _ => Iff.rfl)
  by_cases hd : default ∈ B
  · convert hB.union hfin.compl using 1
    ext u
    by_cases h : Finite u.Dart <;> simp [h, hd]
  · convert hB using 1
    ext u
    by_cases h : Finite u.Dart <;> simp [h, hd]

/-- Joint intrinsic readout of all settled-height binary coordinates
of a finite filling. -/
@[expose] noncomputable def finiteRetainedHeightReadout (ℓ cutoff : ℕ) (u : BMap) : ℕ → List Bool → ℝ :=
  if Finite u.Dart then fun h v => retainedLabelAt ℓ cutoff h u v else 0

theorem measurable_finiteRetainedHeightReadout (ℓ cutoff : ℕ) :
    Measurable (finiteRetainedHeightReadout ℓ cutoff) :=
  measurable_finite_readout _ _ fun {m _} hm hi => by
    let : Finite m.Dart := hm
    exact funext fun h => funext (retainedHeightReadout_eq_of_finiteIso hi ℓ cutoff h)

/-- The next uniform continuation slot is reached before the first
settled frontier at its uniform height. -/
theorem daughterLayerStop_not_settled_before {m : BMap} [Finite m.Dart]
    {t slot k j : ℕ} {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    (hs : DaughterLayerStop (t + 1) slot (boundarySideHeight m d) m k j) :
    ∀ n < t + 1 + k, ¬ LayerSettled (boundarySideHeight m d + 1) (layerAlgorithm.explore m n) := by
  let A := layerAlgorithm
  let r := boundarySideHeight m d
  intro n hn hsettled
  have bad {i : ℕ} (hni : n ≤ i) {b : List m.Dart} (hb : b ∈ (A.explore m i).holes)
      {a : m.Dart} (ha : a ∈ b)
      (hlow : exploredHeight (A.explore m i) (m.edge a) ≤ (r : WithTop ℕ)) : False :=
    (Nat.not_succ_le_self r) (WithTop.coe_le_coe.mp
      ((layerSettled_mono_time (finite_hasFiniteApproximants m) hni hsettled b hb a ha).trans hlow))
  cases k with
  | zero =>
    obtain ⟨b, hb, hdb⟩ := A.mem_hole m _ d hd
    have V := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m t)
    apply bad (show n ≤ t by omega) hb hdb
    rw [exploredHeight_eq (layerAlgorithm_exploredPath m t _ (V.right_side b hb d hdb))]
    exact le_rfl
  | succ k =>
    obtain ⟨_, _, _, _, hprev⟩ := hs
    obtain ⟨b, a, hb, ha, hl⟩ := hprev k (by omega : k < k + 1)
    exact bad (show n ≤ t + 1 + k by omega)
      (daughterAt_mem A m (t + 1) slot k hb) ha hl

/-- Uniform-height and retained-address conditions transfer together
along a finite stopped history cylinder. -/
theorem cutReadout_conditions_of_same {m u : BMap} [Finite m.Dart] [Finite u.Dart]
    {start cutoff r : ℕ} {a : List Bool} (j : Fin (layerAlgorithm.explore m start).holes.length)
    (hlabel : retainedSlotAddress layerAlgorithm m cutoff start j.val = some a)
    (hr : ∀ d ∈ (layerAlgorithm.explore m start).holes[j.val], boundarySideHeight m d = r)
    (hbefore : ∀ n < start, ¬ LayerSettled r (layerAlgorithm.explore m n))
    (hs : (layerAlgorithm.explore m start).Same (layerAlgorithm.explore u start)) :
    ∃ c : List u.Dart, (layerAlgorithm.explore u start).holes[j.val]? = some c ∧
      (c, some a) ∈ retainedAddresses layerAlgorithm u cutoff start ∧
      (∀ d ∈ c, boundarySideHeight u d = r) ∧
      ∀ n < start, ¬ LayerSettled r (layerAlgorithm.explore u n) := by
  obtain ⟨hl, he⟩ := retainedSlotAddress_spec hlabel
  obtain ⟨f, hf⟩ := hs
  let c := (layerAlgorithm.explore m start).holes[j.val]
  let g := across f
  have hec : (retainedAddresses layerAlgorithm m cutoff start)[j.val].1 = c := by
    have H := congrArg (fun l : List (List m.Dart) => l[j.val]?)
      (retainedAddresses_map_fst layerAlgorithm m cutoff start)
    rw [List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some, List.getElem?_eq_getElem j.isLt] at H
    exact Option.some.inj H
  have hm : (c, some a) ∈ retainedAddresses layerAlgorithm m cutoff start := by
    rw [← hec, ← he, Prod.mk.eta]
    exact List.getElem_mem hl
  have hms : (c.map g, some a) ∈ retainedAddresses layerAlgorithm u cutoff start := by
    rw [retainedAddresses_map_of_history_iso layerAlgorithm cutoff hf start le_rfl]
    exact List.mem_map_of_mem hm
  refine ⟨c.map g, ?_, hms, ?_, ?_⟩
  · rw [hf.holes, List.getElem?_map, List.getElem?_eq_getElem j.isLt, Option.map_some]
  · intro d hd
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
    have vm := valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m start)
    have vu := valid_of_edgeReachable (perimeter_pos u) (explore_reachable layerAlgorithm u start)
    have hmb := List.getElem_mem j.isLt
    have hub := hf.holes.symm ▸ List.mem_map_of_mem hmb
    have hh := exploredHeight_across hf vm (vm.right_side c hmb b hb)
    rw [exploredHeight_eq (layerAlgorithm_exploredPath m start _ (vm.right_side c hmb b hb)),
      exploredHeight_eq (layerAlgorithm_exploredPath u start _
        (vu.right_side (c.map g) hub (g b) (List.mem_map_of_mem hb)))] at hh
    exact (WithTop.coe_injective hh).trans (hr b hb)
  · intro n hn hu
    exact hbefore n hn ((layerSettled_iff_of_iso (explore_reachable layerAlgorithm m n)
      (finite_history_prefix_iso layerAlgorithm hn.le hf)).mpr hu)

/-- A measurable observation of the cut filling has the pushed-forward
restart law. The observation can be read in ambient coordinates on the
history cylinder when the replay identity applies. -/
theorem measure_ordinary_restart_observation
    {q : ℕ → NNReal} {c₀ γ θ : ℝ} (hq : IsWeightClass q c₀ γ θ)
    {m : BMap} [Finite m.Dart] {ℓ start : ℕ} (hp : m.perimeter = 2 * ℓ)
    (j : Fin (layerAlgorithm.explore m start).holes.length)
    {E : Type*} [MeasurableSpace E] {G : BMap → E} (hG : Measurable G) (O : BMap → E)
    (hO : ∀ {u : BMap} [Finite u.Dart],
      (layerAlgorithm.explore m start).Same (layerAlgorithm.explore u start) →
      ∀ {c : List u.Dart} (hc : (layerAlgorithm.explore u start).holes[j.val]? = some c)
        (H : CutGeometry (layerAlgorithm.explore u start)),
        O u = G (H.filling (List.mem_of_getElem? hc)))
    {B : Set E} (hB : MeasurableSet B) :
    boltzmannLaw q ℓ {u | (layerAlgorithm.explore m start).Same (layerAlgorithm.explore u start) ∧ O u ∈ B} =
      boltzmannLaw q ℓ {u | (layerAlgorithm.explore m start).Same (layerAlgorithm.explore u start)} *
        ((boltzmannLaw q ((layerAlgorithm.explore m start).holes[j.val].length / 2)).map G) B := by
  let C := G ⁻¹' B
  have hC : MeasurableSet C := hG hB
  rw [Measure.map_apply hG hB]
  refine Eq.trans ?_ (measure_ordinary_restart_cut hq layerAlgorithm hp start j (B := C) hC)
  apply measure_congr
  filter_upwards [P64.ae_finiteDart_boltzmannLaw q ℓ] with u hu
  let : Finite u.Dart := hu
  apply propext
  constructor
  · intro ⟨hs, hobs⟩
    refine ⟨hs, fun d hd => ?_⟩
    let H := explore_cutGeometry layerAlgorithm start hs (finite_hasFiniteApproximants u)
    refine ⟨H, List.mem_of_getElem? hd, ?_⟩
    change G (H.filling (List.mem_of_getElem? hd)) ∈ B
    rwa [← hO hs hd H]
  · intro ⟨hs, htests⟩
    have hj : j.val < (layerAlgorithm.explore u start).holes.length := by
      obtain ⟨f, hf⟩ := hs
      simpa only [hf.holes, List.length_map] using j.isLt
    have hc := List.getElem?_eq_getElem hj
    obtain ⟨H, hm, htest⟩ := htests _ hc
    change G (H.filling hm) ∈ B at htest
    exact ⟨hs, (hO hs hc H).symm ▸ htest⟩

/-- Push the whole filling law forward at a uniform continuation
slot. The test can involve all future retained descendant coordinates
jointly. -/
theorem measure_ordinary_uniformCut_retained_readout
    {q : ℕ → NNReal} {c₀ γ θ : ℝ} (hq : IsWeightClass q c₀ γ θ)
    {m : BMap} [Finite m.Dart] {ℓ start cutoff r : ℕ} (hp : m.perimeter = 2 * ℓ)
    {a : List Bool} (j : Fin (layerAlgorithm.explore m start).holes.length)
    (hlabel : retainedSlotAddress layerAlgorithm m cutoff start j.val = some a)
    (hr : ∀ d ∈ (layerAlgorithm.explore m start).holes[j.val], boundarySideHeight m d = r)
    (hbefore : ∀ n < start, ¬ LayerSettled r (layerAlgorithm.explore m n))
    {B : Set (ℕ → List Bool → ℝ)} (hB : MeasurableSet B) :
    let E := {u | (layerAlgorithm.explore m start).Same (layerAlgorithm.explore u start)}
    boltzmannLaw q ℓ {u | u ∈ E ∧ (fun h v => retainedLabelAt ℓ cutoff (r + h) u (a ++ v)) ∈ B} =
      boltzmannLaw q ℓ E *
        ((boltzmannLaw q ((layerAlgorithm.explore m start).holes[j.val].length / 2)).map
          (finiteRetainedHeightReadout ℓ cutoff)) B := by
  refine measure_ordinary_restart_observation hq hp j (measurable_finiteRetainedHeightReadout ℓ cutoff)
    (fun u h v => retainedLabelAt ℓ cutoff (r + h) u (a ++ v)) ?_ hB
  intro u _ hs d hd H
  obtain ⟨c, hc, haddr, hh, hb⟩ := cutReadout_conditions_of_same j hlabel hr hbefore hs
  have he := Option.some.inj (hd.symm.trans hc)
  subst c
  let hm := List.mem_of_getElem? hd
  let : Finite (H.filling hm).Dart := inferInstanceAs (Finite (cutDartSet u.toRootedMap d))
  rw [finiteRetainedHeightReadout, ite_eq_left ‹Finite (H.filling hm).Dart›]
  exact retainedHeightReadout_eq_cut H hm haddr hh hb

/-- At the daughter's own uniform continuation slot, the post-cut
ambient readout has the joint filling law on its stopped cylinder. -/
theorem measure_ordinary_daughterLayer_retained_readout
    {q : ℕ → NNReal} {c₀ γ θ : ℝ} (hq : IsWeightClass q c₀ γ θ)
    {m : BMap} [Finite m.Dart] {ℓ t slot k cutoff : ℕ} (hp : m.perimeter = 2 * ℓ)
    {d : m.Dart} (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    {a : List Bool} (j : Fin (layerAlgorithm.explore m (t + 1 + k)).holes.length)
    (hs : DaughterLayerStop (t + 1) slot (boundarySideHeight m d) m k j.val)
    (hlabel : retainedSlotAddress layerAlgorithm m cutoff (t + 1 + k) j.val = some a)
    {B : Set (ℕ → List Bool → ℝ)} (hB : MeasurableSet B) :
    let start := t + 1 + k
    let E := {u | (layerAlgorithm.explore m start).Same (layerAlgorithm.explore u start)}
    boltzmannLaw q ℓ {u | u ∈ E ∧
      (fun h v => retainedLabelAt ℓ cutoff (boundarySideHeight m d + 1 + h) u (a ++ v)) ∈ B} =
      boltzmannLaw q ℓ E *
        ((boltzmannLaw q ((layerAlgorithm.explore m start).holes[j.val].length / 2)).map
          (finiteRetainedHeightReadout ℓ cutoff)) B :=
  measure_ordinary_uniformCut_retained_readout hq hp j hlabel
    (daughterLayerStop_height (finite_hasFiniteApproximants m) hd hs
      (List.getElem?_eq_getElem j.isLt)) (daughterLayerStop_not_settled_before hd hs) hB

end GrowthFragmentationMartingales.T68R
