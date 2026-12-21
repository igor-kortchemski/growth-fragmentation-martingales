/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.MapStop
public import GrowthFragmentationMartingales.Proofs.T68R.CutBirthReadout

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open K4InverseSampling
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68R

open T68

/-- A retained child slot determines its exact birth mark in the
measurable ambient readout. -/
theorem retainedBirthMark_of_splitSlot_halfPerim {m : BMap} [Finite m.Dart]
    {a : List Bool} {bit : Bool} {cutoff start j slot p : ℕ} (hj : start ≤ j) {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m j) = some d)
    (hs : RetainedSplitSlot layerAlgorithm cutoff a bit m (j + 1) slot)
    (hp : (((layerAlgorithm.explore m (j + 1)).holes[slot]?).map fun c => c.length / 2) = some p) :
    RetainedBirthMark m cutoff start a bit (boundarySideHeight m d) (2 * p) := by
  obtain ⟨⟨k, hk, cy, hcy⟩, hslot⟩ := hs
  have he : k = j := Nat.succ.inj hk.symm
  subst k
  obtain ⟨hslotlt, haddr⟩ := retainedSlotAddress_spec hslot
  let L := retainedAddresses layerAlgorithm m cutoff (j + 1)
  let c := L[slot].1
  have hc : (c, some (a ++ [bit])) ∈ L := by
    change (c, some (a ++ [bit])) ∈ retainedAddresses layerAlgorithm m cutoff (j + 1)
    rw [← haddr]
    exact List.getElem_mem hslotlt
  have hfront : c ∈ (layerAlgorithm.explore m (j + 1)).holes := by
    rw [← retainedAddresses_map_fst layerAlgorithm m cutoff (j + 1)]
    exact List.mem_map.mpr ⟨(c, some (a ++ [bit])), hc, rfl⟩
  have hpar : c.length / 2 = p := by
    rw [← retainedAddresses_map_fst layerAlgorithm m cutoff (j + 1),
      List.getElem?_map, List.getElem?_eq_getElem hslotlt, Option.map_some, Option.map_some] at hp
    exact Option.some.inj hp
  have hF := frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m (j + 1))
  have hEven : Even c.length := by
    rw [← cutRootedMap_perimeter hF hfront]
    exact cutRootedMap_even_perimeter hF hfront
  have hlen : c.length = 2 * p := by
    obtain ⟨k, hk⟩ := hEven
    omega
  exact ⟨j, hj, d, hd, rfl, ⟨cy, hcy⟩, c, hc, hlen⟩

/-- The calibrated first mesh split matches the root's two recorded
birth marks, including their common ambient height and exact sizes. -/
theorem exists_retainedBirthMarks_of_first_mesh_split
    {m : BMap} [Finite m.Dart] {ℓ cutoff : ℕ} (hℓ : 0 < ℓ) {a t : ℝ≥0} (ha : 0 < a)
    (hs : WatchRetainedSplit (((cutoff : ℝ) + 1) / ℓ) ((cutoff : ℝ) / ℓ)
      (meshPath a (fun i => (layerAlgorithm.perimLargest m i : ℝ) / ℓ)) t)
    (hfirst : ∀ s < t, ¬ WatchRetainedSplit (((cutoff : ℝ) + 1) / ℓ) ((cutoff : ℝ) / ℓ)
      (meshPath a (fun i => (layerAlgorithm.perimLargest m i : ℝ) / ℓ)) s) :
    let i := ⌈a * t⌉₊ - 1
    ∃ h : ℕ,
      RetainedBirthMark m cutoff 0 [] false h (2 * layerAlgorithm.perimLargest m (i + 1)) ∧
      RetainedBirthMark m cutoff 0 [] true h
        (2 * (layerAlgorithm.perimLargest m i - layerAlgorithm.perimLargest m (i + 1) - 1)) ∧
      ∀ rate, activationLevel rate (layerWatchHeight m EdgePeelingAlgorithm.pickLargest) (i + 1) =
        ((h + 1 : ℕ) : ℝ≥0) / rate := by
  intro i
  obtain ⟨W, _, _, h₀, h₁, _, hp₀, hp₁, hheight⟩ :=
    exists_watchedPeel_retained_root_split_of_first_mesh hℓ ha hs hfirst
  exact ⟨boundarySideHeight m W.dart,
    retainedBirthMark_of_splitSlot_halfPerim (Nat.zero_le _) W.next_eq h₀ hp₀,
    retainedBirthMark_of_splitSlot_halfPerim (Nat.zero_le _) W.next_eq h₁ hp₁, hheight⟩

private theorem RetainedBirthMark.unique_height_size {m : BMap} {cutoff start : ℕ}
    {a : List Bool} {bit : Bool} {h p h' p' : ℕ}
    (hm : RetainedBirthMark m cutoff start a bit h p)
    (hm' : RetainedBirthMark m cutoff start a bit h' p') : h = h' ∧ p = p' := by
  obtain ⟨j, _, d, hd, hheight, ⟨b, hb⟩, c, hc, hp⟩ := hm
  obtain ⟨j', _, d', hd', hheight', ⟨b', hb'⟩, c', hc', hp'⟩ := hm'
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hc
  obtain ⟨i', hi'⟩ := List.mem_iff_get.mp hc'
  have H (k : ℕ) {b c : List m.Dart}
      (hb : (b, some a) ∈ retainedAddresses layerAlgorithm m cutoff k)
      (i : Fin (retainedAddresses layerAlgorithm m cutoff (k + 1)).length)
      (hi : (retainedAddresses layerAlgorithm m cutoff (k + 1)).get i = (c, some (a ++ [bit]))) :
      RetainedSplitSlot layerAlgorithm cutoff a bit m (k + 1) i.val :=
    ⟨⟨k, rfl, b, hb⟩, retainedSlotAddress_of_getElem i.isLt
      (by simpa only [List.get_eq_getElem] using congrArg Prod.snd hi)⟩
  obtain ⟨hj, he⟩ := (isHistoryStop_retainedSplitSlot layerAlgorithm cutoff a bit).unique
    (H j hb i hi) (H j' hb' i' hi')
  obtain rfl : j = j' := Nat.succ.inj hj
  obtain rfl : i = i' := Fin.ext he
  have hD : d = d' := Option.some.inj (hd.symm.trans hd')
  have hC : c = c' := congrArg Prod.fst (hi.symm.trans hi')
  exact ⟨hheight.symm.trans (hD ▸ hheight'), hp.symm.trans (hC ▸ hp')⟩

/-- The first retained root split as a countable observation of
height, larger birth length and smaller birth length. -/
@[expose] noncomputable def rootSplitBirthMark (cutoff : ℕ) (m : BMap) : Option (ℕ × ℕ × ℕ) :=
  if H : ∃ v : ℕ × ℕ × ℕ,
    (finiteRetainedMarkedReadout 0 cutoff m).2 [] false v.1 v.2.1 = true ∧
      (finiteRetainedMarkedReadout 0 cutoff m).2 [] true v.1 v.2.2 = true
  then some H.choose else none

/-- A code is returned exactly when its two birth marks occur in
the ambient map. -/
theorem rootSplitBirthMark_eq_some_iff {cutoff : ℕ} {m : BMap} {v : ℕ × ℕ × ℕ} :
    rootSplitBirthMark cutoff m = some v ↔ Finite m.Dart ∧
      RetainedBirthMark m cutoff 0 [] false v.1 v.2.1 ∧
      RetainedBirthMark m cutoff 0 [] true v.1 v.2.2 := by
  have H (w : ℕ × ℕ × ℕ) :
      ((finiteRetainedMarkedReadout 0 cutoff m).2 [] false w.1 w.2.1 = true ∧
        (finiteRetainedMarkedReadout 0 cutoff m).2 [] true w.1 w.2.2 = true) ↔
      Finite m.Dart ∧ RetainedBirthMark m cutoff 0 [] false w.1 w.2.1 ∧
        RetainedBirthMark m cutoff 0 [] true w.1 w.2.2 := by
    by_cases h : Finite m.Dart <;>
      simp [finiteRetainedMarkedReadout, finiteRetainedMarkedReadoutAt, retainedMarkedReadout, h]
  unfold rootSplitBirthMark
  split_ifs with h
  · have hh := (H _).mp h.choose_spec
    constructor
    · intro he
      rwa [← Option.some.inj he]
    · intro hv
      have hh₀ := hh.2.1.unique_height_size hv.2.1
      have hh₁ := hh.2.2.unique_height_size hv.2.2
      exact congrArg some (Prod.ext hh₀.1 (Prod.ext hh₀.2 hh₁.2))
  · simp only [false_iff]
    exact fun hv => h ⟨v, (H v).mpr hv⟩

/-- The countable split code is a measurable observation of the two
birth-mark coordinates on the finite-map support. -/
theorem measurable_rootSplitBirthMark (cutoff : ℕ) :
    @Measurable BMap (Option (ℕ × ℕ × ℕ)) inferInstance ⊤ (rootSplitBirthMark cutoff) := by
  let : MeasurableSpace (Option (ℕ × ℕ × ℕ)) := ⊤
  have hs (v : ℕ × ℕ × ℕ) : MeasurableSet
      ((rootSplitBirthMark cutoff) ⁻¹' {some v}) := by
    let F (m : BMap) := (finiteRetainedMarkedReadout 0 cutoff m).2
    have hF : Measurable F := (measurable_finiteRetainedMarkedReadout 0 cutoff).snd
    have hm (b : Bool) (k : ℕ) : Measurable (fun m => F m [] b v.1 k) :=
      (measurable_pi_apply k).comp ((measurable_pi_apply v.1).comp
        ((measurable_pi_apply b).comp ((measurable_pi_apply []).comp hF)))
    have he : rootSplitBirthMark cutoff ⁻¹' {some v} =
        {m | F m [] false v.1 v.2.1 = true} ∩ {m | F m [] true v.1 v.2.2 = true} := by
      ext m
      rw [mem_preimage, mem_singleton_iff, rootSplitBirthMark_eq_some_iff]
      by_cases h : Finite m.Dart <;>
        simp [F, finiteRetainedMarkedReadout, finiteRetainedMarkedReadoutAt,
          retainedMarkedReadout, h]
    rw [he]
    exact (measurableSet_eq_fun (hm false _) measurable_const).inter
      (measurableSet_eq_fun (hm true _) measurable_const)
  apply measurable_to_countable'
  intro o
  cases o with
  | none =>
    have he : rootSplitBirthMark cutoff ⁻¹' {none} =
        (⋃ v : ℕ × ℕ × ℕ, rootSplitBirthMark cutoff ⁻¹' {some v})ᶜ := by
      ext m
      cases h : rootSplitBirthMark cutoff m <;> simp [h]
    rw [he]
    exact (MeasurableSet.iUnion hs).compl
  | some v => exact hs v

/-- On the first matched peeling split the observable code contains
the exact birth marks, at the common activation height. -/
theorem exists_rootSplitBirthMark_eq_some_of_first_mesh
    {m : BMap} [Finite m.Dart] {ℓ cutoff : ℕ} (hℓ : 0 < ℓ) {a t : ℝ≥0} (ha : 0 < a)
    (hs : WatchRetainedSplit (((cutoff : ℝ) + 1) / ℓ) ((cutoff : ℝ) / ℓ)
      (meshPath a (fun i => (layerAlgorithm.perimLargest m i : ℝ) / ℓ)) t)
    (hfirst : ∀ s < t, ¬ WatchRetainedSplit (((cutoff : ℝ) + 1) / ℓ) ((cutoff : ℝ) / ℓ)
      (meshPath a (fun i => (layerAlgorithm.perimLargest m i : ℝ) / ℓ)) s) :
    let i := ⌈a * t⌉₊ - 1
    ∃ h : ℕ, rootSplitBirthMark cutoff m = some
      (h, 2 * layerAlgorithm.perimLargest m (i + 1),
        2 * (layerAlgorithm.perimLargest m i - layerAlgorithm.perimLargest m (i + 1) - 1)) ∧
      ∀ rate, activationLevel rate (layerWatchHeight m EdgePeelingAlgorithm.pickLargest) (i + 1) =
        ((h + 1 : ℕ) : ℝ≥0) / rate := by
  intro i
  obtain ⟨h, h₀, h₁, hh⟩ := exists_retainedBirthMarks_of_first_mesh_split hℓ ha hs hfirst
  exact ⟨h, rootSplitBirthMark_eq_some_iff.mpr ⟨inferInstance, h₀, h₁⟩, hh⟩

end GrowthFragmentationMartingales.T68R
