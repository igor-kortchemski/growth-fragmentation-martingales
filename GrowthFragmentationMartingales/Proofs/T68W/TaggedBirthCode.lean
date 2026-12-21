/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.ApproximantReadoutLaw
public import GrowthFragmentationMartingales.Proofs.T68R.RetainedSplitStop

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles GrowthFragmentationMartingales.P63
open scoped NNReal ENNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68 T68R

private theorem retainedBirthMark_unique {m : BMap} {cutoff start : ℕ}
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

@[expose] def retainedSplitCodeTest (v : List Bool) (R : RetainedMarkedReadout) (k : ℕ) : Prop :=
  let z := Denumerable.ofNat (ℕ × ℕ × ℕ) k
  R.2 v false z.1 z.2.1 = true ∧ R.2 v true z.1 z.2.2 = true

/-- Recover a split's height and ordered birth lengths from a readout of
an arbitrary cut. The address and height are relative to that cut. -/
@[expose] noncomputable def retainedSplitCode (v : List Bool) (R : RetainedMarkedReadout) :
    Option (ℕ × ℕ × ℕ) :=
  if h : ∃ k, retainedSplitCodeTest v R k then some (Denumerable.ofNat _ (Nat.find h)) else none

/-- On an ambient readout the selected split code is exact, with no
finiteness requirement on the map. -/
theorem retainedSplitCode_eq_some_iff {m : BMap} {ℓ cutoff start r : ℕ}
    {a v : List Bool} {z : ℕ × ℕ × ℕ} :
    retainedSplitCode v (retainedMarkedReadout ℓ cutoff start r a m) = some z ↔
      RetainedBirthMark m cutoff start (a ++ v) false (r + z.1) z.2.1 ∧
        RetainedBirthMark m cutoff start (a ++ v) true (r + z.1) z.2.2 := by
  let R := retainedMarkedReadout ℓ cutoff start r a m
  let E (z : ℕ × ℕ × ℕ) :=
    RetainedBirthMark m cutoff start (a ++ v) false (r + z.1) z.2.1 ∧
      RetainedBirthMark m cutoff start (a ++ v) true (r + z.1) z.2.2
  have h (k : ℕ) : retainedSplitCodeTest v R k ↔ E (Denumerable.ofNat _ k) := by
    simp [retainedSplitCodeTest, R, E, retainedMarkedReadout]
  have hex (hz : E z) : ∃ k, retainedSplitCodeTest v R k :=
    ⟨Encodable.encode z, (h _).mpr (by simpa only [Denumerable.ofNat_encode] using hz)⟩
  change retainedSplitCode v R = some z ↔ E z
  unfold retainedSplitCode
  split_ifs with h'
  · have hh := (h (Nat.find h')).mp (Nat.find_spec h')
    constructor
    · intro he
      rwa [← Option.some.inj he]
    · intro hz
      have hh₀ := retainedBirthMark_unique hh.1 hz.1
      have hh₁ := retainedBirthMark_unique hh.2 hz.2
      exact congrArg some (Prod.ext (Nat.add_left_cancel hh₀.1) (Prod.ext hh₀.2 hh₁.2))
  · simp only [false_iff]
    exact fun hz => h' (hex hz)

/-- Measurability of the split code on arbitrary readouts. The
enumeration gives a canonical choice when several tests succeed. -/
theorem measurable_retainedSplitCode (v : List Bool) :
    @Measurable RetainedMarkedReadout (Option (ℕ × ℕ × ℕ)) inferInstance ⊤
      (retainedSplitCode v) := by
  let : MeasurableSpace (Option (ℕ × ℕ × ℕ)) := ⊤
  let B (k : ℕ) : Set RetainedMarkedReadout := {R | retainedSplitCodeTest v R k}
  have hB (k : ℕ) : MeasurableSet (B k) := by
    let z := Denumerable.ofNat (ℕ × ℕ × ℕ) k
    have H (b : Bool) (p : ℕ) : Measurable (fun R : RetainedMarkedReadout => R.2 v b z.1 p) :=
      (measurable_pi_apply p).comp ((measurable_pi_apply z.1).comp
        ((measurable_pi_apply b).comp ((measurable_pi_apply v).comp measurable_snd)))
    exact (measurableSet_eq_fun (H false z.2.1) measurable_const).inter
      (measurableSet_eq_fun (H true z.2.2) measurable_const)
  apply measurable_to_countable'
  intro o
  cases o with
  | none =>
    have he : retainedSplitCode v ⁻¹' {none} = (⋃ k, B k)ᶜ := by
      ext R
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion]
      unfold retainedSplitCode
      split_ifs with hh
      · exact ⟨by simp, fun h => (h hh).elim⟩
      · exact ⟨fun _ => hh, fun _ => rfl⟩
    rw [he]
    exact (MeasurableSet.iUnion hB).compl
  | some z =>
    let k := Encodable.encode z
    have he : retainedSplitCode v ⁻¹' {some z} = B k ∩ (⋃ i : Fin k, B i.val)ᶜ := by
      ext R
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_compl_iff, mem_iUnion]
      unfold retainedSplitCode
      split_ifs with hh
      · have he : Denumerable.ofNat (ℕ × ℕ × ℕ) k = z := Denumerable.ofNat_encode z
        have hinj : Function.Injective (Denumerable.ofNat (ℕ × ℕ × ℕ)) :=
          (Denumerable.eqv (ℕ × ℕ × ℕ)).symm.injective
        rw [Option.some.injEq, ← he]
        constructor
        · intro H
          have H' := (Nat.find_eq_iff hh).mp (hinj H)
          exact ⟨H'.1, fun ⟨i, hi⟩ => H'.2 i.val i.isLt hi⟩
        · rintro ⟨H, H'⟩
          apply congrArg (Denumerable.ofNat (ℕ × ℕ × ℕ))
          exact (Nat.find_eq_iff hh).mpr ⟨H, fun i hi hb => H' ⟨⟨i, hi⟩, hb⟩⟩
      · exact ⟨by simp, fun h => (hh ⟨k, h.1⟩).elim⟩
    rw [he]
    have H (i : Fin k) : MeasurableSet (B i.val) := hB i.val
    exact (hB k).inter (MeasurableSet.iUnion H).compl

/-- A genuine retained tagged split emits the two birth lengths in
binary-address order, at the common relative peel height. -/
theorem exists_retainedSplitCode_of_peel {m : BMap} {ℓ cutoff start r n : ℕ}
    {a v : List Bool} {d : m.Dart} {cy b c : List m.Dart}
    (hn : start ≤ n) (hr : r ≤ boundarySideHeight m d)
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m n) = some d) (hdmem : d ∈ cy)
    (ha : (cy, some (a ++ v)) ∈ retainedAddresses layerAlgorithm m cutoff n)
    (hbc : peelHole (layerAlgorithm.explore m n).faces d (after d cy) = [b,c])
    (hb : cutoff < b.length / 2) (hc : cutoff < c.length / 2) :
    ∃ major minor : List m.Dart, EdgePeelingAlgorithm.pickLargest [b,c] = some major ∧
      (major, some ((a ++ v) ++ [false])) ∈ retainedAddresses layerAlgorithm m cutoff (n+1) ∧
      (minor, some ((a ++ v) ++ [true])) ∈ retainedAddresses layerAlgorithm m cutoff (n+1) ∧
      retainedSplitCode v (retainedMarkedReadout ℓ cutoff start r a m) =
        some (boundarySideHeight m d - r, major.length, minor.length) := by
  obtain ⟨major, minor, hp, hm, hs, _⟩ := retainedAddresses_split_children hd hdmem ha hbc hb hc
  refine ⟨major, minor, hp, hm, hs, retainedSplitCode_eq_some_iff.mpr ?_⟩
  have he : r + (boundarySideHeight m d - r) = boundarySideHeight m d := by omega
  rw [he]
  exact ⟨⟨n, hn, d, hd, rfl, ⟨cy, ha⟩, major, hm, rfl⟩,
    ⟨n, hn, d, hd, rfl, ⟨cy, ha⟩, minor, hs, rfl⟩⟩

end GrowthFragmentationMartingales.T68W
