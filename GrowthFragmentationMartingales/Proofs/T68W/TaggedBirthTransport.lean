/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedPrefixCover

public section

open PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical

namespace GrowthFragmentationMartingales.T68W

open T68 P66

/-- At the birth frontier the mark occupies a specified daughter slot
and has completed a specified absolute number of own peels. -/
@[expose] def TaggedDaughterBirth (A : EdgePeelingAlgorithm) {m : BMap}
    (mark : List m.Dart → Prop) (birth slot count : ℕ) : Prop :=
  ∃ T : FrontierMark A m mark birth,
    (A.explore m birth).holes[slot]? = some (T.hole birth) ∧ T.peels birth = count

private theorem marked_traces_eq_prefix {A : EdgePeelingAlgorithm} {m : BMap}
    {mark : List m.Dart → Prop} {N N' : ℕ}
    (T : FrontierMark A m mark N) (V : FrontierMark A m mark N')
    {s : ℕ} (hs : s ≤ N) (hs' : s ≤ N') :
    T.hole s = V.hole s ∧ T.peels s = V.peels s := by
  constructor
  · exact V.unique s hs' _ (T.mem s hs) (T.marked s hs)
  · induction s with
    | zero => rfl
    | succ s ih =>
      have h := V.unique s (by omega) _ (T.mem s (by omega)) (T.marked s (by omega))
      rw [FrontierMark.peels,FrontierMark.peels,h,ih (by omega) (by omega)]

private theorem taggedBirth_from_trace {A : EdgePeelingAlgorithm} {m : BMap}
    {mark : List m.Dart → Prop} {n birth slot count : ℕ} (T : FrontierMark A m mark n)
    (hb : birth ≤ n) (hs : (A.explore m birth).holes[slot]? = some (T.hole birth))
    (hc : T.peels birth = count) : TaggedDaughterBirth A mark birth slot count := by
  let V : FrontierMark A m mark birth :=
    ⟨T.hole, fun _ h => T.frontier _ (h.trans hb),fun _ h => T.mem _ (h.trans hb),
      fun _ h => T.marked _ (h.trans hb),fun _ h => T.unique _ (h.trans hb)⟩
  exact ⟨V,hs,(marked_traces_eq_prefix V T le_rfl hb).2.trans hc⟩

/-- Through a later marked cylinder, the birth-slot condition and the
absolute peel count at birth are both transported by the history. -/
theorem tagged_daughterBirth_iff_of_terminal {A : EdgePeelingAlgorithm} {m u : BMap}
    {g : m.Dart → u.Dart} {n birth slot count : ℕ} (H : PeelHistoryMap A g n)
    {M : List m.Dart → Prop} {U : List u.Dart → Prop}
    (T : FrontierMark A m M n) (V : FrontierMark A u U n)
    (ht : (T.hole n).map g = V.hole n) (hb : birth ≤ n) :
    TaggedDaughterBirth A M birth slot count ↔ TaggedDaughterBirth A U birth slot count := by
  have he := T.map_of_terminal H V ht birth hb
  have hc := T.peels_eq_of_terminal H V ht hb
  have hslot :
      (A.explore m birth).holes[slot]? = some (T.hole birth) ↔
      (A.explore u birth).holes[slot]? = some (V.hole birth) := by
    refine ⟨fun h => by rw [H.holes birth hb,List.getElem?_map,h,Option.map_some,he],?_⟩
    intro h
    rw [H.holes birth hb,List.getElem?_map,← he] at h
    cases hs : (A.explore m birth).holes[slot]? with
    | none => simp [hs] at h
    | some b =>
      have hbm := List.mem_of_getElem? hs
      let F := H.sourceFrontier birth hb
      obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil b (F.valid.nonempty _ hbm)
      have hd' : g d ∈ (T.hole birth).map g := by
        rw [← Option.some.inj (show some (b.map g) = some ((T.hole birth).map g) by
          simpa only [hs,Option.map_some] using h)]
        exact List.mem_map_of_mem hd
      obtain ⟨a,ha,ha'⟩ := List.mem_map.mp hd'
      have hda := H.inj birth hb (List.mem_flatten.mpr ⟨_,T.mem birth hb,ha⟩)
        (List.mem_flatten.mpr ⟨b,hbm,hd⟩) ha'
      exact congrArg some (frontier_hole_eq_of_common_dart F hbm (T.mem birth hb) hd (hda ▸ ha))
  constructor
  · rintro ⟨W,hw,hcW⟩
    obtain ⟨heW,hpW⟩ := marked_traces_eq_prefix W T le_rfl hb
    exact taggedBirth_from_trace V hb (hslot.mp (heW ▸ hw)) (hc.symm.trans (hpW.symm.trans hcW))
  · rintro ⟨W,hw,hcW⟩
    obtain ⟨heW,hpW⟩ := marked_traces_eq_prefix W V le_rfl hb
    exact taggedBirth_from_trace T hb (hslot.mpr (heW ▸ hw)) (hc.trans (hpW.symm.trans hcW))

/-- The hit of any own-peel index at or above the birth count takes
place at or after the birth frontier. -/
theorem taggedBirth_le_hit {A : EdgePeelingAlgorithm} {u : BMap}
    {mark : List u.Dart → Prop} {birth slot count n : ℕ}
    (hb : TaggedDaughterBirth A mark birth slot count)
    (T : FrontierMark A u mark n) (hk : count ≤ T.peels n)
    (hhit : ∃ d ∈ T.hole n, A.next u (A.explore u n) = some d) : birth ≤ n := by
  by_contra! h
  obtain ⟨V,_,hv⟩ := hb
  obtain ⟨he,hc⟩ := marked_traces_eq_prefix T V le_rfl h.le
  have hstep : V.peels (n+1) = V.peels n + 1 := by
    rw [FrontierMark.peels,← he,ite_eq_left hhit]
  have hmono : Monotone V.peels := monotone_nat_of_le_succ (fun i => by
    rw [FrontierMark.peels]; exact Nat.le_add_right _ _)
  have H : V.peels (n+1) ≤ V.peels birth := hmono (Nat.succ_le_of_lt h)
  rw [hstep,← hc, hv] at H
  omega

end GrowthFragmentationMartingales.T68W
