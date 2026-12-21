/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.StoppedHistory
public import GrowthFragmentationMartingales.Proofs.P66.MarkedWatch

public section

open MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68

/-- Follow the locally largest daughter from a specified frontier slot,
using global exploration time after the birth. -/
@[expose] noncomputable def daughterAt (A : EdgePeelingAlgorithm) (m : BMap)
    (birth slot : ℕ) : ℕ → Option (List m.Dart)
  | 0 => (A.explore m birth).holes[slot]?
  | k + 1 => (daughterAt A m birth slot k).bind fun c =>
    let e := A.explore m (birth + k)
    match A.next m e with
    | none => some c
    | some d => if d ∈ c then
        EdgePeelingAlgorithm.pickLargest (peelHole e.faces d (after d c))
      else some c

theorem daughterAt_mem (A : EdgePeelingAlgorithm) (m : BMap) (birth slot k : ℕ)
    {c : List m.Dart} (hc : daughterAt A m birth slot k = some c) :
    c ∈ (A.explore m (birth + k)).holes := by
  induction k generalizing c with
  | zero => exact List.mem_of_getElem? hc
  | succ k ih =>
    rw [daughterAt] at hc
    cases hb : daughterAt A m birth slot k with
    | none => simp [hb] at hc
    | some b =>
      have hm := ih hb
      simp only [hb, Option.bind_some] at hc
      rw [← Nat.add_assoc, EdgePeelingAlgorithm.explore]
      cases hd : A.next m (A.explore m (birth + k)) with
      | none =>
        simp only [hd] at hc
        exact (Option.some.inj hc) ▸ hm
      | some d =>
        simp only [hd] at hc
        by_cases hdb : d ∈ b
        · rw [ite_eq_left hdb] at hc
          exact List.mem_flatMap.mpr ⟨b,hm,by
            rw [ite_eq_left hdb]
            exact List.mem_of_find?_eq_some hc⟩
        · rw [ite_eq_right hdb, Option.some.injEq] at hc
          subst c
          exact List.mem_flatMap.mpr ⟨b,hm,by simp [hdb]⟩

theorem daughterAt_map {A : EdgePeelingAlgorithm} {m u : BMap} [Finite m.Dart]
    {birth slot k N : ℕ} (hk : birth + k ≤ N) {f : m.Dart → u.Dart}
    (hf : IsIso f (A.explore m N) (A.explore u N)) :
    daughterAt A u birth slot k =
      (daughterAt A m birth slot k).map (List.map (across f)) := by
  let g := across f
  let H := P66.peelHistoryMap_of_historyIso A hf
  induction k with
  | zero =>
    simp only [daughterAt, H.holes birth (by omega : birth ≤ N), List.getElem?_map]
  | succ k ih =>
    have h₀ : birth + k ≤ N := by omega
    simp only [daughterAt, ih h₀, H.next _ h₀]
    cases hb : daughterAt A m birth slot k with
    | none => rfl
    | some b =>
      cases hd : A.next m (A.explore m (birth + k)) with
      | none => rfl
      | some d =>
        have hm := daughterAt_mem A m birth slot k hb
        have hmem := H.mem_map_iff h₀ hd hm
        simp only [Option.map_some, Option.bind_some]
        by_cases hdb : d ∈ b
        · rw [ite_eq_left (hmem.mpr hdb), ite_eq_left hdb,
            P66.peelHole_map_of_history_iso A (by omega : birth + k + 1 ≤ N) hf hm hdb hd,
            P66.pickLargest_map]
        · rw [ite_eq_right (fun h => hdb (hmem.mp h)), ite_eq_right hdb]
          rfl

/-- The first live branch frontier with no side at or below the birth
peel's height. Every earlier live frontier has a lower side. -/
@[expose] def DaughterLayerStop (birth slot r : ℕ) (u : BMap) (k j : ℕ) : Prop :=
  ∃ c : List u.Dart,
    daughterAt layerAlgorithm u birth slot k = some c ∧
    (layerAlgorithm.explore u (birth + k)).holes[j]? = some c ∧
    (∀ a ∈ c, (r : WithTop ℕ) < exploredHeight (layerAlgorithm.explore u (birth + k)) (u.edge a)) ∧
    ∀ i < k, ∃ b a, daughterAt layerAlgorithm u birth slot i = some b ∧
      a ∈ b ∧ exploredHeight (layerAlgorithm.explore u (birth + i)) (u.edge a) ≤ (r : WithTop ℕ)

theorem DaughterLayerStop.transfer {m u : BMap} [Finite m.Dart] {birth slot r k j : ℕ}
    (h : (layerAlgorithm.explore m (birth + k)).Same (layerAlgorithm.explore u (birth + k)))
    (hs : DaughterLayerStop birth slot r m k j) :
    DaughterLayerStop birth slot r u k j := by
  obtain ⟨f,hf⟩ := h
  let g := across f
  let A := layerAlgorithm
  have height {i : ℕ} (hi : i ≤ k) {b : List m.Dart}
      (hb : daughterAt A m birth slot i = some b) {a : m.Dart} (ha : a ∈ b) :
      exploredHeight (A.explore u (birth + i)) (u.edge (g a)) =
        exploredHeight (A.explore m (birth + i)) (m.edge a) := by
    have V := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m (birth + i))
    exact exploredHeight_across (finite_history_prefix_iso A (by omega) hf) V
      (V.right_side b (daughterAt_mem A m birth slot i hb) a ha)
  obtain ⟨c,hc,hj,hh,hprev⟩ := hs
  refine ⟨c.map g, ?_, ?_, ?_, ?_⟩
  · rw [daughterAt_map le_rfl hf, hc, Option.map_some]
  · rw [hf.holes, List.getElem?_map, hj, Option.map_some]
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact (height le_rfl hc hb).symm ▸ hh b hb
  · intro i hi
    obtain ⟨b,a,hb,ha,hl⟩ := hprev i hi
    exact ⟨b.map g,g a,by rw [daughterAt_map (by omega) hf, hb, Option.map_some],
      List.mem_map_of_mem ha, (height hi.le hb ha).symm ▸ hl⟩

/-- On a stopped history cylinder, the cut of the branch's current
daughter has the ordinary Boltzmann law at its current half-perimeter. -/
theorem measure_ordinary_daughterLayer_restart {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {m : BMap} [Finite m.Dart] {ℓ birth slot r k : ℕ}
    (hp : m.perimeter = 2 * ℓ) (j : Fin (layerAlgorithm.explore m (birth + k)).holes.length)
    (hs : DaughterLayerStop birth slot r m k j.val) {B : Set BMap} (hB : MeasurableSet B) :
    let E := {u | (layerAlgorithm.explore m (birth + k)).Same (layerAlgorithm.explore u (birth + k))}
    boltzmannLaw q ℓ {u | u ∈ E ∧ DaughterLayerStop birth slot r u k j.val ∧
        ∀ d, (layerAlgorithm.explore u (birth + k)).holes[j.val]? = some d →
          ∃ (H : CutGeometry (layerAlgorithm.explore u (birth + k)))
            (hd : d ∈ (layerAlgorithm.explore u (birth + k)).holes), H.filling hd ∈ B} =
      boltzmannLaw q ℓ E * boltzmannLaw q ((layerAlgorithm.explore m (birth + k)).holes[j].length / 2) B := by
  dsimp only
  convert measure_ordinary_restart_cut hq layerAlgorithm hp (birth + k) j hB using 2
  ext u
  exact ⟨fun ⟨h,_,ht⟩ => ⟨h,ht⟩, fun ⟨h,ht⟩ => ⟨h,hs.transfer h,ht⟩⟩

end GrowthFragmentationMartingales.T68W
