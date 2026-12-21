/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.TurnWindow
public import GrowthFragmentationMartingales.Proofs.T68.LayerTurn
public import GrowthFragmentationMartingales.Proofs.T68.WatchedFrontier
public import GrowthFragmentationMartingales.Proofs.P63.CutGeometry

public section

open Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles GrowthFragmentationMartingales.P63
open scoped Classical ENNReal

namespace GrowthFragmentationMartingales.T68

private theorem prefixSignedPerimeter_cast {p : ℕ} (word : TurnPrefix p) (i : ℕ) :
    (prefixSignedPerimeter word i : ℝ) =
      p + partialSum (fun j => ((prefixLetter word j).increment : ℝ)) i := by
  simp only [prefixSignedPerimeter, Int.cast_add, Int.cast_natCast, Int.cast_sum, partialSum]

/-- A geometric remaining-side count satisfying the clockwise update until
it first vanishes has first zero at the categorical prefix turn time.
No update is needed after that stopping step. -/
theorem prefixTurnTime_eq_first_zero {p : ℕ} {w : TurnPrefix p} {δ : ℝ}
    (hw : w ∈ turnWindow δ p) (R : ℕ → ℕ)
    (hstart : R 0 = 2*p)
    (hstep : ∀ i < 2*p, R i ≠ 0 →
      (R (i+1) : ℝ) = min (2 * (prefixPerimeter w (i+1) : ℝ))
        (max 0 ((R i : ℝ) - (prefixLetter w i).consumption))) :
    R (prefixTurnTime w) = 0 ∧ ∀ i < prefixTurnTime w, R i ≠ 0 := by
  let X := partialSum fun j => ((prefixLetter w j).increment : ℝ)
  let C := fun j => (prefixLetter w j).consumption
  let H := fun j => OrientedStep.one_le_consumption (prefixLetter w j)
  let t := prefixTurnTime w
  have ht : t = turnTime p X C H := rfl
  have htle : t ≤ 2*p := ht ▸ turnTime_le p X C H
  have hzero : turnRemainder p X C t = 0 := ht ▸ turnTime_spec p X C H
  have hbefore (i : ℕ) (hi : i < t) : turnRemainder p X C i ≠ 0 := by
    intro he
    exact (not_le_of_gt hi) (ht.symm ▸ turnTime_le_of_remainder_eq_zero p X C H he)
  have heq (i : ℕ) (hi : i ≤ t) : (R i : ℝ) = turnRemainder p X C i := by
    induction i with
    | zero => simp [hstart, turnRemainder]
    | succ i ih =>
      have hit : i < t := by omega
      have hR : R i ≠ 0 := by
        intro he
        exact hbefore i hit ((ih hit.le).symm.trans (by simp [he]))
      have hi' : i < 2*p := hit.trans_le htle
      have hP : (prefixPerimeter w (i+1) : ℝ) = p + X (i+1) := by
        rw [prefixPerimeter, ← Int.cast_natCast,
          Int.toNat_of_nonneg (prefixSignedPerimeter_nonneg hw (Nat.succ_le_of_lt hi')),
          prefixSignedPerimeter_cast]
      rw [hstep i hi' hR, ih hit.le, turnRemainder, ← hP,
        max_eq_right (by positivity : 0 ≤ 2 * (prefixPerimeter w (i+1) : ℝ))]
  refine ⟨?_, ?_⟩
  · exact_mod_cast (heq t le_rfl).trans hzero
  · intro i hi he
    exact hbefore i hi ((heq i hi.le).symm.trans (by simp [he]))

private theorem cast_sub_max (a b : ℕ) : ((a - b : ℕ) : ℝ) = max 0 ((a : ℝ) - b) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]

/-- A watched layer peel acts on the remaining sides of its current minimum
height by the categorical recurrence. The membership assumption is
automatic for both frozen marked selectors. -/
theorem WatchedPeel.layer_remaining_update {m : BMap} (hm : HasFiniteApproximants m)
    {pick : List (List m.Dart) → Option (List m.Dart)}
    {i : ℕ} (T : WatchedPeel layerAlgorithm m pick i)
    (hpick : ∀ l c, pick l = some c → c ∈ l) :
    let low : m.Dart → Bool := fun a => decide
      (faceHeight m.toRootedMap (m.leftFace (m.edge a)) =
        faceHeight m.toRootedMap (m.leftFace (m.edge T.dart)))
    (T.daughter.countP low : ℝ) =
      min (T.daughter.length : ℝ) (max 0 ((T.cycle.countP low : ℝ) - T.letter.consumption)) := by
  dsimp only
  let low : m.Dart → Bool := fun a => decide
    (faceHeight m.toRootedMap (m.leftFace (m.edge a)) =
      faceHeight m.toRootedMap (m.leftFace (m.edge T.dart)))
  let e := layerAlgorithm.explore m T.time
  let out := peelHole e.faces T.dart (after T.dart T.cycle)
  have hmem : T.daughter ∈ out := hpick _ _ T.daughter_eq
  have hc := T.cycle_mem hpick
  have heven (b : List m.Dart) (hb : b ∈ out) : Even b.length := by
    obtain ⟨v, hfin, f, hiso⟩ := exists_finite_explore_same layerAlgorithm m hm (T.time + 1)
    let : Finite v.Dart := hfin
    have H := explore_cutGeometry layerAlgorithm (T.time + 1) ⟨f, hiso⟩ hm
    apply H.even
    rw [EdgePeelingAlgorithm.explore, T.next_eq]
    exact List.mem_flatMap.mpr ⟨T.cycle, hc, by rwa [ite_eq_left T.dart_mem]⟩
  change (T.daughter.countP low : ℝ) = _
  by_cases hf : m.leftFace T.dart ∈ e.faces
  · have hop : m.edge T.dart ∈ after T.dart T.cycle := by
      obtain ⟨v, hfin, f, hiso⟩ := exists_finite_explore_same layerAlgorithm m hm T.time
      let : Finite v.Dart := hfin
      have Hd := explored_disjoint_inside layerAlgorithm T.time ⟨f, hiso⟩ hm hc
      have H : m.edge T.dart ∈ T.cycle := by
        by_contra hn
        exact Set.disjoint_left.mp Hd hf ⟨T.dart, T.dart_mem, hn, .refl⟩
      have hr : List.Perm (T.dart :: after T.dart T.cycle) T.cycle := by
        rw [cons_after T.dart_mem]
        exact List.rotate_perm _ _
      exact (List.mem_cons.mp (hr.mem_iff.mpr H)).resolve_left (m.edge_ne _)
    have hD : out = [gluingFront T.dart T.cycle, gluingBack T.dart T.cycle].filter (· ≠ []) :=
      peelHole_eq_gluingDaughters hf
    have hsplit := split_arc_at hop
    obtain ⟨hback, hfront, _, _⟩ :=
      countP_gluing_of_turnArc (layerAlgorithm_selected_turnArc m hm T.next_eq hc T.dart_mem) hsplit
    change (gluingBack T.dart T.cycle).countP low =
      min (gluingBack T.dart T.cycle).length ((after T.dart T.cycle).countP low) at hback
    change (gluingFront T.dart T.cycle).countP low =
      min (gluingFront T.dart T.cycle).length
        ((after T.dart T.cycle).countP low - ((gluingBack T.dart T.cycle).length + 1)) at hfront
    have hparent : T.cycle.countP low = (after T.dart T.cycle).countP low + 1 := by
      have H : (T.dart :: after T.dart T.cycle).countP low = T.cycle.countP low := by
        rw [cons_after T.dart_mem]
        exact (List.rotate_perm _ _).countP_eq low
      simpa only [List.countP_cons, show low T.dart = true from decide_eq_true rfl, ite_true] using H.symm
    rw [hD] at hmem
    by_cases hfront' : T.daughter = gluingFront T.dart T.cycle
    · have hB : Even (gluingBack T.dart T.cycle).length := by
        by_cases hnil : gluingBack T.dart T.cycle = []
        · simp [hnil]
        · apply heven
          rw [hD]
          exact List.mem_filter.mpr ⟨by simp, decide_eq_true hnil⟩
      obtain ⟨j, hj⟩ := hB
      have hj' : (gluingBack T.dart T.cycle).length / 2 = j := by omega
      have hN : Int.negSucc j < 0 := by omega
      rw [WatchedPeel.letter, ite_eq_right (not_not_intro hf), ite_eq_left hfront',
        OrientedStep.consumption, hj', hfront', hfront, Nat.cast_min, cast_sub_max, hparent]
      simp only [orientedConsumption, hN, true_and, ite_true, Int.cast_negSucc,
        Nat.cast_add, Nat.cast_one, hj]
      congr 2
      linarith
    · have hback' : T.daughter = gluingBack T.dart T.cycle := by
        simpa [hfront'] using (List.mem_filter.mp hmem).1
      rw [WatchedPeel.letter, ite_eq_right (not_not_intro hf), ite_eq_right hfront',
        OrientedStep.consumption, hback', hback, Nat.cast_min, hparent]
      simp [orientedConsumption]
  · obtain ⟨child, hc', hh⟩ := layerAlgorithm_discovery_consumption m hm T.next_eq hc T.dart_mem hf
    have hchild : T.daughter = child := List.mem_singleton.mp (hc' ▸ hmem)
    rw [WatchedPeel.letter, ite_eq_left hf, hchild]
    simpa [OrientedStep.consumption, orientedConsumption] using hh (m.faceDeg (m.leftFace T.dart) / 2 - 1) false

end GrowthFragmentationMartingales.T68
