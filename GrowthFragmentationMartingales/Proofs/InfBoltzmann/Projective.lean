/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.BallTransfer
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.Realization

@[expose] public section

open MeasureTheory Set Filter PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.UIPT
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.InfBoltzmann

/-- The countable set of radius-`r` balls occurring in bipartite maps. -/
abbrev Ball (r : ℕ) := Quotient (P63.allBallSetoid r)

/-- Forget the outermost layer of a ball. -/
def ballParent (r : ℕ) : Ball (r + 1) → Ball r :=
  Quotient.map' id fun _ _ h => agreeUpTo_mono (Nat.le_succ r) h

/-- Sequences of balls compatible under restriction. -/
abbrev BallPath := {x : ∀ r, Ball r // ∀ r, ballParent r (x (r + 1)) = x r}

/-- Every dart in a fixed ball has its face cycle visible in a later ball.
The representative at level `r + 1` displays the radius-`r` ball used in
the direct limit. -/
def BallsCloseFaces (x : BallPath) : Prop :=
  ∀ s, ∃ r ≥ s, ∀ d ∈ near (x.val (r + 1)).out.toRootedMap s,
    FaceVisible (x.val (r + 1)).out.toRootedMap r d

scoped instance (r : ℕ) : MeasurableSpace (Ball r) := ⊤
scoped instance (r : ℕ) : DiscreteMeasurableSpace (Ball r) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private theorem agrees_iff_ball_eq (r : ℕ) (u v : BMap) :
    u.toRootedMap.AgreeUpTo r v.toRootedMap ↔
      (Quotient.mk (P63.allBallSetoid r) u : Ball r) = Quotient.mk (P63.allBallSetoid r) v :=
  ⟨fun h => Quotient.sound (s := P63.allBallSetoid r) h,
    fun h => Quotient.exact (s := P63.allBallSetoid r) h⟩

private theorem measurableSet_ballsCloseFaces : MeasurableSet {x : BallPath | BallsCloseFaces x} := by
  classical
  have he : {x : BallPath | BallsCloseFaces x} =
      ⋂ s : ℕ, ⋃ r : {r : ℕ // s ≤ r}, {x : BallPath |
        ∀ d ∈ near (x.val (r.val + 1)).out.toRootedMap s,
          FaceVisible (x.val (r.val + 1)).out.toRootedMap r.val d} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, BallsCloseFaces]
    exact ⟨fun h s => let ⟨r, hr, hfaces⟩ := h s; ⟨⟨r, hr⟩, hfaces⟩,
      fun h s => let ⟨r, hfaces⟩ := h s; ⟨r.val, r.property, hfaces⟩⟩
  rw [he]
  apply MeasurableSet.iInter
  intro s
  apply MeasurableSet.iUnion
  intro r
  let S : Set (Ball (r.val + 1)) := {b | ∀ d ∈ near b.out.toRootedMap s,
    FaceVisible b.out.toRootedMap r.val d}
  change MeasurableSet ((fun x : BallPath => x.val (r.val + 1)) ⁻¹' S)
  exact ((measurable_pi_apply (r.val + 1)).comp measurable_subtype_coe)
    (show MeasurableSet S from MeasurableSpace.measurableSet_top)

private theorem exists_realization {x : BallPath} (h : BallsCloseFaces x) :
    ∃ m : BMap, ∀ r, Quotient.mk (P63.allBallSetoid r) m = x.val r := by
  let T (i : ℕ) := (x.val (i + 1)).out
  have hparent (r : ℕ) : Quotient.mk (P63.allBallSetoid r) (T r) = x.val r := by
    rw [← x.property r, ← Quotient.out_eq (x.val (r + 1))]
    rfl
  have hstep (i : ℕ) : (T i).toRootedMap.AgreeUpTo (i + 1) (T (i + 1)).toRootedMap := by
    apply (agrees_iff_ball_eq _ _ _).mpr
    rw [hparent, Quotient.out_eq]
  obtain ⟨m, hm⟩ := exists_bmap_of_agree T hstep h
  exact ⟨m, fun r => ((agrees_iff_ball_eq r _ _).mp (hm r)).symm.trans (hparent r)⟩

/-- Push a law on coherent balls forward to maps if it almost surely
displays the full face cycles. -/
theorem exists_map_law_of_ball_law [Nonempty BMap]
    (ν : Measure BallPath) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, BallsCloseFaces x) :
    ∃ μ : Measure BMap, IsProbabilityMeasure μ ∧ ∀ r (b : Ball r),
      μ (P63.mapCylinder r b.out) = ν {x | x.val r = b} := by
  classical
  let F (x : BallPath) : BMap :=
    if h : BallsCloseFaces x then Classical.choose (exists_realization h) else Classical.arbitrary BMap
  have hgood (x : BallPath) (h : BallsCloseFaces x) (r : ℕ) :
      Quotient.mk (P63.allBallSetoid r) (F x) = x.val r := by
    rw [show F x = Classical.choose (exists_realization h) from dite_eq_left h]
    exact Classical.choose_spec (exists_realization h) r
  have hF : Measurable F := by
    apply measurable_generateFrom
    rintro _ ⟨r, m, rfl⟩
    let B : Set BallPath := {x | x.val r = Quotient.mk (P63.allBallSetoid r) m}
    have hB : MeasurableSet B :=
      ((measurable_pi_apply r).comp measurable_subtype_coe) (measurableSet_singleton _)
    have hpre : F ⁻¹' P63.mapCylinder r m =
        ({x | BallsCloseFaces x} ∩ B) ∪
          ({x | ¬ BallsCloseFaces x} ∩ (fun _ : BallPath => Classical.arbitrary BMap) ⁻¹'
            P63.mapCylinder r m) := by
      ext x
      by_cases hx : BallsCloseFaces x
      · simp [hx, B, P63.mapCylinder, agrees_iff_ball_eq, hgood x hx, eq_comm]
      · simp [hx, F]
    change MeasurableSet (F ⁻¹' P63.mapCylinder r m)
    rw [hpre]
    have hm : MeasurableSet (P63.mapCylinder r m) :=
      MeasurableSpace.measurableSet_generateFrom ⟨r, m, rfl⟩
    exact (measurableSet_ballsCloseFaces.inter hB).union
      (measurableSet_ballsCloseFaces.compl.inter (measurable_const hm))
  refine ⟨ν.map F, inferInstance, fun r b => ?_⟩
  have hb : MeasurableSet (P63.mapCylinder r b.out) :=
    MeasurableSpace.measurableSet_generateFrom ⟨r, b.out, rfl⟩
  rw [Measure.map_apply hF hb]
  apply measure_congr
  filter_upwards [hν] with x hx
  apply propext
  change b.out.toRootedMap.AgreeUpTo r (F x).toRootedMap ↔ x.val r = b
  rw [agrees_iff_ball_eq, hgood x hx, Quotient.out_eq, eq_comm]

end GrowthFragmentationMartingales.InfBoltzmann
