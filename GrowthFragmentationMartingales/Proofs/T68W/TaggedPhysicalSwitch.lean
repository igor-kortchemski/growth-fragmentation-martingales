/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedBinaryObservation
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedCellSwitchLaw
public import GrowthFragmentationMartingales.Proofs.T68R.ActiveRestartReadout
public import GrowthFragmentationMartingales.Proofs.S42.TiltedRegularity

public section

open Set MeasureTheory
open BGW.Skorokhod (DLoc)
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open N6 N21

/-- The switch age, the mother's stopped age path, and the birth mass
of the tagged daughter. -/
abbrev PhysicalSwitchHistory := (ℝ≥0 × Path) × ℝ

/-- Physical observations of the restarted mother and the tagged
daughter, including the leaf viewed from the daughter. -/
abbrev TaggedPhysicalSwitch := PhysicalSwitchHistory × ((Ulam → Path) × TaggedCells)

@[expose] noncomputable def drivingCells (α x : ℝ) (Y : DrivingArray) : Ulam → Path :=
  cell α x (fun u => (Y u).1.1) (fun u => (Y u).2)

theorem measurable_drivingCells (α : ℝ) :
    Measurable (fun p : ℝ × DrivingArray => drivingCells α p.1 p.2) := by
  let z (p : ℝ × DrivingArray) (u : Ulam) :=
    initialSize α p.1 (fun v => (p.2 v).1.1) (fun v => (p.2 v).2) u
  have he (p : ℝ × DrivingArray) (u : Ulam) :
      drivingCells α p.1 p.2 u = cellProcess α (z p u) (p.2 u).1.1 (p.2 u).2 := by
    cases u <;> rfl
  have hD (u : Ulam) : Measurable (fun p : ℝ × DrivingArray => p.2 u) :=
    (measurable_pi_apply u).comp measurable_snd
  have hz (u : Ulam) : Measurable (fun p => z p u) := by
    induction u with
    | nil => exact measurable_fst
    | cons j u ih =>
      change Measurable (fun p : ℝ × DrivingArray => negJumpSize (drivingCells α p.1 p.2 u) j)
      simp only [he]
      exact (measurable_ranked_cellProcess ih (hD u).fst (hD u).snd α j).2
  apply Measurable.of_eval
  intro u
  apply Measurable.of_eval
  intro t
  simp only [he]
  exact measurable_cellProcess_eval (hz u) (hD u).fst (hD u).snd measurable_const α

/-- Project the independent restart arrays using the two masses
recorded in the stopped history. -/
@[expose] noncomputable def physicalSwitchOfRows {x : ℝ} (α : ℝ) (hx : 0 < x)
    (H : ℝ≥0 × DLoc) (A : DrivingArray) (p : DrivingArray × (ℕ → ℕ)) : TaggedPhysicalSwitch :=
  let z := switchBirthSize α hx H
  (((switchAge α x H, (switchPrefix α hx H).1), z),
    (drivingCells α (switchMass x H) A, drivingCells α z p.1, p.2))

theorem measurable_physicalSwitchOfRows {x : ℝ} (α : ℝ) (hx : 0 < x) :
    Measurable (fun p : (ℝ≥0 × DLoc) × (DrivingArray × (DrivingArray × (ℕ → ℕ))) =>
      physicalSwitchOfRows α hx p.1 p.2.1 p.2.2) := by
  let I := (ℝ≥0 × DLoc) × (DrivingArray × (DrivingArray × (ℕ → ℕ)))
  have hp : Measurable (Prod.fst : I → ℝ≥0 × DLoc) := measurable_fst
  have hz := (measurable_switchBirthSize α hx).comp hp
  have hs := (measurable_switchAge α x).comp hp
  have hf := (measurable_pi_iff.mpr DLoc.measurable_eval).comp
    ((measurable_switchPrefix α hx).comp hp)
  have hm := (measurable_switchMass x).comp hp
  exact ((hs.prodMk hf).prodMk hz).prodMk
    (((measurable_drivingCells α).comp (hm.prodMk measurable_snd.fst)).prodMk
      (((measurable_drivingCells α).comp (hz.prodMk measurable_snd.snd.fst)).prodMk
        measurable_snd.snd.snd))

/-- Read the mother's new age paths from the old paths. Her later
daughters are reindexed by matching birth ages across the cut. -/
@[expose] noncomputable def observedRestartMother (B : ℕ → Path → ℝ≥0∞)
    (f : Ulam → Path) (s : ℝ≥0) (g : Path) (u : Ulam) : Path :=
  match u with
  | [] => g
  | k :: v =>
    let j := (k :: v).getLast (by simp)
    let t := B j g
    if t = ⊤ then 0
    else f ((k :: v).dropLast ++ [alignedRank (fun i => B i (f [])) ((s : ℝ≥0∞) + t)])

private theorem observedRestartMother_append (B : ℕ → Path → ℝ≥0∞)
    (f : Ulam → Path) (s : ℝ≥0) (g : Path) (v : Ulam) (j : ℕ) :
    observedRestartMother B f s g (v ++ [j]) =
      if B j g = ⊤ then 0
      else f (v ++ [alignedRank (fun i => B i (f [])) ((s : ℝ≥0∞) + B j g)]) := by
  have h (u : Ulam) (hu : u ≠ []) : observedRestartMother B f s g u =
      if B (u.getLast hu) g = ⊤ then 0
      else f (u.dropLast ++ [alignedRank (fun i => B i (f [])) ((s : ℝ≥0∞) + B (u.getLast hu) g)]) := by
    cases u with
    | nil => exact (hu rfl).elim
    | cons => rfl
  rw [h _ (by simp), List.dropLast_concat, List.getLast_append_singleton]

theorem measurable_observedRestartMother {B : ℕ → Path → ℝ≥0∞} (hB : ∀ j, Measurable (B j)) :
    Measurable (fun p : (Ulam → Path) × (ℝ≥0 × Path) =>
      observedRestartMother B p.1 p.2.1 p.2.2) := by
  apply Measurable.of_eval
  intro u
  cases u with
  | nil => exact measurable_snd.snd
  | cons k v =>
    let j := (k :: v).getLast (by simp)
    let t (p : (Ulam → Path) × (ℝ≥0 × Path)) := B j p.2.2
    have ht : Measurable t := (hB j).comp measurable_snd.snd
    have hk (i : ℕ) : Measurable (fun p : (Ulam → Path) × (ℝ≥0 × Path) => B i (p.1 [])) :=
      (hB i).comp ((measurable_pi_apply []).comp measurable_fst)
    have hs := (measurable_coe_nnreal_ennreal.comp measurable_snd.fst).add ht
    have hr := measurable_alignedRank hk hs
    have hf : Measurable (fun p : (Ulam → Path) × ℕ => p.1 ((k :: v).dropLast ++ [p.2])) :=
      measurable_from_prod_countable_left fun i => measurable_pi_apply ((k :: v).dropLast ++ [i])
    exact measurable_const.ite (measurableSet_eq_fun ht measurable_const)
      (hf.comp (measurable_fst.prodMk hr))

private theorem observedRestartMother_eq {α x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (D₀ : DrivingArray) (i : JumpCutIndex) (Y : DrivingArray)
    (hcut : jumpCut i (Y []).1.1 < (Y []).2)
    (hfin : jumpPowerSum (motherPath α x (Y [])) q ⊤ ≠ ⊤)
    (B : ℕ → Path → ℝ≥0∞)
    (hB : ∀ j z y l, IsCadlag y → B j (cellProcess α z y l) = negJumpTime (cellProcess α z y l) j) :
    let d := Y []
    let H := jumpCutHistory i d.1
    let s := switchAge α x H
    let A := ordinarySwitchRows α hx D₀ i d (fun j u => Y (u ++ [j]))
    observedRestartMother B (drivingCells α x Y) s (fun t => drivingCells α x Y [] (s+t)) =
      drivingCells α (switchMass x H) A.1 := by
  intro d H s A
  let R := jumpRestart i d
  let g := restartedMother α x s d
  let D (j : ℕ) (u : Ulam) := Y (u ++ [j])
  have hm : motherPath α x d s = switchMass x H := motherPath_switchAge hx i d hcut
  have hlive : 0 < motherPath α x d s := by rw [hm, switchMass]; exact mul_pos hx (Real.exp_pos _)
  have hR : motherRestartDriver α x s d = R := motherRestartDriver_eq_jumpRestart hx i d
  have hg : g = motherPath α (switchMass x H) R := by
    change motherPath α (motherPath α x d s) (motherRestartDriver α x s d) = _
    rw [hm, hR]
  have hs : (fun t => drivingCells α x Y [] (s+t)) = g := by
    funext t
    exact cellProcess_restart_clockCut d.1.2 hx hlive t
  have hBG (j : ℕ) : B j g = negJumpTime g j := by
    rw [hg]
    exact hB j _ _ _ R.1.2
  have hBF (j : ℕ) : B j (drivingCells α x Y []) = negJumpTime (motherPath α x d) j :=
    hB j _ _ _ d.1.2
  rw [hs]
  funext u
  by_cases hu : u = []
  · subst u
    exact hg
  let j := u.getLast hu
  let L (k : ℕ) := selectSwitchRows D₀ s (switchPrefix α hx H).1 g
    (negJumpTime (motherPath α x d)) D (.late k)
  have hA : A.1 = assembleDrivers R L := by
    dsimp only [A, ordinarySwitchRows, originalSwitchTrees, L]
    rw [hg]
    rfl
  have hA' : drivingCells α (switchMass x H) A.1 (u.dropLast ++ [j]) =
      cell α (negJumpSize g j) (fun v => (L j v).1.1) (fun v => (L j v).2) u.dropLast := by
    rw [hA, drivingCells, cell_assembleDrivers_daughter, ← hg]
  rw [← List.dropLast_append_getLast hu, observedRestartMother_append, hA', hBG]
  by_cases hj : negJumpTime g j = ⊤
  · rw [ite_eq_left hj]
    have hz : negJumpSize g j = 0 := N20.negJumpSize_eq_zero_of_unranked (fun h => negJumpTime_ne_top_iff.mpr h hj)
    rw [hz, cell_eq_zero_of_nonpos le_rfl]
  · rw [ite_eq_right hj]
    obtain ⟨hsel, hsize⟩ := futureRank_selected_of_realized hx hq d hlive hfin hj
    have hidx : alignedRank (fun k => B k (drivingCells α x Y []))
        ((s : ℝ≥0∞) + negJumpTime g j) = futureRank α x s d j := by
      simp only [hBF]
      have he := futureRank_spec hsel
      have ha := alignedRank_spec ⟨_, he⟩
      exact rank_eq_of_time_eq
        (ha.trans_ne (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, hj⟩))
        (ha.trans he.symm)
    rw [hidx]
    have hL : L j = D (futureRank α x s d j) :=
      selectSwitchRows_late D₀ D hx hq d _ hlive hfin hj
    simp only [hL]
    change drivingCells α x Y (u.dropLast ++ [futureRank α x s d j]) = _
    rw [drivingCells, cell_subtree]
    change cell α (negJumpSize (motherPath α x d) (futureRank α x s d j))
      (fun v => (D (futureRank α x s d j) v).1.1) (fun v => (D (futureRank α x s d j) v).2) u.dropLast = _
    rw [hsize]

/-- The first live tagged switch is an observation of the physical cell
paths and the leaf. -/
theorem exists_taggedPhysicalSwitch_observation (α : ℝ) :
    ∃ G : TaggedCells → TaggedPhysicalSwitch, Measurable G ∧
      ∀ {x q : ℝ} (hx : 0 < x) (_hq : 0 ≤ q) (D₀ : DrivingArray)
        (i : JumpCutIndex) (Y : DrivingArray) (ℓ : ℕ → ℕ),
      jumpCut i (Y []).1.1 < (Y []).2 →
      jumpPowerSum (motherPath α x (Y [])) q ⊤ ≠ ⊤ →
      negJumpTime (motherPath α x (Y [])) (ℓ 0) =
        (switchAge α x (jumpCutHistory i (Y []).1) : ℝ≥0∞) →
      let H := jumpCutHistory i (Y []).1
      G (drivingCells α x Y, ℓ) =
        physicalSwitchOfRows α hx H (ordinarySwitchRows α hx D₀ i (Y [])
          (fun j u => Y (u ++ [j]))).1 ((fun u => Y (u ++ [ℓ 0])), fun k => ℓ (k+1)) := by
  choose B Z hB hZ hrep using exists_ranked_cell_observation α
  obtain ⟨eval, he, heval⟩ := exists_measurable_cellEval_observation
  let f (p : TaggedCells) := p.1 []
  let j (p : TaggedCells) := p.2 0
  let s (p : TaggedCells) := (B (j p) (f p)).toNNReal
  let z (p : TaggedCells) := Z (j p) (f p)
  let pre (p : TaggedCells) (t : ℝ≥0) := eval (f p, min t (s p))
  let post (p : TaggedCells) (t : ℝ≥0) := eval (f p, s p + t)
  let daughter (p : TaggedCells) (u : Ulam) := p.1 (u ++ [j p])
  let G (p : TaggedCells) : TaggedPhysicalSwitch :=
    (((s p, pre p), z p), observedRestartMother B p.1 (s p) (post p),
      daughter p, fun k => p.2 (k+1))
  have hf : Measurable f := (measurable_pi_apply []).comp measurable_fst
  have hj : Measurable j := (measurable_pi_apply 0).comp measurable_snd
  have hs : Measurable s :=
    ((measurable_from_prod_countable_left (f := fun p : Path × ℕ => B p.2 p.1) hB).comp
      (hf.prodMk hj)).ennreal_toNNReal
  have hz : Measurable z :=
    (measurable_from_prod_countable_left (f := fun p : Path × ℕ => Z p.2 p.1) hZ).comp
      (hf.prodMk hj)
  have hp : Measurable pre :=
    Measurable.of_eval fun t => he.comp (hf.prodMk (measurable_const.min hs))
  have hpost : Measurable post :=
    Measurable.of_eval fun t => he.comp (hf.prodMk (hs.add_const t))
  have hD : Measurable daughter := Measurable.of_eval fun u =>
    (measurable_from_prod_countable_left (f := fun p : (Ulam → Path) × ℕ => p.1 (u ++ [p.2]))
      (fun k => measurable_pi_apply (u ++ [k]))).comp (measurable_fst.prodMk hj)
  refine ⟨G, ((hs.prodMk hp).prodMk hz).prodMk
    (((measurable_observedRestartMother hB).comp (measurable_fst.prodMk (hs.prodMk hpost))).prodMk
      (hD.prodMk (Measurable.of_eval fun k => (measurable_pi_apply (k+1)).comp measurable_snd))), ?_⟩
  intro x q hx hq D₀ i Y ℓ hcut hfin htime H
  let p : TaggedCells := (drivingCells α x Y, ℓ)
  let d := Y []
  have hs' : s p = switchAge α x H := by
    change (B (ℓ 0) (motherPath α x d)).toNNReal = _
    have hr : B (ℓ 0) (motherPath α x d) = negJumpTime (motherPath α x d) (ℓ 0) :=
      (hrep (ℓ 0) x d.1.1 d.2 d.1.2).1
    rw [hr, show negJumpTime (motherPath α x d) (ℓ 0) = _ from htime, ENNReal.toNNReal_coe]
  have hz' : z p = switchBirthSize α hx H := by
    change Z (ℓ 0) (motherPath α x d) = _
    exact ((hrep (ℓ 0) x d.1.1 d.2 d.1.2).2).trans
      (switchBirthSize_eq_negJumpSize hx i d hcut htime).symm
  have hp' : pre p = (switchPrefix α hx H).1 := by
    rw [switchPrefix_jumpCutHistory hx i d hcut]
    funext t
    change eval (motherPath α x d, min t (s p)) = _
    rw [hs']
    exact heval α x d.1.1 d.2 d.1.2 _
  have hpost' : post p = fun t => drivingCells α x Y [] (switchAge α x H + t) := by
    funext t
    change eval (motherPath α x d, s p + t) = _
    rw [hs']
    exact heval α x d.1.1 d.2 d.1.2 _
  have hD' : daughter p = drivingCells α (switchBirthSize α hx H) (fun u => Y (u ++ [ℓ 0])) := by
    funext u
    change drivingCells α x Y (u ++ [ℓ 0]) = _
    simp only [drivingCells]
    rw [cell_subtree, switchBirthSize_eq_negJumpSize hx i d hcut htime]
    rfl
  change G p = _
  unfold G physicalSwitchOfRows
  rw [hs', hp', hz', hpost', hD',
    observedRestartMother_eq hx hq D₀ i Y hcut hfin B (fun k x y l hy => (hrep k x y l hy).1)]

end GrowthFragmentationMartingales.T68W
