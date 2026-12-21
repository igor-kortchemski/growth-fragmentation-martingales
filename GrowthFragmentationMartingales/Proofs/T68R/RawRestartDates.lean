/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.SwitchCandidateLaw

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc)
open scoped NNReal ENNReal Topology

namespace GrowthFragmentationMartingales.T68R

open N6 N21

theorem raw_cell_eq_cellProcess (α : ℝ) (A : DrivingArray) (u : Ulam) :
    cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u =
      cellProcess α (initialSize α 1 (fun v => (A v).1.1) (fun v => (A v).2) u)
        (A u).1.1 (A u).2 := by
  cases u <;> rfl

private theorem measurable_raw_initialSize (α : ℝ) (u : Ulam) :
    Measurable (fun A : DrivingArray => initialSize α 1 (fun v => (A v).1.1) (fun v => (A v).2) u) := by
  induction u with
  | nil => exact measurable_const
  | cons j u ih =>
    change Measurable (fun A : DrivingArray => negJumpSize (cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u) j)
    simp only [raw_cell_eq_cellProcess]
    exact (measurable_ranked_cellProcess ih (measurable_pi_apply u).fst (measurable_pi_apply u).snd α j).2

theorem measurable_raw_birthTime (α : ℝ) (u : Ulam) :
    Measurable (fun A : DrivingArray => birthTime α 1 (fun v => (A v).1.1) (fun v => (A v).2) u) := by
  induction u with
  | nil => exact measurable_const
  | cons j u ih =>
    simp only [birthTime, raw_cell_eq_cellProcess]
    exact ih.add ((measurable_ranked_cellProcess (measurable_raw_initialSize α u)
      (measurable_pi_apply u).fst (measurable_pi_apply u).snd α j).1)

theorem measurable_raw_cellEval_joint (α : ℝ) (u : Ulam) :
    Measurable (fun z : DrivingArray × ℝ≥0 =>
      cell α 1 (fun v => (z.1 v).1.1) (fun v => (z.1 v).2) u z.2) := by
  simp only [raw_cell_eq_cellProcess]
  exact measurable_cellProcess_eval ((measurable_raw_initialSize α u).comp measurable_fst)
    ((measurable_pi_apply u).fst.comp measurable_fst)
    ((measurable_pi_apply u).snd.comp measurable_fst) measurable_snd α

theorem measurable_raw_cellNegJumpTime (α : ℝ) (u : Ulam) (j : ℕ) :
    Measurable (fun A : DrivingArray =>
      negJumpTime (cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u) j) := by
  simp only [raw_cell_eq_cellProcess]
  exact (measurable_ranked_cellProcess (measurable_raw_initialSize α u)
    (measurable_pi_apply u).fst (measurable_pi_apply u).snd α j).1

theorem measurable_raw_cellEval (α : ℝ) (u : Ulam) (t : ℝ≥0) :
    Measurable (fun A : DrivingArray => cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u t) := by
  simp only [raw_cell_eq_cellProcess]
  exact measurable_cellProcess_eval (measurable_raw_initialSize α u) (measurable_pi_apply u).fst
    (measurable_pi_apply u).snd measurable_const α

theorem measurable_raw_cellAtEval (α : ℝ) (u : Ulam) (t : ℝ≥0) :
    Measurable (fun A : DrivingArray => cellAt α 1 (fun v => (A v).1.1) (fun v => (A v).2) u t) :=
  measurable_cellAt_param measurable_const (fun v => (measurable_pi_apply v).fst)
    (fun v => (measurable_pi_apply v).snd) α u (measurable_const (a := t))

/-- At a positive restart mass the normalized unit-tree cutoff
conditions give candidate dates covering the physical readout. -/
@[expose] def RestartReadoutRegular (α : ℝ) (b m : ℝ≥0) (A : DrivingArray) : Prop :=
  (∀ u, IsCadlag (cellAt α 1 (fun v => (A v).1.1) (fun v => (A v).2) u)) ∧
  (∀ u, IsCadlag (cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u) ∧
    (b : ℝ) / m ∉ rationalPrefixInfima (cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u)) ∧
  ∀ T, (retainedBirths α 1 ((b : ℝ) / m) (fun v => (A v).1.1) (fun v => (A v).2) T).Finite

/-- The selected original restart rows have disjoint post-activation
discontinuities whenever their unit readouts satisfy the cutoff
conditions. The active-row test has already been transferred from
the product law. -/
theorem ae_firstRetainedRawSplit_restart_readouts_disjoint
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} [NullSingletonClass c.levy]
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (D₀ : DrivingArray)
    {α x q : ℝ} (hα : α < 0) (hx : 0 < x) (hq : c.IsRoot q) (hneg : c.levy (Iio (0 : ℝ)) ≠ 0)
    {b : ℝ≥0} (hb : 0 < b) (e : ℕ → JumpCutIndex) (n : ℕ)
    (hpow : ∀ᵐ w ∂μ, jumpPowerSum (cell α x (ξ w) (ζ w) []) q ⊤ ≠ ⊤) :
    let d (w : Ω) := drivingArray hξ w []
    let H (w : Ω) := jumpCutHistory (e n) (d w).1
    let E := {w | firstLiveJump e n (d w) ∧ FirstRetainedRawSplit x b (H w).1 (H w).2.1}
    let U (w : Ω) := originalSwitchTrees α hx D₀ (e n) (d w) (fun j u => drivingArray hξ w (u ++ [j]))
    ∀ᵐ w ∂μ.restrict E,
      let m := (switchMass x (H w)).toNNReal
      let p := (switchBirthSize α hx (H w)).toNNReal
      RestartReadoutRegular α b m (U w).1 → RestartReadoutRegular α b p (U w).2.1 →
      ∀ t : ℝ≥0, 0 < t → ∀ u v : List Bool,
        ContinuousAt (fun s => cellBinaryReadout α (m : ℝ) b
          (fun j => ((U w).1 j).1.1) (fun j => ((U w).1 j).2) s u) t ∨
        ContinuousAt (fun s => cellBinaryReadout α (p : ℝ) b
          (fun j => ((U w).2.1 j).1.1) (fun j => ((U w).2.1 j).2) s v) t := by
  intro d H E U
  obtain ⟨C, hC, hCa, hCong, hCov⟩ :=
    exists_measurable_unit_restartDateFamily_of_eval α (fun (A : DrivingArray) u => (A u).1.2)
      (measurable_raw_birthTime α) (measurable_raw_cellEval α) (measurable_raw_cellAtEval α)
  have hrows (H : ℝ≥0 × DLoc) (R : KilledDriver) (D D' : SwitchSlot → DrivingArray)
      (h : ∀ k, switchActive (switchAge α x H) (switchPrefix α hx H).1
        (motherPath α (switchMass x H) R) k → D k = D' k) :
      SwitchCandidateSeparated α hx b C (H, switchTrees R D) ↔
        SwitchCandidateSeparated α hx b C (H, switchTrees R D') :=
    switchCandidateSeparated_switchTrees_congr hx H R h (fun i A A' h₁ h₂ h₃ => hCong A A' h₁ h₂ h₃ i)
  have hc := ae_firstRetainedRawSplit_switchCandidateSeparated hξ D₀ hα hx hq hneg hb e n hC hCa hrows
  have hd : Measurable d := (measurable_pi_apply []).comp (measurable_drivingArray hξ)
  have hH : Measurable H := (measurable_jumpCutHistory (e n)).comp hd.fst
  have hE : MeasurableSet E := (hd (measurableSet_firstLiveJump e n)).inter
    (hH (measurableSet_firstRetainedRawSplit x hb))
  filter_upwards [hc, ae_restrict_mem hE, ae_restrict_of_ae hpow] with w hw he hp
  let m := (switchMass x (H w)).toNNReal
  let p := (switchBirthSize α hx (H w)).toNNReal
  change RestartReadoutRegular α b m (U w).1 → RestartReadoutRegular α b p (U w).2.1 → _
  intro hl hr t ht u v
  have hgate := switchTaggedLive_of_firstRetainedRawSplit hx hb hq.1 (e n) (d w) he.1.2 hp he.2
  have hm : 0 < m := Real.toNNReal_pos.mpr (mul_pos hx (Real.exp_pos _))
  have hd₀ := hgate
  obtain ⟨j₀, hj₀⟩ := hgate
  have hjf : negJumpTime (switchPrefix α hx (H w)).1 j₀ ≠ ⊤ := hj₀.trans_ne ENNReal.coe_ne_top
  obtain ⟨t₀, ht₀⟩ := negJumpTime_ne_top_iff.mp hjf
  have htEq : t₀ = switchAge α x (H w) :=
    ENNReal.coe_inj.mp ((negJumpTime_of_rank ht₀).symm.trans hj₀)
  have hp₀ : 0 < p := by
    apply Real.toNNReal_pos.mpr
    change 0 < negJump (switchPrefix α hx (H w)).1 (switchAge α x (H w))
    rw [← htEq]
    exact ht₀.1
  by_contra! h
  obtain ⟨i, hi⟩ := exists_restartCandidateDate_of_discontinuous b m hm _ _
    (fun i z => C i ((U w).1, z)) (hCov _ hl.1 _ hl.2.1 hl.2.2) hl.2.2 ht u h.1
  obtain ⟨j, hj⟩ := exists_restartCandidateDate_of_discontinuous b p hp₀ _ _
    (fun i z => C i ((U w).2.1, z)) (hCov _ hr.1 _ hr.2.1 hr.2.2) hr.2.2 ht v h.2
  have hsep := hw hd₀ i j
  change 0 < _ → _ < ⊤ → _ at hsep
  exact hsep (hi.symm ▸ ENNReal.coe_pos.mpr ht) (hi.symm ▸ ENNReal.coe_lt_top) (hi.trans hj.symm)

end GrowthFragmentationMartingales.T68R
