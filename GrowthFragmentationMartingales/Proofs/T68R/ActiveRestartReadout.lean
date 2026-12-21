/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.RetainedCellRestart
public import GrowthFragmentationMartingales.Proofs.T42.TiltedSubtreeHistory
public import GrowthFragmentationMartingales.Proofs.T42.SwitchTreeLaw
public import GrowthFragmentationMartingales.Proofs.S42.SystemScaling

public section

open Set PlanarMapsGrowthFragmentations
open BGW.Skorokhod (DLoc)
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68R

open N6 N21

theorem birthTime_assembleDrivers_congr
    {α x : ℝ} (R : KilledDriver) {D D' : ℕ → DrivingArray}
    (h : ∀ j, negJumpTime (motherPath α x R) j ≠ ⊤ → D j = D' j) (u : Ulam) :
    birthTime α x (fun v => (assembleDrivers R D v).1.1) (fun v => (assembleDrivers R D v).2) u =
      birthTime α x (fun v => (assembleDrivers R D' v).1.1) (fun v => (assembleDrivers R D' v).2) u := by
  by_cases hu : u = []
  · subst u
    rfl
  · rw [← List.dropLast_append_getLast hu, birthTime_subtree, birthTime_subtree]
    simp only [assembleDrivers_append, initialSize, cell, assembleDrivers_nil, birthTime, zero_add]
    change negJumpTime (motherPath α x R) (u.getLast hu) + _ = negJumpTime (motherPath α x R) (u.getLast hu) + _
    by_cases hj : negJumpTime (motherPath α x R) (u.getLast hu) = ⊤
    · simp [hj]
    · rw [h _ hj]

theorem cell_assembleDrivers_congr_of_birthTime_ne_top
    {α x : ℝ} (R : KilledDriver) {D D' : ℕ → DrivingArray}
    (h : ∀ j, negJumpTime (motherPath α x R) j ≠ ⊤ → D j = D' j) (u : Ulam)
    (hu : birthTime α x (fun v => (assembleDrivers R D v).1.1) (fun v => (assembleDrivers R D v).2) u ≠ ⊤) :
    cell α x (fun v => (assembleDrivers R D v).1.1) (fun v => (assembleDrivers R D v).2) u =
      cell α x (fun v => (assembleDrivers R D' v).1.1) (fun v => (assembleDrivers R D' v).2) u := by
  by_cases hn : u = []
  · subst u
    rfl
  · rw [← List.dropLast_append_getLast hn] at hu ⊢
    rw [birthTime_subtree, ENNReal.add_ne_top] at hu
    have H : negJumpTime (motherPath α x R) (u.getLast hn) ≠ ⊤ := by
      simpa only [birthTime, cell, assembleDrivers_nil, zero_add, motherPath] using hu.1
    rw [cell_assembleDrivers_daughter, cell_assembleDrivers_daughter, h _ H]

private theorem cell_zero_mass (α : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (u : Ulam) :
    cell α 0 y ζ u = 0 := by
  induction u with
  | nil =>
    funext t
    change cellProcess α 0 (y []) (ζ []) t = 0
    simp [cellProcess]
  | cons j u ih =>
    funext t
    change cellProcess α (negJumpSize (cell α 0 y ζ u) j) (y (j :: u)) (ζ (j :: u)) t = 0
    have hz : negJumpSize (0 : Path) j = 0 := N20.negJumpSize_eq_zero_of_unranked (by
      rintro ⟨s, hs⟩
      have hh := hs.1
      simp only [negJump, Pi.zero_apply, lt_irrefl, false_and, ite_false] at hh)
    rw [ih, hz]
    simp [cellProcess]

/-- At every age, including ages of dormant rows, the physical cell
paths depend only on the active first-generation rows. -/
theorem cell_assembleDrivers_congr
    {α x : ℝ} (R : KilledDriver) {D D' : ℕ → DrivingArray}
    (h : ∀ j, negJumpTime (motherPath α x R) j ≠ ⊤ → D j = D' j) (u : Ulam) :
    cell α x (fun v => (assembleDrivers R D v).1.1) (fun v => (assembleDrivers R D v).2) u =
      cell α x (fun v => (assembleDrivers R D' v).1.1) (fun v => (assembleDrivers R D' v).2) u := by
  by_cases hn : u = []
  · subst u
    rfl
  · rw [← List.dropLast_append_getLast hn, cell_assembleDrivers_daughter, cell_assembleDrivers_daughter]
    let j := u.getLast hn
    by_cases hj : negJumpTime (motherPath α x R) j = ⊤
    · have hzero : negJumpSize (motherPath α x R) j = 0 :=
        N20.negJumpSize_eq_zero_of_unranked (fun h => negJumpTime_ne_top_iff.mpr h hj)
      rw [hzero, cell_zero_mass, cell_zero_mass]
    · rw [h j hj]

/-- Dormant first-generation rows have no effect on any finite-age
cell path. The observation includes all descendants of every live row. -/
theorem cellAt_assembleDrivers_congr
    {α x : ℝ} (R : KilledDriver) {D D' : ℕ → DrivingArray}
    (h : ∀ j, negJumpTime (motherPath α x R) j ≠ ⊤ → D j = D' j) (u : Ulam) :
    cellAt α x (fun v => (assembleDrivers R D v).1.1) (fun v => (assembleDrivers R D v).2) u =
      cellAt α x (fun v => (assembleDrivers R D' v).1.1) (fun v => (assembleDrivers R D' v).2) u := by
  funext t
  unfold cellAt
  have he := birthTime_assembleDrivers_congr R h u
  rw [← he]
  split
  · rename_i ht
    rw [cell_assembleDrivers_congr_of_birthTime_ne_top R h u (ne_top_of_le_ne_top ENNReal.coe_ne_top ht)]
  · rfl

/-- On each finite birth, the ancestral survival checks use only
active restart rows. -/
theorem cellRetainedAtAge_assembleDrivers_congr
    {α x b : ℝ} (R : KilledDriver) {D D' : ℕ → DrivingArray}
    (h : ∀ j, negJumpTime (motherPath α x R) j ≠ ⊤ → D j = D' j) (u : Ulam) (s : ℝ≥0)
    (hu : birthTime α x (fun v => (assembleDrivers R D v).1.1) (fun v => (assembleDrivers R D v).2) u ≠ ⊤) :
    cellRetainedAtAge α x (fun v => (assembleDrivers R D v).1.1) (fun v => (assembleDrivers R D v).2) b u s ↔
      cellRetainedAtAge α x (fun v => (assembleDrivers R D' v).1.1) (fun v => (assembleDrivers R D' v).2) b u s := by
  induction u generalizing s with
  | nil => rfl
  | cons j u ih =>
    have H : (birthTime α x (fun v => (assembleDrivers R D v).1.1)
        (fun v => (assembleDrivers R D v).2) u) ≠ ⊤ := (ENNReal.add_ne_top.mp hu).1
    simp only [cellRetainedAtAge, cell_assembleDrivers_congr_of_birthTime_ne_top R h (j :: u) hu,
      ← cell_assembleDrivers_congr_of_birthTime_ne_top R h u H, ih _ H]

/-- The entire binary readout is determined by the active mother
rows. This holds pointwise and does not require the array to have
its usual probability law. -/
theorem cellBinaryReadout_assembleDrivers_congr
    {α x b : ℝ} (R : KilledDriver) {D D' : ℕ → DrivingArray}
    (h : ∀ j, negJumpTime (motherPath α x R) j ≠ ⊤ → D j = D' j) (t : ℝ≥0) :
    cellBinaryReadout α x b (fun v => (assembleDrivers R D v).1.1) (fun v => (assembleDrivers R D v).2) t =
      cellBinaryReadout α x b (fun v => (assembleDrivers R D' v).1.1) (fun v => (assembleDrivers R D' v).2) t := by
  let y (v : Ulam) := (assembleDrivers R D v).1.1
  let z (v : Ulam) := (assembleDrivers R D v).2
  let y' (v : Ulam) := (assembleDrivers R D' v).1.1
  let z' (v : Ulam) := (assembleDrivers R D' v).2
  have he (u : Ulam) : birthTime α x y z u = birthTime α x y' z' u := birthTime_assembleDrivers_congr R h u
  have hset : retainedBirths α x b y z t = retainedBirths α x b y' z' t := by
    ext u
    change (u ≠ [] ∧ birthTime α x y z u ≤ ↑t ∧ cellRetainedAtAge α x y z b u 0) ↔
      (u ≠ [] ∧ birthTime α x y' z' u ≤ ↑t ∧ cellRetainedAtAge α x y' z' b u 0)
    rw [← he]
    exact and_congr_right fun _ => and_congr_right fun ht =>
      cellRetainedAtAge_assembleDrivers_congr R h u 0 (ne_top_of_le_ne_top ENNReal.coe_ne_top ht)
  have hword : retainedBirthHistory α x b y z t = retainedBirthHistory α x b y' z' t := by
    by_cases hf : (retainedBirths α x b y z t).Finite
    · have hf' := hset ▸ hf
      exact eq_retainedBirthHistory_of_spec hf' _
        (retainedBirthHistory_nodup ..)
        ((retainedBirthHistory_pairwise ..).imp fun {u v} huv => by
          simpa only [birthKey, ← he u, ← he v] using huv)
        (fun u => (mem_retainedBirthHistory hf u).trans (hset ▸ Iff.rfl))
    · have hf' : ¬ (retainedBirths α x b y' z' t).Finite := hset ▸ hf
      rw [retainedBirthHistory_eq_nil_of_not_finite hf, retainedBirthHistory_eq_nil_of_not_finite hf']
  have hb : bornLabels α x b y z t = bornLabels α x b y' z' t := by
    simp only [bornLabels, hword]
  have ha (u : Ulam) : cellBirthAddress α x b y z t u = cellBirthAddress α x b y' z' t u := by
    simp only [cellBirthAddress, hword]
  have hc (u : Ulam) : retainedCellAt α x b y z t u = retainedCellAt α x b y' z' t u := by
    have H : cellAt α x y z u t = cellAt α x y' z' u t :=
      congrFun (cellAt_assembleDrivers_congr R h u) t
    unfold retainedCellAt
    rw [← he, ← H]
    by_cases hl : birthTime α x y z u = ⊤
    · have hzero : cellAt α x y z u t = 0 := by
        rw [cellAt, hl, ite_eq_right ENNReal.coe_lt_top.not_ge]
      simp only [hzero, ite_self]
    · have hr := cellRetainedAtAge_assembleDrivers_congr (b := b) R h u
        (t - (birthTime α x y z u).toNNReal) hl
      rw [hr]
  funext a
  change cellBinaryReadout α x b y z t a = cellBinaryReadout α x b y' z' t a
  by_cases ho : ∃ u : bornLabels α x b y z t, cellBirthAddress α x b y z t u.val = a
  · obtain ⟨u, hu⟩ := ho
    let u' : bornLabels α x b y' z' t := ⟨u.val, hb ▸ u.property⟩
    rw [← hu, cellBinaryReadout_at_address, ha, cellBinaryReadout_at_address α x b y' z' t u']
    exact hc u
  · have ho' : ¬ ∃ u : bornLabels α x b y' z' t, cellBirthAddress α x b y' z' t u.val = a := by
      rintro ⟨u, hu⟩
      exact ho ⟨⟨u.val, hb.symm ▸ u.property⟩, (ha u).trans hu⟩
    simp only [cellBinaryReadout, dite_eq_right ho, dite_eq_right ho']

/-- The active late slots depend on the driver and its lifetime.
Changing the positive restart mass rescales their birth dates. -/
theorem motherPath_negJumpTime_ne_top_iff_unit
    {α z : ℝ} (hz : 0 < z) (R : KilledDriver) (j : ℕ) :
    negJumpTime (motherPath α z R) j ≠ ⊤ ↔ negJumpTime (motherPath α 1 R) j ≠ ⊤ := by
  have he : motherPath α z R = fun r => z * motherPath α 1 R ((z ^ α).toNNReal * r) := by
    funext r
    simpa only [motherPath, mul_one] using N28.cellProcess_scale α hz 1 R.1.1 R.2 r
  have H := (N28.negJumpTime_scale (motherPath α 1 R) hz (N28.scale_pos α hz) j).1
  rw [← he] at H
  rw [← H]
  exact ⟨fun h => ENNReal.mul_ne_top ENNReal.coe_ne_top h, fun h htop =>
    h (htop ▸ ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (N28.scale_pos α hz).ne'))⟩

/-- A unit-mass candidate observation of the mother depends only on
the actual late slots of the switch even when the mother's restart
mass differs from one. -/
theorem unitRestartObservation_switchTrees_mother_congr
    {α x : ℝ} (hx : 0 < x) (H : ℝ≥0 × DLoc) (R : KilledDriver)
    {D D' : SwitchSlot → DrivingArray}
    (h : ∀ k, switchActive (switchAge α x H) (switchPrefix α hx H).1
      (motherPath α (switchMass x H) R) k → D k = D' k)
    {E : Type*} (F : DrivingArray → E)
    (hF : ∀ A A' : DrivingArray,
      (∀ u, birthTime α 1 (fun v => (A v).1.1) (fun v => (A v).2) u =
        birthTime α 1 (fun v => (A' v).1.1) (fun v => (A' v).2) u) →
      (∀ u, cellAt α 1 (fun v => (A v).1.1) (fun v => (A v).2) u =
        cellAt α 1 (fun v => (A' v).1.1) (fun v => (A' v).2) u) →
      (∀ u, birthTime α 1 (fun v => (A v).1.1) (fun v => (A v).2) u ≠ ⊤ →
        cell α 1 (fun v => (A v).1.1) (fun v => (A v).2) u =
          cell α 1 (fun v => (A' v).1.1) (fun v => (A' v).2) u) →
      F A = F A') :
    F (switchTrees R D).1 = F (switchTrees R D').1 := by
  have hm : 0 < switchMass x H := mul_pos hx (Real.exp_pos _)
  have he (j : ℕ) (hj : negJumpTime (motherPath α 1 R) j ≠ ⊤) : D (.late j) = D' (.late j) :=
    h (.late j) ((motherPath_negJumpTime_ne_top_iff_unit hm R j).mpr hj)
  exact hF _ _ (birthTime_assembleDrivers_congr R he) (cellAt_assembleDrivers_congr R he)
    (cell_assembleDrivers_congr_of_birthTime_ne_top R he)

end GrowthFragmentationMartingales.T68R
