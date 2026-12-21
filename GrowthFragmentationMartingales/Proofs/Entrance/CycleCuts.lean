/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.CycleLaw
public import GrowthFragmentationMartingales.Proofs.Entrance.PassageLayer

public section

open Filter
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

/-- The absolute driver times obtained by successive relative triggers. -/
@[expose] noncomputable def driverCycleCut (f : DLoc) (a : ℕ → ℝ) : ℕ → ℝ≥0
  | 0 => 0
  | n + 1 =>
      let T := driverCycleCut f a n
      T + (upperPassage (a n) (DLoc.shift T f).1).toNNReal

/-- Each cut is itself first passage of the absolute level obtained by adding
the relative trigger to the height at the previous cut. -/
theorem coe_driverCycleCut_succ (f : DLoc) (a : ℕ → ℝ) (hf₀ : f.1 0 = 0)
    (hf : Tendsto f.1 atTop atTop) (ha : ∀ i, 0 ≤ a i) (n : ℕ) :
    (driverCycleCut f a (n + 1) : ℝ≥0∞) =
      upperPassage (f.1 (driverCycleCut f a n) + a n) f.1 := by
  induction n with
  | zero =>
      have hz : (DLoc.shift 0 f).1 = f.1 := by
        funext t
        change f.1 (0 + t) - f.1 0 = f.1 t
        simp [hf₀]
      change ((0 + (upperPassage (a 0) (DLoc.shift 0 f).1).toNNReal : ℝ≥0) : ℝ≥0∞) =
        upperPassage (f.1 0 + a 0) f.1
      rw [hz, hf₀, zero_add, zero_add]
      exact ENNReal.coe_toNNReal (upperPassage_lt_top hf).ne
  | succ n ih =>
      let T := driverCycleCut f a (n + 1)
      let b := f.1 (driverCycleCut f a n) + a n
      have hfin : upperPassage b f.1 < ⊤ := upperPassage_lt_top hf
      have he : (upperPassage b f.1).toNNReal = T := by
        rw [← ih, ENNReal.toNNReal_coe]
      have hle : f.1 (upperPassage b f.1).toNNReal ≤ f.1 T + a (n + 1) := by
        rw [he]
        exact le_add_of_nonneg_right (ha _)
      have hp := upperPassage_eq_add_future f.2 hfin hle
      simp only [he, add_sub_cancel_left] at hp
      have hshift : (DLoc.shift T f).1 =
          PlanarMapsGrowthFragmentations.TailAtomless.futurePath f.1 T := by
        funext t
        rfl
      have hne : upperPassage (a (n + 1)) (DLoc.shift T f).1 ≠ ⊤ := by
        intro htop
        rw [hshift] at htop
        rw [htop, add_top] at hp
        exact (upperPassage_lt_top hf).ne hp
      rw [driverCycleCut, ENNReal.coe_add, ENNReal.coe_toNNReal hne, hshift]
      exact hp.symm

/-- A retained cycle beginning at height at most the reference level begins
before passage of that level. -/
theorem coe_driverCycleCut_le_upperPassage (f : DLoc) (a : ℕ → ℝ)
    (hf₀ : f.1 0 = 0) (hf : Tendsto f.1 atTop atTop) (ha : ∀ i, 0 ≤ a i)
    (n : ℕ) {b : ℝ} (hb : f.1 (driverCycleCut f a n) ≤ b) :
    (driverCycleCut f a n : ℝ≥0∞) ≤ upperPassage b f.1 := by
  cases n with
  | zero => simp [driverCycleCut]
  | succ n =>
      rw [coe_driverCycleCut_succ f a hf₀ hf ha]
      apply upperPassage_mono
      refine le_trans ?_ hb
      have hfin : upperPassage (f.1 (driverCycleCut f a n) + a n) f.1 < ⊤ :=
        upperPassage_lt_top hf
      simpa only [← coe_driverCycleCut_succ f a hf₀ hf ha n, ENNReal.toNNReal_coe] using
        level_le_at_upperPassage f.2 hfin


/-- Cutting off the first cycle leaves the same subsequent cuts as running
the remaining triggers on the translated residual driver. -/
theorem driverCycleCut_succ_eq_restart (f : DLoc) (a : ℕ → ℝ) (n : ℕ) :
    let T := driverCycleCut f a 1
    driverCycleCut f a (n + 1) = T + driverCycleCut (DLoc.shift T f) (fun i => a (i + 1)) n := by
  dsimp only
  induction n with
  | zero =>
      rw [show driverCycleCut (DLoc.shift (driverCycleCut f a 1) f)
        (fun i => a (i + 1)) 0 = 0 from rfl, add_zero]
  | succ n ih =>
      rw [driverCycleCut, ih]
      rw [show driverCycleCut (DLoc.shift (driverCycleCut f a 1) f)
        (fun i => a (i + 1)) (n + 1) = _ from driverCycleCut.eq_2 _ _ _]
      rw [← DLoc.shift_shift, add_assoc]

end GrowthFragmentationMartingales.N17
