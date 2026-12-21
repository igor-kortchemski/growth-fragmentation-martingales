/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.LiveLayerClock
public import GrowthFragmentationMartingales.Proofs.T68.TurnBudget

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles K4InverseSampling
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

/-- At each live peeling time, the reciprocal-clock error is bounded by
the completed turn-length errors, the relative window error, the combined
duration of failed windows, and one unfinished turn. -/
theorem layerWatch_reciprocal_error_le {m : BMap} (hm : HasFiniteApproximants m)
    (pick : List (List m.Dart) → Option (List m.Dart)) (hpick : ∀ l c, pick l = some c → c ∈ l)
    {ℓ d coeff floor η t : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d) (hcoeff : 0 < coeff)
    (hf : 0 < floor) (hη : 0 ≤ η) (ht : 0 ≤ t) (good : ℕ → Prop) [DecidablePred good] :
    let a := ℓ * d
    let k := ⌊a*t⌋₊
    let r := layerWatchHeight m pick k
    let M := layerWatchStart m pick
    let P (i : ℕ) := (layerAlgorithm.distHalfPerim m pick i : ℝ)
    let L (i : ℕ) := (layerTurnDuration m pick i (M i) : ℝ)
    let V (s : ℝ) := P ⌊a*s⌋₊ / ℓ
    (∀ i ≤ k, floor ≤ P i / ℓ) →
    (∀ j < r, good j → ∀ i, M j ≤ i → i ≤ M (j+1) → |P i / P (M j) - 1| ≤ η) →
    IntervalIntegrable (fun s => 1 / V s) volume 0 t →
    |(r : ℝ) / d - coeff * (∫ s in (0:ℝ)..t, 1 / V s)| ≤
      (coeff / d) * (∑ j ∈ Finset.range r, |L j / P (M j) - 1 / coeff|) +
        coeff * ((η / floor) * t +
          (∑ j ∈ (Finset.range r).filter (fun j => ¬ good j), L j / (a * floor)) +
          L r / (a * floor)) := by
  dsimp only
  intro hfloor hwin hint
  let a := ℓ*d
  let k := ⌊a*t⌋₊
  let r := layerWatchHeight m pick k
  let M := layerWatchStart m pick
  let P (i : ℕ) := (layerAlgorithm.distHalfPerim m pick i : ℝ)
  let L (i : ℕ) := (layerTurnDuration m pick i (M i) : ℝ)
  let V (s : ℝ) := P ⌊a*s⌋₊ / ℓ
  let mesh (j : ℕ) := (M j : ℝ) / a
  let x (j : ℕ) := P (M j) / ℓ
  change (∀ i ≤ k, floor ≤ P i / ℓ) at hfloor
  change (∀ j < r, good j → ∀ i, M j ≤ i → i ≤ M (j+1) → |P i / P (M j) - 1| ≤ η) at hwin
  change IntervalIntegrable (fun s => 1 / V s) volume 0 t at hint
  change |(r : ℝ) / d - coeff * (∫ s in (0:ℝ)..t, 1 / V s)| ≤
    (coeff / d) * (∑ j ∈ Finset.range r, |L j / P (M j) - 1 / coeff|) +
      coeff * ((η / floor) * t +
        (∑ j ∈ (Finset.range r).filter (fun j => ¬ good j), L j / (a * floor)) +
        L r / (a * floor))
  have hk : (layerAlgorithm.distSeq m pick k).2 ≠ none := by
    intro hn
    have H := hf.trans_le (hfloor k le_rfl)
    simp [P,EdgePeelingAlgorithm.distHalfPerim,hn] at H
  have ha : 0 < a := mul_pos hℓ hd
  have hmM := layerWatchStart_monotone m pick
  have hmr := layerWatchHeight_live hm pick hpick hk
  change M r ≤ k ∧ k < M (r+1) at hmr
  have hmon : Monotone mesh := fun i j h =>
    div_le_div_of_nonneg_right (by exact_mod_cast hmM h) ha.le
  have h0 : mesh 0 = 0 := by simp [mesh,M,layerWatchStart]
  have hrt : mesh r ≤ t := (div_le_iff₀ ha).mpr ((by exact_mod_cast hmr.1 : (M r : ℝ) ≤ k).trans
    ((Nat.floor_le (mul_nonneg ha.le ht)).trans_eq (mul_comm a t)))
  have htend : t ≤ mesh (r+1) := by
    apply (le_div_iff₀ ha).mpr
    rw [mul_comm t]
    exact (Nat.lt_floor_add_one (a*t)).le.trans (by exact_mod_cast Nat.succ_le_of_lt hmr.2)
  have hsize (s : ℝ) (hs : s ∈ Ioc (0:ℝ) t) : floor ≤ V s :=
    hfloor _ (Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2 ha.le))
  have hx (j : ℕ) (hj : j < r) : floor ≤ x j := hfloor _ ((hmM hj.le).trans hmr.1)
  have hwin' (j : ℕ) (hj : j < r) (hg : good j) (s : ℝ) (hs : s ∈ Ioc (mesh j) (mesh (j+1))) :
      |V s / x j - 1| ≤ η := by
    have hlo : M j ≤ ⌊a*s⌋₊ := Nat.le_floor (by
      have H := (div_lt_iff₀ ha).mp hs.1
      rw [mul_comm] at H
      exact H.le)
    have hhi : ⌊a*s⌋₊ ≤ M (j+1) := Nat.floor_le_of_le (by
      have H := (le_div_iff₀ ha).mp hs.2
      rwa [mul_comm] at H)
    simpa only [V,x,div_div_div_cancel_right₀ hℓ.ne'] using hwin j hj hg _ hlo hhi
  have H := accumulated_turn_clock_error_of_window hmon h0 hrt hcoeff.le hf hη hint
    x good hsize hx hwin' (heightUnit := 1/d)
  have hstep (j : ℕ) : mesh (j+1) - mesh j = L j / a := by
    have he : M (j+1) = M j + layerTurnDuration m pick j (M j) := rfl
    simp only [mesh,he,Nat.cast_add,L]
    ring
  have hnorm (j : ℕ) : |1 / d - coeff * ((mesh (j+1) - mesh j) * (1 / x j))| =
      (coeff / d) * |L j / P (M j) - 1 / coeff| := by
    rw [hstep,abs_sub_comm (1 / d),← abs_of_pos (div_pos hcoeff hd),← abs_mul]
    congr 1
    dsimp only [x,a]
    by_cases h : P (M j) = 0
    · simp [h]
      field_simp
    · field_simp
  rw [show (r : ℝ) / d = (r : ℝ) * (1 / d) by ring]
  simp only [hnorm,← Finset.mul_sum] at H
  simp only [hstep,div_div] at H
  refine H.trans ?_
  gcongr
  · have hh : t - mesh r ≤ L r / a := by rw [← hstep]; exact sub_le_sub_right htend _
    exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring)

end GrowthFragmentationMartingales.T68
