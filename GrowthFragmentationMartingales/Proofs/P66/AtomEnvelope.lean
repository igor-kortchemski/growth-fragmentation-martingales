/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P66.LocalAtomBounds

@[expose] public section

open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P66

/-- Both extreme power laws are needed for a common bound for the three rules. -/
noncomputable def perimeterEnvelope (x : ℝ) : ℝ :=
  x ^ (1 / 2 : ℝ) + x ^ (-(1 / 2) : ℝ)

private theorem perimeterEnvelope_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ perimeterEnvelope x := by unfold perimeterEnvelope; positivity

private theorem perimeterWeight_pos {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) {j : ℕ} (hj : 0 < j) :
    0 < perimeterWeight rule q γ j := by
  cases rule with
  | infinite =>
    rw [perimeterWeight, P61.hUp_eq_two_mul_hDown]
    exact mul_pos (mul_pos zero_lt_two (by exact_mod_cast hj)) (N12.hDown_pos j)
  | pointed => exact N12.hDown_pos j
  | largest => exact tiltedPartition_pos hq j

private theorem splitFactor_bounds (rule : PerimeterRule) (m k : ℕ) :
    0 ≤ splitFactor rule m k ∧ splitFactor rule m k ≤ 1 := by
  cases rule <;> unfold splitFactor <;> split_ifs <;> norm_num

/-- Uniform weight bound, including the pointed absorption atom at perimeter zero. -/
theorem splitWeight_ratio_bound {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) :
    ∃ B : ℝ, 0 < B ∧ ∀ m k : ℕ, 2 ≤ m →
      splitFactor rule m k * (perimeterWeight rule q γ k / perimeterWeight rule q γ m) ≤
        B * perimeterEnvelope (((k : ℝ) + 1) / m) := by
  obtain ⟨b, hb, he⟩ := perimeterWeight_equivalent hq rule
  obtain ⟨D, hD, hratio⟩ := power_ratio_bound hb (fun _ => perimeterWeight_pos hq rule) he
  let R := (3 : ℝ) ^ (θ + 1)
  have hR : 0 < R := by dsimp [R]; positivity
  let S := hDown 0 / hDown 1
  have hS : 0 < S := div_pos (N12.hDown_pos 0) (N12.hDown_pos 1)
  let B := D * (2 + R + S)
  have hB : 0 < B := by dsimp [B]; positivity
  have hBD : D ≤ B := by
    exact le_mul_of_one_le_right hD.le (by linarith)
  have hBDS : D * S ≤ B := by
    exact mul_le_mul_of_nonneg_left (by linarith) hD.le
  have hBD₂ : D * 2 ≤ B := by
    exact mul_le_mul_of_nonneg_left (by linarith) hD.le
  have hBDR : D * R ≤ B := by
    exact mul_le_mul_of_nonneg_left (by linarith) hD.le
  refine ⟨B, hB, ?_⟩
  intro m k hm
  have hm' : 0 < m := by omega
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm'
  have hy : 0 < ((k : ℝ) + 1) / m := by positivity
  let y := ((k : ℝ) + 1) / m
  have hE := perimeterEnvelope_nonneg hy.le
  by_cases hk : k = 0
  · subst k
    cases rule with
    | infinite =>
      have hz : hUp 0 = 0 := by simp [P61.hUp_eq_two_mul_hDown]
      simpa only [splitFactor, perimeterWeight, hz, zero_div, mul_zero] using
        (mul_nonneg hB.le hE)
    | largest =>
      have hz : splitFactor .largest m 0 = 0 := by
        simp [splitFactor, show ¬m ≤ 0 by omega, show m ≠ 1 by omega]
      rw [hz, zero_mul]
      exact mul_nonneg hB.le hE
    | pointed =>
      have hr := hratio 1 m Nat.one_pos hm'
      simp only [perimeterWeight, perimeterWeightExponent, Nat.cast_one] at hr
      have heq : hDown 0 / hDown m = S * (hDown 1 / hDown m) := by
        dsimp only [S]
        field_simp [(N12.hDown_pos 1).ne']
      simp only [splitFactor, one_mul, perimeterWeight, Nat.cast_zero, zero_add]
      rw [heq]
      calc
        _ ≤ S * (D * (1 / (m : ℝ)) ^ (-(1 / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left hr hS.le
        _ ≤ B * perimeterEnvelope (1 / (m : ℝ)) := by
          rw [← mul_assoc, mul_comm S D]
          apply mul_le_mul _ _ (by positivity) hB.le
          · exact hBDS
          · exact le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _)
  · have hk' := Nat.pos_of_ne_zero hk
    have hkR : 0 < (k : ℝ) := by exact_mod_cast hk'
    have hkm := hratio k m hk' hm'
    have hx : 0 < (k : ℝ) / m := by positivity
    have hxy : (k : ℝ) / m ≤ y := by dsimp [y]; gcongr; linarith
    have hxhalf : y / 2 ≤ (k : ℝ) / m := by
      have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk'
      dsimp [y]
      apply (le_div_iff₀ hmR).mpr
      field_simp
      linarith
    have hr : 0 ≤ perimeterWeight rule q γ k / perimeterWeight rule q γ m :=
      div_nonneg (perimeterWeight_pos hq rule hk').le (perimeterWeight_pos hq rule hm').le
    have hs := splitFactor_bounds rule m k
    have hle := mul_le_of_le_one_left hr hs.2
    have hplus : y ^ (1 / 2 : ℝ) ≤ perimeterEnvelope y :=
      le_add_of_nonneg_right (Real.rpow_nonneg hy.le _)
    have hminus : y ^ (-(1 / 2) : ℝ) ≤ perimeterEnvelope y :=
      le_add_of_nonneg_left (Real.rpow_nonneg hy.le _)
    cases rule with
    | infinite =>
      have hp := Real.rpow_le_rpow hx.le hxy (by norm_num : (0 : ℝ) ≤ 1 / 2)
      exact hle.trans (hkm.trans (mul_le_mul hBD (hp.trans hplus) (by positivity) hB.le))
    | pointed =>
      have hp := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < y / 2) hxhalf
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      rw [Real.div_rpow hy.le (by norm_num)] at hp
      have htwo : 1 / (2 : ℝ) ^ (-(1 / 2) : ℝ) ≤ 2 := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div, inv_inv]
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1)
      have hp' : ((k : ℝ) / m) ^ (-(1 / 2) : ℝ) ≤ 2 * perimeterEnvelope y := by
        apply hp.trans
        rw [div_eq_mul_inv, mul_comm, ← one_div]
        exact mul_le_mul htwo hminus (by positivity) (by norm_num)
      calc
        _ ≤ D * (2 * perimeterEnvelope y) := hle.trans (hkm.trans (mul_le_mul_of_nonneg_left hp' hD.le))
        _ ≤ B * perimeterEnvelope y := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ hE
          exact hBD₂
    | largest =>
      by_cases hcut : m ≤ 2 * k + 1
      · have hsmall : (1 / 3 : ℝ) ≤ (k : ℝ) / m := by
          apply (le_div_iff₀ hmR).mpr
          have hh : m ≤ 3 * k := by omega
          have hh' : (m : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hh
          linarith
        have hR' : ((k : ℝ) / m) ^ (-θ - 1) ≤ R := by
          have hp := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 3) hsmall
            (by linarith [hq.2.2.2.1] : -θ - 1 ≤ 0)
          convert hp using 1
          dsimp [R]
          rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3),
            show -θ - 1 = -(θ + 1) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), inv_inv]
        have hE₁ : 1 ≤ perimeterEnvelope y := by
          rcases le_total 1 y with h | h
          · have hp := Real.rpow_le_rpow zero_le_one h (by norm_num : 0 ≤ (1 / 2 : ℝ))
            rw [Real.one_rpow] at hp
            exact hp.trans hplus
          · have hp := Real.rpow_le_rpow_of_nonpos hy h (by norm_num : -(1 / 2 : ℝ) ≤ 0)
            rw [Real.one_rpow] at hp
            exact hp.trans hminus
        calc
          _ ≤ D * R := hle.trans (hkm.trans (mul_le_mul_of_nonneg_left hR' hD.le))
          _ ≤ B * perimeterEnvelope y := by
            rw [← mul_one (D * R)]
            apply mul_le_mul _ hE₁ zero_le_one hB.le
            exact hBDR
      · have hz : splitFactor .largest m k = 0 := by
          simp [splitFactor, show ¬m ≤ 2 * k by omega, show m ≠ 2 * k + 1 by omega]
        rw [hz, zero_mul]
        exact mul_nonneg hB.le hE

/-- The rescaled mass is bounded by the walk power law times a common
envelope in the arrival ratio. -/
theorem perimeterAtom_scaled_bound {q : ℕ → ℝ≥0} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) (rule : PerimeterRule) :
    ∃ C : ℝ, 0 < C ∧ ∀ m k : ℕ, 2 ≤ m → k ≠ m →
      (m : ℝ) ^ (θ + 1) * (perimeterAtom rule q γ m k).toReal ≤
        C * |(k : ℝ) / m - 1| ^ (-θ - 1) * perimeterEnvelope (((k : ℝ) + 1) / m) := by
  obtain ⟨B, hB, hw⟩ := splitWeight_ratio_bound hq rule
  obtain ⟨D, hD, hstep⟩ := stepLaw_abs_bound hq
  refine ⟨D * B, by positivity, ?_⟩
  intro m k hm hkm
  have hm' : 0 < m := by omega
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm'
  let d := (((k : ℤ) - m).natAbs : ℝ)
  let y := ((k : ℝ) + 1) / m
  let W := splitFactor rule m k * (perimeterWeight rule q γ k / perimeterWeight rule q γ m)
  have hW : 0 ≤ W := by
    refine mul_nonneg (splitFactor_bounds rule m k).1 (div_nonneg ?_ (perimeterWeight_pos hq rule hm').le)
    by_cases hk : k = 0
    · subst k
      cases rule with
      | infinite => simp [perimeterWeight, P61.hUp_eq_two_mul_hDown]
      | pointed => exact (N12.hDown_pos 0).le
      | largest => exact (tiltedPartition_pos hq 0).le
    · exact (perimeterWeight_pos hq rule (Nat.pos_of_ne_zero hk)).le
  have hd : d / m = |(k : ℝ) / m - 1| := by
    have he : |(k : ℝ) - (m : ℝ)| = d := by
      dsimp only [d]
      have hh : |((k : ℤ) - m)| = ((((k : ℤ) - m).natAbs : ℕ) : ℤ) :=
        Int.abs_eq_natAbs _
      simpa only [Int.cast_abs, Int.cast_sub, Int.cast_natCast] using
        congrArg (fun z : ℤ => (z : ℝ)) hh
    rw [← he, ← abs_of_pos hmR, ← abs_div, sub_div, abs_of_pos hmR, div_self hmR.ne']
  rw [toReal_perimeterAtom hq rule hm']
  calc
    _ = (m : ℝ) ^ (θ + 1) * (stepLaw q γ ((k : ℤ) - m) * W) := by dsimp only [W]; ring
    _ ≤ (m : ℝ) ^ (θ + 1) * ((D * d ^ (-θ - 1)) * (B * perimeterEnvelope y)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul (hstep _ (by omega)) (hw m k hm)
        hW (by positivity)) (by positivity)
    _ = _ := by
      rw [← hd, Real.div_rpow (by dsimp [d]; positivity) hmR.le,
        show -θ - 1 = -(θ + 1) by ring, Real.rpow_neg hmR.le, div_inv_eq_mul]
      ring

end GrowthFragmentationMartingales.P66
