/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P46.Contraction
public import GrowthFragmentationMartingales.Proofs.P46.IndependentMoments
public import GrowthFragmentationMartingales.Proofs.P41.BirthMass
public import GrowthFragmentationMartingales.Proofs.L23.DaughterMoment

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N20

open N5 N6

/-- Even when a jump has no finite rank, the ranked daughters are bounded by the sum of
all the jump weights. -/
theorem tsum_daughterBirthWeight_le (α x q : ℝ) (d : KilledDriver) :
    (∑' j, daughterBirthWeight α q x d j) ≤
      birthWeight q x * driverJumpPowerSum q d.1.1 d.2 ⊤ := by
  classical
  by_cases hx : 0 < x
  · let X := motherPath α x d
    let S : Set ℕ := {j | ∃ t, IsRankedNegJump X j t}
    let t (j : S) : ℝ≥0 := j.2.choose
    have ht (j : S) : IsRankedNegJump X j (t j) := j.2.choose_spec
    have hinj : Function.Injective t := by
      intro i j hij
      apply Subtype.ext
      have he := (negJumpTime_of_rank (ht i)).trans
        ((congrArg (fun s : ℝ≥0 => (s : ℝ≥0∞)) hij).trans (negJumpTime_of_rank (ht j)).symm)
      exact rank_eq_of_time_eq (by rw [negJumpTime_of_rank (ht i)]; exact ENNReal.coe_ne_top) he
    let W (s : ℝ≥0) : ℝ≥0∞ := if 0 < s ∧ (s : ℝ≥0∞) ≤ ⊤ ∧ 0 < negJump X s then
      ENNReal.ofReal (negJump X s ^ q) else 0
    have hW (j : S) : daughterBirthWeight α q x d j = W (t j) := by
      have hp := (ht j).1
      have hpos : 0 < t j := by
        by_contra hn
        have hz : t j = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hn)
        simp [hz, negJump_zero] at hp
      change birthWeight q (negJumpSize X j) = W (t j)
      rw [negJumpSize_of_rank (ht j)]
      simp [W, hpos, hp, birthWeight]
    calc
      _ = ∑' j : S, daughterBirthWeight α q x d j := by
        symm
        refine (tsum_subtype S (daughterBirthWeight α q x d)).trans ?_
        apply tsum_congr
        intro j
        by_cases hj : j ∈ S
        · simp [hj]
        · have hz := negJumpSize_eq_zero_of_unranked (f := X) (j := j) hj
          change S.indicator (daughterBirthWeight α q x d) j = birthWeight q (negJumpSize X j)
          simp [hj, hz, birthWeight]
      _ = ∑' j : S, W (t j) := tsum_congr hW
      _ ≤ jumpPowerSum X q ⊤ := ENNReal.tsum_comp_le_tsum_of_injective hinj W
      _ = _ := by
        change jumpPowerSum (cellProcess α x d.1.1 d.2) q ⊤ = _
        rw [jumpPowerSum_top_eq_driver d.1.2 hx]
        simp [birthWeight, hx]
  · have hz (j : ℕ) : daughterBirthWeight α q x d j = 0 := by
      change birthWeight q (negJumpSize (motherPath α x d) j) = 0
      simp [negJumpSize_motherPath_dead_start hx, birthWeight]
    simp [hz, birthWeight, hx]

private theorem birthWeight_rpow (q x : ℝ) {p : ℝ} (hp : 0 < p) :
    birthWeight q x ^ p = birthWeight (q * p) x := by
  by_cases hx : 0 < x
  · simp only [birthWeight, hx, ite_true]
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hx q), Real.rpow_mul hx.le]
  · simp [birthWeight, hx, ENNReal.zero_rpow_of_pos hp]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The subunit mean for the higher power bounds, uniformly in generation, the
moments of the lower-root birth sums. -/
theorem generationBirthMass_uniform_moment (h : IsCellDriving c ξ ζ μ)
    {q wp : ℝ} (had : c.IsAdmissible wp) (hlo : c.IsLowerRoot q wp) (α : ℝ) :
    ∃ p : ℝ, 1 < p ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (x : ℝ) (n : ℕ),
      (∫⁻ D, generationBirthMass α x q D n ^ p ∂μ.map (drivingArray h)) ≤
        C * birthWeight (q * p) x := by
  classical
  let := (h.isDriver []).isProbabilityMeasure
  let q' := q + min ((wp - q) / 2) (q / 2)
  have hq' : q < q' := lt_add_of_pos_right _ (lt_min (by linarith [hlo.2.1]) (by linarith [hlo.1]))
  have hq'p : q' < wp := by
    have he := min_le_left ((wp - q) / 2) (q / 2)
    dsimp [q']; linarith [hlo.2.1]
  let p := q' / q
  have hp : 1 < p := (lt_div_iff₀ hlo.1).mpr (by simpa using hq')
  have hp' : p ≤ 2 := by
    apply (div_le_iff₀ hlo.1).mpr
    have he := min_le_right ((wp - q) / 2) (q / 2)
    dsimp [q']; linarith [hlo.1]
  have hpwp : p ≤ wp / q := div_le_div_of_nonneg_right hq'p.le hlo.1.le
  have hr : q * p = q' := by dsimp [p]; field_simp [hlo.1.ne']
  have hp0 : 0 < p := zero_lt_one.trans hp
  let V (r : ℝ) (d : KilledDriver) := driverJumpPowerSum r d.1.1 d.2 ⊤
  have hV (r : ℝ) : Measurable (V r) := (measurable_driverJumpPowerSum r ⊤).comp measurable_swap
  let ν := μ.map (drivingArray h)
  let Q := μ.map (fun w => drivingArray h w [])
  let N := Measure.infinitePi fun _ : ℕ => ν
  let ρ := ∫⁻ d, V (q * p) d ∂Q
  let K := ∫⁻ d, V q d ^ p ∂Q
  have hD := measurable_drivingArray h
  have hd : Measurable (fun w => drivingArray h w []) := hD.eval (a := [])
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  have hρ : ρ < 1 := by
    dsimp only [ρ]
    rw [hr, lintegral_map (hV q') hd]
    exact lintegral_reproduction_lt_one (h.isDriver []) had hlo hq' hq'p
  have hK : K ≠ ⊤ := by
    dsimp only [K]
    rw [lintegral_map ((hV q).pow_const p) hd]
    have hb := N19.lintegral_driverJumpPowerSum_critical_lt_top (h.isDriver []) hlo had
    refine ((lintegral_mono (g := fun w => 1 + V q (drivingArray h w []) ^ (wp / q)) fun w => ?_).trans_lt ?_).ne
    · by_cases hw : 1 ≤ V q (drivingArray h w [])
      · exact (ENNReal.rpow_le_rpow_of_exponent_le hw hpwp).trans le_add_self
      · exact (ENNReal.rpow_le_one (not_le.mp hw).le hp0.le).trans le_self_add
    · rw [lintegral_add_left measurable_const]
      have hb' : (∫⁻ w, V q (drivingArray h w []) ^ (wp / q) ∂μ) < ⊤ := hb
      simpa only [lintegral_const, measure_univ, mul_one] using
        ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hb'⟩
  have hρ' : ρ ≠ ⊤ := (hρ.trans ENNReal.one_lt_top).ne
  have htρ : ρ.toReal < 1 := by simpa using (ENNReal.toReal_lt_toReal hρ' ENNReal.one_ne_top).mpr hρ
  let C := ENNReal.ofReal ((K.toReal + 1) / (1 - ρ.toReal))
  have hC0 : 0 ≤ (K.toReal + 1) / (1 - ρ.toReal) := by positivity
  have hC1 : 1 ≤ C := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ (sub_pos.mpr htρ)]
    linarith [ENNReal.toReal_nonneg (a := ρ), ENNReal.toReal_nonneg (a := K)]
  have hCK : C * ρ + K ≤ C := by
    rw [← ENNReal.ofReal_toReal hρ', ← ENNReal.ofReal_toReal hK, show C = _ from rfl, ← ENNReal.ofReal_mul hC0,
      ← ENNReal.ofReal_add (mul_nonneg hC0 ENNReal.toReal_nonneg) ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    have hh : ((K.toReal + 1) / (1 - ρ.toReal)) * (1 - ρ.toReal) = K.toReal + 1 :=
      div_mul_cancel₀ _ (sub_pos.mpr htρ).ne'
    linarith only [hh]
  refine ⟨p, hp, C, ENNReal.ofReal_ne_top, ?_⟩
  have hroot : c.IsRoot q := ⟨hlo.1.le, hlo.2.2.1⟩
  have hW : Measurable (fun w => (drivingArray h w [], fun j u => drivingArray h w (u ++ [j]))) :=
    hd.prodMk (Measurable.of_eval fun j => Measurable.of_eval fun u => hD.eval (a := u ++ [j]))
  intro x n
  induction n generalizing x with
  | zero =>
    simp only [generationBirthMass_zero, lintegral_const, measure_univ, mul_one, birthWeight_rpow q x hp0]
    exact le_mul_of_one_le_left' hC1
  | succ n ih =>
    let z (d : KilledDriver) (j : ℕ) := negJumpSize (motherPath α x d) j
    let Y (d : KilledDriver) (j : ℕ) (D : DrivingArray) := generationBirthMass α (z d j) q D n
    have hz (j : ℕ) : Measurable (fun d => z d j) :=
      (measurable_ranked_cellProcess measurable_const measurable_fst measurable_snd α j).2
    have hY (d : KilledDriver) (j : ℕ) : Measurable (Y d j) :=
      measurable_generationBirthMass measurable_const measurable_id α q n
    let L (a : KilledDriver × (ℕ → DrivingArray)) := (∑' j, Y a.1 j (a.2 j)) ^ p
    have hL : Measurable L := (Measurable.tsum fun j =>
      measurable_generationBirthMass ((hz j).comp measurable_fst)
        ((measurable_pi_apply j).comp measurable_snd) α q n).pow_const p
    let M (D : DrivingArray) := generationBirthMass α x q D (n + 1) ^ p
    have hM : Measurable M := (measurable_generationBirthMass measurable_const measurable_id α q _).pow_const p
    have hpoint (d : KilledDriver) :
        (∫⁻ D, L (d, D) ∂N) ≤
          C * (birthWeight (q * p) x * V (q * p) d) +
            birthWeight (q * p) x * V q d ^ p := by
      refine (lintegral_rpow_independent_rows_le ν hp hp' (Y d) (hY d)).trans ?_
      have hm (j : ℕ) : (∫⁻ D, Y d j D ∂ν) = birthWeight q (z d j) :=
        lintegral_generationBirthMass h hroot had.1 α (z d j) n
      simp_rw [hm]
      apply add_le_add
      · calc
          _ ≤ ∑' j, C * birthWeight (q * p) (z d j) := ENNReal.tsum_le_tsum fun j => ih (z d j)
          _ ≤ _ := by
            rw [ENNReal.tsum_mul_left]
            exact mul_le_mul' le_rfl (tsum_daughterBirthWeight_le α x (q * p) d)
      · calc
          _ ≤ (birthWeight q x * V q d) ^ p := ENNReal.rpow_le_rpow (tsum_daughterBirthWeight_le α x q d) hp0.le
          _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, birthWeight_rpow q x hp0]
    change (∫⁻ D, M D ∂ν) ≤ _
    calc
      _ = ∫⁻ a, L a ∂Q.prod N := by
        rw [lintegral_map hM hD, ← map_root_daughterArrays h, lintegral_map hL hW]
        apply lintegral_congr
        intro w
        exact congrArg (· ^ p) (generationBirthMass_succ α x q (drivingArray h w) n)
      _ ≤ ∫⁻ d, C * (birthWeight (q * p) x * V (q * p) d) +
          birthWeight (q * p) x * V q d ^ p ∂Q := by
        rw [lintegral_prod _ hL.aemeasurable]
        exact lintegral_mono hpoint
      _ = (C * ρ + K) * birthWeight (q * p) x := by
        rw [lintegral_add_left (measurable_const.fun_mul (measurable_const.fun_mul (hV (q * p)))),
          lintegral_const_mul _ (measurable_const.fun_mul (hV (q * p))), lintegral_const_mul _ (hV (q * p)),
          lintegral_const_mul _ ((hV q).pow_const p), add_mul]
        dsimp only [ρ, K]
        ac_rfl
      _ ≤ _ := mul_le_mul' hCK le_rfl

end GrowthFragmentationMartingales.N20
