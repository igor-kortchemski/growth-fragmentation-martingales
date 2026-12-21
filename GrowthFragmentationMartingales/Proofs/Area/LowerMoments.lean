/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Area.Subcritical
public import GrowthFragmentationMartingales.Proofs.Area.WeightedPowers
public import GrowthFragmentationMartingales.Proofs.L23.DaughterMoment
public import Mathlib.MeasureTheory.Integral.MeanInequalities

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N26

open N5 N6 N19 N20

private theorem lintegral_rpow_le_rpow_lintegral {E : Type*} [MeasurableSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν] {F : E → ℝ≥0∞} (hF : Measurable F)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (∫⁻ z, F z ^ r ∂ν) ≤ (∫⁻ z, F z ∂ν) ^ r := by
  simpa only [ENNReal.one_rpow, mul_one, lintegral_const, measure_univ] using
    ENNReal.lintegral_mul_norm_pow_le (μ := ν) (f := F) (g := fun _ => 1) hF.aemeasurable
      measurable_const.aemeasurable hr (sub_nonneg.mpr hr') (by ring)

private theorem lintegral_rpow_weighted_independent_of_split {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {F : E → ℝ≥0∞} (hF : Measurable F)
    (hmean : (∫⁻ z, F z ∂ν) = 1) (a : ℕ → ℝ≥0∞) {p : ℝ} (hp : 1 < p)
    {B C L : ℝ≥0∞} (hadd : ∀ x y : ℝ≥0∞,
      (x + y) ^ (p - 1) ≤ B * x ^ (p - 1) + C * y ^ (p - 1))
    (hrem : ∀ b : ℕ → ℝ≥0∞, (∫⁻ z, (∑' j, b j * F (z j)) ^ (p - 1)
      ∂Measure.infinitePi (fun _ : ℕ => ν)) ≤ (∑' j, b j) ^ (p - 1) * L) :
    (∫⁻ z, (∑' j, a j * F (z j)) ^ p ∂Measure.infinitePi (fun _ : ℕ => ν)) ≤
      B * ((∑' j, a j ^ p) * (∫⁻ z, F z ^ p ∂ν)) + C * ((∑' j, a j) ^ p * L) := by
  classical
  let N := Measure.infinitePi (fun _ : ℕ => ν)
  let Y (j : ℕ) (z : ℕ → E) := a j * F (z j)
  let R (j : ℕ) (z : ℕ → E) := ∑' i, if i = j then 0 else Y i z
  have hy (j : ℕ) : Measurable (Y j) := measurable_const.mul (hF.comp (measurable_pi_apply j))
  have hr (j : ℕ) : Measurable (R j) := Measurable.tsum fun i => by
    by_cases h : i = j <;> simp only [h, ite_true, ite_false] <;> first | exact measurable_const | exact hy i
  have hpos : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  have hpow (z : ℝ≥0∞) : z * z ^ (p - 1) = z ^ p := by
    nth_rw 1 [← ENNReal.rpow_one z]
    rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one hpos, add_sub_cancel]
  have hRpow (j : ℕ) : (∫⁻ z, R j z ^ (p - 1) ∂N) ≤ (∑' i, a i) ^ (p - 1) * L := by
    let b (i : ℕ) := if i = j then 0 else a i
    have he (z : ℕ → E) : R j z = ∑' i, b i * F (z i) := by
      apply tsum_congr
      intro i
      by_cases hi : i = j <;> simp [hi, b, Y]
    simp_rw [he]
    exact (hrem b).trans (mul_le_mul_left
      (ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun i => by by_cases hi : i = j <;> simp [b, hi]) hpos) L)
  have hdiag (j : ℕ) : (∫⁻ z, Y j z ^ p ∂N) = a j ^ p * ∫⁻ z, F z ^ p ∂ν := by
    change (∫⁻ z, (a j * F (z j)) ^ p ∂N) = _
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hp.le)]
    have hj : Measurable (fun z : ℕ → E => F (z j) ^ p) := (hF.comp (measurable_pi_apply j)).pow_const _
    rw [lintegral_const_mul _ hj]
    have he := (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j).lintegral_comp (hF.pow_const p)
    rw [he]
  have hmix (j : ℕ) : (∫⁻ z, Y j z * R j z ^ (p - 1) ∂N) ≤ a j * ((∑' i, a i) ^ (p - 1) * L) := by
    let Z (z : ℕ → E) := Y j z * R j z ^ (p - 1)
    have hz : Measurable Z := (hy j).mul ((hr j).pow_const _)
    have hR (z : ℕ → E) (u : E) : R j (Function.update z j u) = R j z := by
      apply tsum_congr
      intro i
      by_cases hi : i = j <;> simp [hi, Y, Function.update_of_ne]
    calc
      _ = ∫⁻ z, ∫⁻ u, Z (Function.update z j u) ∂ν ∂N := lintegral_update_row ν j hz
      _ = ∫⁻ z, a j * R j z ^ (p - 1) ∂N := by
        refine lintegral_congr fun z => ?_
        have he (u : E) : Z (Function.update z j u) = (a j * R j z ^ (p - 1)) * F u := by
          simp only [Z, Y, hR, Function.update_self]
          ac_rfl
        simp_rw [he]
        rw [lintegral_const_mul _ hF, hmean, mul_one]
      _ ≤ _ := by
        have he := lintegral_const_mul (μ := N) (a j) ((hr j).pow_const (p - 1))
        exact he.trans_le (mul_le_mul_right (hRpow j) _)
  have hpoint (z : ℕ → E) : (∑' j, Y j z) ^ p ≤
      B * (∑' j, Y j z ^ p) + C * ∑' j, Y j z * R j z ^ (p - 1) := by
    rw [← hpow, ← ENNReal.tsum_mul_right]
    simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro j
    have he : (∑' i, Y i z) = Y j z + R j z := by
      rw [ENNReal.tsum_eq_add_tsum_ite j]
      congr 1
      exact tsum_congr fun i => by by_cases h : i = j <;> simp [h]
    rw [he]
    calc
      _ ≤ Y j z * (B * Y j z ^ (p - 1) + C * R j z ^ (p - 1)) :=
        mul_le_mul_right (hadd _ _) _
      _ = _ := by rw [mul_add, ← hpow (Y j z)]; ac_rfl
  have hd : (∫⁻ z, (∑' j, Y j z ^ p) ∂N) = (∑' j, a j ^ p) * ∫⁻ z, F z ^ p ∂ν := by
    rw [lintegral_tsum (fun j => ((hy j).pow_const p).aemeasurable)]
    simp_rw [hdiag, ENNReal.tsum_mul_right]
  have hmixed (j : ℕ) : Measurable (fun z => Y j z * R j z ^ (p - 1)) :=
    (hy j).mul ((hr j).pow_const _)
  have hx : (∫⁻ z, (∑' j, Y j z * R j z ^ (p - 1)) ∂N) ≤ (∑' j, a j) ^ p * L := by
    rw [lintegral_tsum (fun j => (hmixed j).aemeasurable)]
    refine (ENNReal.tsum_le_tsum hmix).trans_eq ?_
    rw [ENNReal.tsum_mul_right, ← mul_assoc, hpow]
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_add_left ((Measurable.tsum fun j => (hy j).pow_const _).const_mul _),
    lintegral_const_mul _ (Measurable.tsum fun j => (hy j).pow_const _),
    lintegral_const_mul _ (Measurable.tsum hmixed), hd]
  exact add_le_add le_rfl (mul_le_mul_right hx _)

/-- The diagonal contribution to a moment of order between one and two has coefficient one.
 The mixed contribution is bounded using the independence of each mark from the other marks. -/
theorem lintegral_rpow_weighted_independent {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {F : E → ℝ≥0∞} (hF : Measurable F)
    (hmean : (∫⁻ z, F z ∂ν) = 1) (a : ℕ → ℝ≥0∞) {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2) :
    (∫⁻ z, (∑' j, a j * F (z j)) ^ p ∂Measure.infinitePi (fun _ : ℕ => ν)) ≤
      (∑' j, a j ^ p) * (∫⁻ z, F z ^ p ∂ν) + (∑' j, a j) ^ p := by
  have hpos : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  have hle : p - 1 ≤ 1 := by linarith
  have hm (b : ℕ → ℝ≥0∞) :
      (∫⁻ z, (∑' j, b j * F (z j)) ^ (p - 1) ∂Measure.infinitePi (fun _ : ℕ => ν)) ≤
        (∑' j, b j) ^ (p - 1) * 1 := by
    have hb (j : ℕ) : Measurable (fun z : ℕ → E => b j * F (z j)) :=
      measurable_const.mul (hF.comp (measurable_pi_apply j))
    rw [mul_one]
    refine (lintegral_rpow_le_rpow_lintegral (Measurable.tsum hb) hpos hle).trans_eq ?_
    congr 1
    rw [lintegral_tsum fun j => (hb j).aemeasurable]
    apply tsum_congr
    intro j
    have hm' : Measurable (fun z : ℕ → E => F (z j)) := hF.comp (measurable_pi_apply j)
    rw [lintegral_const_mul _ hm']
    rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j).lintegral_comp hF, hmean, mul_one]
  simpa only [one_mul, mul_one] using lintegral_rpow_weighted_independent_of_split ν hF hmean a hp
    (B := 1) (C := 1) (fun x y => by simpa only [one_mul] using ENNReal.rpow_add_le_add_rpow x y hpos hle) hm

private theorem lintegral_rpow_weighted_independent_of_one_le {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {F : E → ℝ≥0∞} (hF : Measurable F)
    (hmean : (∫⁻ z, F z ∂ν) = 1) (a : ℕ → ℝ≥0∞) {p : ℝ} (hp : 2 < p)
    {B C : ℝ≥0∞} (hadd : ∀ x y : ℝ≥0∞, (x + y) ^ (p - 1) ≤ B * x ^ (p - 1) + C * y ^ (p - 1)) :
    (∫⁻ z, (∑' j, a j * F (z j)) ^ p ∂Measure.infinitePi (fun _ : ℕ => ν)) ≤
      B * ((∑' j, a j ^ p) * (∫⁻ z, F z ^ p ∂ν)) +
        C * ((∑' j, a j) ^ p * ∫⁻ z, F z ^ (p - 1) ∂ν) := by
  refine lintegral_rpow_weighted_independent_of_split ν hF hmean a (by linarith) hadd fun b => ?_
  let N := Measure.infinitePi (fun _ : ℕ => ν)
  calc
    _ ≤ ∫⁻ z, (∑' j, b j) ^ (p - 1 - 1) * ∑' j, b j * F (z j) ^ (p - 1) ∂N :=
      lintegral_mono fun z => rpow_tsum_mul_le (z := fun j => F (z j)) (by linarith)
    _ = _ := by
      have hF' (j : ℕ) : Measurable (fun z : ℕ → E => F (z j) ^ (p - 1)) :=
        (hF.comp (measurable_pi_apply j)).pow_const _
      have hF'' (j : ℕ) : Measurable (fun z : ℕ → E => b j * F (z j) ^ (p - 1)) :=
        measurable_const.mul (hF' j)
      rw [lintegral_const_mul _ (Measurable.tsum hF''), lintegral_tsum fun j => (hF'' j).aemeasurable]
      have he (j : ℕ) : (∫⁻ z, b j * F (z j) ^ (p - 1) ∂N) = b j * ∫⁻ z, F z ^ (p - 1) ∂ν := by
        rw [lintegral_const_mul _ (hF' j),
          (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j).lintegral_comp (hF.pow_const _)]
      simp_rw [he, ENNReal.tsum_mul_right]
      rw [← mul_assoc]
      have hpow (z : ℝ≥0∞) : z ^ (p - 1 - 1) * z = z ^ (p - 1) := by
        nth_rw 2 [← ENNReal.rpow_one z]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]
      rw [hpow]

private theorem birthWeight_rpow {q r z : ℝ} (hr : 0 < r) :
    N20.birthWeight q z ^ r = N20.birthWeight (q * r) z := by
  by_cases hz : 0 < z
  · simp only [N20.birthWeight, hz, ite_true]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hz.le _) hr.le, ← Real.rpow_mul hz.le]
  · simp [N20.birthWeight, hz, ENNReal.zero_rpow_of_pos hr]

private theorem birthWeight_interpolate {a b θ η z : ℝ} (hθ : 0 < θ) (hη : 0 < η) :
    N20.birthWeight (a * θ + b * η) z = N20.birthWeight a z ^ θ * N20.birthWeight b z ^ η := by
  rw [birthWeight_rpow hθ, birthWeight_rpow hη]
  by_cases hz : 0 < z
  · simp only [N20.birthWeight, hz, ite_true]
    rw [Real.rpow_add hz, ENNReal.ofReal_mul (Real.rpow_nonneg hz.le _)]
  · simp [N20.birthWeight, hz]

private theorem tsum_daughterWeight_interpolate (α a b : ℝ) (d : KilledDriver)
    {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) (hθη : θ + η = 1) :
    (∑' j, daughterBirthWeight α (a * θ + b * η) 1 d j) ≤
      (∑' j, daughterBirthWeight α a 1 d j) ^ θ * (∑' j, daughterBirthWeight α b 1 d j) ^ η := by
  have he (j : ℕ) : daughterBirthWeight α (a * θ + b * η) 1 d j =
      daughterBirthWeight α a 1 d j ^ θ * daughterBirthWeight α b 1 d j ^ η :=
    birthWeight_interpolate hθ hη
  simp_rw [he]
  simpa only [lintegral_count] using ENNReal.lintegral_mul_norm_pow_le (μ := (Measure.count : Measure ℕ))
    (f := fun j => daughterBirthWeight α a 1 d j) (g := fun j => daughterBirthWeight α b 1 d j)
    (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable hθ.le hη.le hθη

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

private theorem measurable_daughterWeight (α q : ℝ) (j : ℕ) :
    Measurable (fun d : KilledDriver => daughterBirthWeight α q 1 d j) :=
  (measurable_daughterBirthWeight α q).comp
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))

/-- The expected unit daughter weight is strictly below one at every power strictly between
 the two roots. The upper-root derivative supplies strictness to interpolate from. -/
theorem lintegral_daughterWeight_lt_one (h : IsCellDriving c ξ ζ μ) {m p q : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hmq : m < q) (hqp : q < p) (α : ℝ) :
    (∫⁻ w, ∑' j, daughterBirthWeight α q 1 (drivingArray h w []) j ∂μ) < 1 := by
  have hp : c.IsRoot p := ⟨ha.2.1.le, ha.2.2.2.1⟩
  have hmr : c.IsRoot m := ⟨hm.1.le, hm.2.2.1⟩
  obtain ⟨b, ⟨hbq, hbp⟩, hκ⟩ := exists_subcritical_power ha.2 hqp
  have hqb := (le_max_right 0 q).trans_lt hbq
  let η := (q - m) / (b - m)
  let θ := 1 - η
  have hden : 0 < b - m := sub_pos.mpr (hmq.trans hqb)
  have hη : 0 < η := div_pos (sub_pos.mpr hmq) hden
  have hθ : 0 < θ := sub_pos.mpr ((div_lt_one hden).mpr (sub_lt_sub_right hqb _))
  have hsum : θ + η = 1 := sub_add_cancel _ _
  have he : m * θ + b * η = q := by
    dsimp [θ, η]
    field_simp
    ring
  let F (w : Ω) := ∑' j, daughterBirthWeight α m 1 (drivingArray h w []) j
  let G (w : Ω) := ∑' j, daughterBirthWeight α b 1 (drivingArray h w []) j
  have hF : Measurable F := Measurable.tsum fun j =>
    (measurable_daughterWeight α m j).comp (measurable_drivingArray h).eval
  have hG : Measurable G := Measurable.tsum fun j =>
    (measurable_daughterWeight α b j).comp (measurable_drivingArray h).eval
  have hFm : (∫⁻ w, F w ∂μ) = 1 :=
    (lintegral_congr_ae (ae_tsum_daughterWeight_eq_driver h hp ha.1 α m)).trans
      (lintegral_driverJumpPowerSum_top (h.isDriver []) hmr ha.1)
  have hGm : (∫⁻ w, G w ∂μ) < 1 := by
    rw [lintegral_congr_ae (ae_tsum_daughterWeight_eq_driver h hp ha.1 α b)]
    exact lintegral_driverJumpPowerSum_lt_one h ((le_max_left 0 q).trans hbq.le) hκ ha.1
  calc
    _ ≤ ∫⁻ w, F w ^ θ * G w ^ η ∂μ := lintegral_mono fun w => by
      simpa only [he] using tsum_daughterWeight_interpolate α m b (drivingArray h w []) hθ hη hsum
    _ ≤ (∫⁻ w, F w ∂μ) ^ θ * (∫⁻ w, G w ∂μ) ^ η :=
      ENNReal.lintegral_mul_norm_pow_le hF.aemeasurable hG.aemeasurable hθ.le hη.le hsum
    _ < _ := by rw [hFm, ENNReal.one_rpow, one_mul]; exact ENNReal.rpow_lt_one hGm hη

private theorem lintegral_daughterWeight_rpow_lt_top (h : IsCellDriving c ξ ζ μ) {m p r : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hr : 0 < r) (hr' : r ≤ p / m) (α : ℝ) :
    (∫⁻ w, (∑' j, daughterBirthWeight α m 1 (drivingArray h w []) j) ^ r ∂μ) < ⊤ := by
  have := (h.isDriver []).isProbabilityMeasure
  have hp : c.IsRoot p := ⟨ha.2.1.le, ha.2.2.2.1⟩
  have he := ae_tsum_daughterWeight_eq_driver h hp ha.1 α m
  rw [lintegral_congr_ae (he.mono fun _ hw => congrArg (· ^ r) hw)]
  have hcrit := lintegral_driverJumpPowerSum_critical_lt_top (h.isDriver []) hm ha
  let F (w : Ω) := driverJumpPowerSum m (ξ w []) (ζ w []) ⊤
  calc
    _ ≤ ∫⁻ w, 1 + F w ^ (p / m) ∂μ := lintegral_mono fun w => by
      rcases le_total (F w) 1 with hw | hw
      · exact (ENNReal.rpow_le_one hw hr.le).trans le_self_add
      · exact (ENNReal.rpow_le_rpow_of_exponent_le hw hr').trans le_add_self
    _ = 1 + ∫⁻ w, F w ^ (p / m) ∂μ := by rw [lintegral_add_left measurable_const]; simp
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hcrit⟩

private theorem lintegral_generationBirthMass_rpow_succ_le_of_split (h : IsCellDriving c ξ ζ μ) {m p r : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hr : 1 < r) (α : ℝ) (n : ℕ)
    {B C L : ℝ≥0∞}
    (hcase : (r ≤ 2 ∧ B = 1 ∧ C = 1 ∧ L = 1) ∨
      (2 < r ∧ (∀ x y : ℝ≥0∞, (x + y) ^ (r - 1) ≤ B * x ^ (r - 1) + C * y ^ (r - 1)) ∧
        (∫⁻ w, generationBirthMass α 1 m (drivingArray h w) n ^ (r - 1) ∂μ) ≤ L)) :
    (∫⁻ w, generationBirthMass α 1 m (drivingArray h w) (n + 1) ^ r ∂μ) ≤
      (B * ∫⁻ w, ∑' j, daughterBirthWeight α (m * r) 1 (drivingArray h w []) j ∂μ) *
        (∫⁻ w, generationBirthMass α 1 m (drivingArray h w) n ^ r ∂μ) +
      (C * L) * (∫⁻ w, (∑' j, daughterBirthWeight α m 1 (drivingArray h w []) j) ^ r ∂μ) := by
  have := (h.isDriver []).isProbabilityMeasure
  let D := drivingArray h
  let R := μ.map (fun w => D w [])
  let ν := μ.map D
  let N := Measure.infinitePi (fun _ : ℕ => ν)
  let a (j : ℕ) (d : KilledDriver) := daughterBirthWeight α m 1 d j
  let F (d : DrivingArray) := generationBirthMass α 1 m d n
  let g (z : KilledDriver × (ℕ → DrivingArray)) := (∑' j, a j z.1 * F (z.2 j)) ^ r
  let K := ∫⁻ U, F U ^ r ∂ν
  have hD := measurable_drivingArray h
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).mpr inferInstance
  have hR : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff (hD.eval (a := [])).aemeasurable).mpr inferInstance
  have ha' (j : ℕ) : Measurable (a j) := measurable_daughterWeight α m j
  have hF : Measurable F := measurable_generationBirthMass (x := fun _ => 1)
    measurable_const measurable_id α m n
  have hg : Measurable g := (Measurable.tsum fun j =>
    ((ha' j).comp measurable_fst).mul (hF.comp ((measurable_pi_apply j).comp measurable_snd))).pow_const _
  have hpair : Measurable (fun w => (D w [], fun j u => D w (u ++ [j]))) :=
    hD.eval.prodMk (Measurable.of_eval fun j => Measurable.of_eval fun u => hD.eval (a := u ++ [j]))
  have hmean : (∫⁻ U, F U ∂ν) = 1 :=
    (lintegral_generationBirthMass h ⟨hm.1.le, hm.2.2.1⟩ ha.1 α 1 n).trans (by simp [N20.birthWeight])
  calc
    _ = ∫⁻ z, g z ∂R.prod N := by
      rw [← map_root_daughterArrays h, lintegral_map hg hpair]
      apply lintegral_congr
      intro w
      unfold g
      congr 1
      rw [generationBirthMass_succ]
      apply tsum_congr
      intro j
      have hz : 0 ≤ negJumpSize (motherPath α 1 (D w [])) j := by
        rcases negJumpSize_eq_zero_or_pos (motherPath α 1 (D w [])) j with hz | hz
        · simp [hz]
        · exact hz.le
      rw [generationBirthMass_eq_mul α m hz]
      rfl
    _ ≤ ∫⁻ d, (B * K) * (∑' j, a j d ^ r) + (C * L) * (∑' j, a j d) ^ r ∂R := by
      rw [lintegral_prod _ hg.aemeasurable]
      apply lintegral_mono
      intro d
      rcases hcase with ⟨hr₂, rfl, rfl, rfl⟩ | ⟨hr₂, hadd, hL⟩
      · simpa only [one_mul, mul_comm K] using lintegral_rpow_weighted_independent ν hF hmean
          (fun j => a j d) hr hr₂
      · have hk : (∫⁻ U, F U ^ (r - 1) ∂ν) ≤ L := by
          rw [lintegral_map (hF.pow_const _) hD]
          exact hL
        refine (lintegral_rpow_weighted_independent_of_one_le ν hF hmean (fun j => a j d) hr₂ hadd).trans ?_
        apply add_le_add
        · exact le_of_eq (by ac_rfl)
        · exact (mul_le_mul_right (mul_le_mul_right hk _) _).trans_eq (by ac_rfl)
    _ = _ := by
      rw [lintegral_add_left ((Measurable.tsum fun j => (ha' j).pow_const _).const_mul _),
        lintegral_const_mul _ (Measurable.tsum fun j => (ha' j).pow_const _),
        lintegral_const_mul _ ((Measurable.tsum ha').pow_const _)]
      have he (d : KilledDriver) (j : ℕ) : a j d ^ r = daughterBirthWeight α (m * r) 1 d j :=
        birthWeight_rpow (zero_lt_one.trans hr)
      simp_rw [he]
      rw [lintegral_map (Measurable.tsum (measurable_daughterWeight α (m * r))) (hD.eval (a := [])),
        lintegral_map ((Measurable.tsum ha').pow_const _) (hD.eval (a := []))]
      unfold K
      rw [lintegral_map (hF.pow_const _) hD]
      ac_rfl

/-- One step of the lower-root recursion for orders between one and two. -/
theorem lintegral_generationBirthMass_rpow_succ_le (h : IsCellDriving c ξ ζ μ) {m p r : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hr : 1 < r) (hr₂ : r ≤ 2) (α : ℝ) (n : ℕ) :
    (∫⁻ w, generationBirthMass α 1 m (drivingArray h w) (n + 1) ^ r ∂μ) ≤
      (∫⁻ w, ∑' j, daughterBirthWeight α (m * r) 1 (drivingArray h w []) j ∂μ) *
        (∫⁻ w, generationBirthMass α 1 m (drivingArray h w) n ^ r ∂μ) +
      (∫⁻ w, (∑' j, daughterBirthWeight α m 1 (drivingArray h w []) j) ^ r ∂μ) := by
  simpa only [one_mul] using lintegral_generationBirthMass_rpow_succ_le_of_split h ha hm hr α n
    (Or.inl ⟨hr₂, rfl, rfl, rfl⟩)

private theorem lintegral_generationBirthMass_rpow_bdd_of_previous (h : IsCellDriving c ξ ζ μ)
    {m p r : ℝ} (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hr : 1 < r)
    (hrp : r < p / m) (α : ℝ) {x : ℝ} (hx : 0 < x)
    (hprev : 2 < r → ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ n : ℕ,
      (∫⁻ w, generationBirthMass α 1 m (drivingArray h w) n ^ (r - 1) ∂μ) ≤ L) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n : ℕ,
      (∫⁻ w, generationBirthMass α x m (drivingArray h w) n ^ r ∂μ) ≤ C := by
  have := (h.isDriver []).isProbabilityMeasure
  let ρ := ∫⁻ w, ∑' j, daughterBirthWeight α (m * r) 1 (drivingArray h w []) j ∂μ
  let b := ∫⁻ w, (∑' j, daughterBirthWeight α m 1 (drivingArray h w []) j) ^ r ∂μ
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hρ : ρ < 1 := lintegral_daughterWeight_lt_one h ha hm
    (by simpa using mul_lt_mul_of_pos_left hr hm.1)
    (by rw [mul_comm]; exact (lt_div_iff₀ hm.1).mp hrp) α
  have hb : b < ⊤ := lintegral_daughterWeight_rpow_lt_top h ha hm hr₀ hrp.le α
  obtain ⟨D, B, hD, hB, hstep⟩ : ∃ D B : ℝ≥0∞, D < 1 ∧ B < ⊤ ∧ ∀ n : ℕ,
      (∫⁻ w, generationBirthMass α 1 m (drivingArray h w) (n + 1) ^ r ∂μ) ≤
        D * (∫⁻ w, generationBirthMass α 1 m (drivingArray h w) n ^ r ∂μ) + B := by
    rcases le_or_gt r 2 with hr₂ | hr₂
    · exact ⟨ρ, b, hρ, hb, lintegral_generationBirthMass_rpow_succ_le h ha hm hr hr₂ α⟩
    · obtain ⟨d, e, _, he, hd, hadd⟩ := exists_rpow_add_le_mul ρ hρ (by linarith : 1 ≤ r - 1)
      obtain ⟨L, hL, hLn⟩ := hprev hr₂
      refine ⟨d * ρ, (e * L) * b, hd, ENNReal.mul_lt_top (ENNReal.mul_lt_top he hL) hb, fun n => ?_⟩
      exact lintegral_generationBirthMass_rpow_succ_le_of_split h ha hm hr α n
        (Or.inr ⟨hr₂, hadd, hLn n⟩)
  let K := B * (1 - D)⁻¹
  have hK : K < ⊤ := ENNReal.mul_lt_top hB
    ((ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hD).ne').lt_top)
  have he : D * K + B = K := by
    have h₁ : 1 - D ≠ 0 := (tsub_pos_of_lt hD).ne'
    have ht : 1 - D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    have hcancel : (1 - D) * K = B := by
      dsimp only [K]
      rw [mul_left_comm, ENNReal.mul_inv_cancel h₁ ht, mul_one]
    rw [← hcancel, ← add_mul, add_tsub_cancel_of_le hD.le, one_mul]
  have hu (n : ℕ) : (∫⁻ w, generationBirthMass α 1 m (drivingArray h w) n ^ r ∂μ) ≤ K + 1 := by
    induction n with
    | zero => simp [N20.birthWeight]
    | succ n ih =>
      calc
        _ ≤ D * (∫⁻ w, generationBirthMass α 1 m (drivingArray h w) n ^ r ∂μ) + B :=
          hstep n
        _ ≤ D * (K + 1) + B := by gcongr
        _ = K + D := by rw [mul_add, mul_one, add_right_comm, he]
        _ ≤ _ := add_le_add_right hD.le _
  refine ⟨N20.birthWeight m x ^ r * (K + 1), ENNReal.mul_lt_top ?_ (ENNReal.add_lt_top.mpr ⟨hK, ENNReal.one_lt_top⟩), fun n => ?_⟩
  · exact ENNReal.rpow_lt_top_of_nonneg hr₀.le (by simp [N20.birthWeight, hx])
  · simp_rw [generationBirthMass_eq_mul α m hx.le, ENNReal.mul_rpow_of_nonneg _ _ hr₀.le]
    have hmeas : Measurable (fun w => generationBirthMass α 1 m (drivingArray h w) n ^ r) :=
      (measurable_generationBirthMass (x := fun _ => 1) measurable_const (measurable_drivingArray h) α m n).pow_const _
    rw [lintegral_const_mul _ hmeas]
    gcongr
    exact hu n

/-- The generation moments are uniformly bounded at every order strictly between one and
the critical moment. -/
theorem lintegral_generationBirthMass_rpow_bdd (h : IsCellDriving c ξ ζ μ) {m p r : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hr : 1 < r) (hrp : r < p / m)
    (α : ℝ) {x : ℝ} (hx : 0 < x) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n : ℕ,
      (∫⁻ w, generationBirthMass α x m (drivingArray h w) n ^ r ∂μ) ≤ C := by
  have hu (k : ℕ) : ∀ s : ℝ, 1 < s → s < p / m → s ≤ k → ∀ y : ℝ, 0 < y →
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n : ℕ,
        (∫⁻ w, generationBirthMass α y m (drivingArray h w) n ^ s ∂μ) ≤ C := by
    induction k with
    | zero =>
      intro s hs _ hk
      simp only [Nat.cast_zero] at hk
      linarith
    | succ k ih =>
      intro s hs hsp hk y hy
      refine lintegral_generationBirthMass_rpow_bdd_of_previous h ha hm hs hsp α hy (fun hs₂ => ?_)
      have hks : s - 1 ≤ (k : ℝ) := by push_cast at hk; linarith
      exact ih (s - 1) (by linarith) (by linarith) hks 1 zero_lt_one
  obtain ⟨k, hk⟩ := exists_nat_ge r
  exact hu k r hr hrp hk x hx

end GrowthFragmentationMartingales.N26
