/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T33.GenerationRecursion
public import GrowthFragmentationMartingales.Proofs.T33.PhysicalBirth

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Probability

namespace GrowthFragmentationMartingales.N13

open N5 N6 N2Shift

private theorem relativePower_mul {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (w : ℝ) :
    relativePower x w y * relativePower y w z = relativePower x w z := by
  unfold relativePower
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hy.le hx.le) _),
    ← Real.mul_rpow (div_nonneg hy.le hx.le) (div_nonneg hz.le hy.le)]
  have he : y / x * (z / y) = z / x := by field_simp
  rw [he]

private theorem measurable_generationIntegral_relativePower {A : Type*} [MeasurableSpace A]
    (α w : ℝ) (n : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) {x : A → ℝ}
    {t : A → ℝ≥0} {D : A → DrivingArray} (hx : Measurable x) (ht : Measurable t)
    (hD : Measurable D) :
    Measurable (fun a =>
      generationIntegral α (x a) (t a) n (fun z => relativePower (x a) w z * f z) (D a)) := by
  let z (a : A) (u : Ulam) := cellAt α (x a) (fun u' => (D a u').1.1) (fun u' => (D a u').2) u (t a)
  have he (a : A) :
      generationIntegral α (x a) (t a) n (fun z => relativePower (x a) w z * f z) (D a) =
        ∑' u : Ulam, if 0 < z a u ∧ u.length = n then relativePower (x a) w (z a u) * f (z a u) else 0 := by
    have hm : Measurable (fun z => relativePower (x a) w z * f z) :=
      (measurable_relativePower (x a) w).mul hf
    exact generationIntegral_eq_tsum α (x a) (t a) n hm (D a)
  simp_rw [he]
  apply Measurable.tsum
  intro u
  have hz : Measurable (fun a => z a u) := measurable_cellAt_param (x := x) (y := fun a u => (D a u).1)
    (l := fun a u => (D a u).2) hx (fun u => ((measurable_pi_apply u).comp hD).fst)
    (fun u => ((measurable_pi_apply u).comp hD).snd) α u ht
  have hr : Measurable (fun a => relativePower (x a) w (z a u)) := by
    unfold relativePower
    exact ((hz.div hx).pow_const w).ennreal_ofReal
  exact (hr.mul (hf.comp hz)).ite
    ((measurableSet_lt measurable_const hz).inter (measurableSet_eq_fun (measurable_const (a := u.length)) measurable_const)) measurable_const

private theorem generationIntegral_relativePower_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (α w : ℝ) (t : ℝ≥0) (n : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) (D : DrivingArray) :
    generationIntegral α y t n (fun z => relativePower x w z * f z) D =
      relativePower x w y * generationIntegral α y t n (fun z => relativePower y w z * f z) D := by
  have hm (q : ℝ) : Measurable (fun z => relativePower q w z * f z) :=
    (measurable_relativePower q w).mul hf
  rw [generationIntegral_eq_tsum _ _ _ _ (hm x), generationIntegral_eq_tsum _ _ _ _ (hm y),
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro u
  dsimp only
  split_ifs with h
  · rw [← mul_assoc, relativePower_mul hx hy h.1]
  · simp

/-- Expected power-weighted contribution of a single generation to the population at time `t`. -/
@[expose] noncomputable def weightedGeneration {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (α w x : ℝ) (t : ℝ≥0) (n : ℕ)
    (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ v, generationIntegral α x t n (fun z => relativePower x w z * f z)
    (drivingArray hξ v) ∂μ

/-- The expected successor generation is a single Esscher switch followed by the expected
preceding generation from the daughter. This is the induction step of the many-to-one formula. -/
theorem weightedGeneration_succ {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {c : Characteristics}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} {η : Ω' → Path} {ζ' : Ω' → ℝ≥0∞}
    {w r α x : ℝ} (hw : 0 < w) (hroot : c.kappa w = 0)
    (hneg : c.levy (Iio 0) ≠ 0) (hx : 0 < x)
    (hr : 0 < r) (hstrip : ∀ q ∈ Icc 0 r, c.Psi (q + w) ≠ ⊤)
    (hξ : IsCellDriving c ξ ζ μ) {hexp}
    (hη : IsDriver (esscherCharacteristics c w hw (hroot.symm ▸ EReal.zero_ne_top) hexp) η ζ' ν)
    (t : ℝ≥0) (n : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    weightedGeneration hξ α w x t (n + 1) f =
      ∫⁻ s in Ioi (0 : ℝ≥0), ENNReal.ofReal (Real.exp (s * (c.Psi w).toReal)) *
        (∫⁻ v, ∫⁻ z, if eventTime α x (η v) s ≤ t then
          weightedGeneration hξ α w (x * Real.exp (η v s + z)) (t - eventTime α x (η v) s) n f
          else 0 ∂daughterLevy c w ∂ν) ∂lebNN := by
  let := (hξ.isDriver []).isProbabilityMeasure
  let G (p : ℝ≥0 × ℝ) := if p.1 ≤ t then weightedGeneration hξ α w p.2 (t - p.1) n f else 0
  have hG' : Measurable (fun p : (ℝ≥0 × ℝ) × Ω =>
      generationIntegral α p.1.2 (t - p.1.1) n (fun z => relativePower p.1.2 w z * f z)
        (drivingArray hξ p.2)) :=
    measurable_generationIntegral_relativePower _ _ _ hf
      measurable_fst.snd (measurable_const.sub measurable_fst.fst)
      ((measurable_drivingArray hξ).comp measurable_snd)
  have hG : Measurable G :=
    hG'.lintegral_prod_right'.ite (measurableSet_le measurable_fst measurable_const) measurable_const
  have h := lintegral_physicalBirth_eq_esscher (α := α) hw hroot hneg hx hr hstrip (hξ.isDriver []) hη hG
  refine Eq.trans ?_ h
  unfold weightedGeneration
  have hmf : Measurable (fun z => relativePower x w z * f z) :=
    (measurable_relativePower x w).mul hf
  rw [lintegral_generationIntegral_succ hξ α x t n hmf]
  apply lintegral_congr
  intro v
  apply tsum_congr
  intro j
  let X := cellProcess α x (ξ v []) (ζ v [])
  let b := negJumpTime X j
  let y := negJumpSize X j
  by_cases hb : b ≤ (t : ℝ≥0∞)
  · have hfin : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hb
    obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp hfin
    have hy : 0 < y := by
      change 0 < negJumpSize X j
      rw [negJumpSize_of_rank hs]
      exact hs.1
    have hb' : b.toNNReal ≤ t := by
      rwa [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]
    have hmy : Measurable (fun z => relativePower y w z * f z) :=
      (measurable_relativePower y w).mul hf
    have hm : Measurable (fun v' =>
        generationIntegral α y (t - b.toNNReal) n (fun z => relativePower y w z * f z)
          (drivingArray hξ v')) :=
      measurable_generationIntegral measurable_const measurable_const (measurable_drivingArray hξ)
        α n hmy
    change (if b ≤ (t : ℝ≥0∞) then _ else 0) = (if b ≠ ⊤ then relativePower x w y * G (b.toNNReal, y) else 0)
    rw [ite_eq_left hb, ite_eq_left hfin]
    unfold G
    rw [ite_eq_left hb']
    unfold weightedGeneration
    rw [← lintegral_const_mul _ hm]
    apply lintegral_congr
    intro v'
    exact generationIntegral_relativePower_mul hx hy α w (t - b.toNNReal) n hf (drivingArray hξ v')
  · have hb' : ¬ (b ≠ ⊤ ∧ b.toNNReal ≤ t) := by
      rintro ⟨htop, hle⟩
      exact hb ((ENNReal.coe_toNNReal htop) ▸ ENNReal.coe_le_coe.mpr hle)
    change (if b ≤ (t : ℝ≥0∞) then _ else 0) = (if b ≠ ⊤ then relativePower x w y * G (b.toNNReal, y) else 0)
    by_cases hfin : b ≠ ⊤
    · rw [ite_eq_right hb, ite_eq_left hfin]
      unfold G
      rw [ite_eq_right (fun hle => hb' ⟨hfin, hle⟩), mul_zero]
    · rw [ite_eq_right hb, ite_eq_right hfin]

end GrowthFragmentationMartingales.N13
