/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.CellSubcritical
public import GrowthFragmentationMartingales.Proofs.Area.GenerationCompensator

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open N6 N20 N26

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- Conditional integration against the driver of one cell, for parameters
measurable in the strictly preceding generations. -/
theorem lintegral_previous_cellDriver (h : IsCellDriving c ξ ζ μ) (u : Ulam)
    {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] {X : Ω → A}
    (hX : Measurable[previousFiltration h u.length, inferInstance] X)
    {F : A × KilledDriver → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w, F (X w, drivingArray h w u) ∂μ) =
      ∫⁻ w, ∫⁻ w', F (X w, drivingArray h w' u) ∂μ ∂μ := by
  let _ := (h.isDriver []).isProbabilityMeasure
  let T : Set Ulam := {v | v.length = u.length}
  have hd : Disjoint {v : Ulam | v.length < u.length} T := Set.disjoint_left.mpr
    fun _ hlt he => (Nat.ne_of_lt hlt) he
  let D (w : Ω) := drivingArray h w u
  have hD : Measurable D := (measurable_drivingArray h).eval
  have hR := measurable_previous h u.length
  have hI : IndepFun (previous h u.length) D μ :=
    ((iIndepFun_drivingArray h).indepFun_set _ _ hd
      (fun v => (measurable_drivingArray h).eval (a := v))).comp measurable_id
      (measurable_pi_apply (⟨u, rfl⟩ : T))
  let _ : Nonempty A := ⟨X (Classical.choice (nonempty_of_isProbabilityMeasure μ))⟩
  obtain ⟨G, hG, hGe⟩ := hX.exists_eq_measurable_comp
  have hXm : Measurable X := hX.mono ((previousFiltration h).le _) le_rfl
  have hXD : IndepFun X D μ := by rw [hGe]; exact hI.comp hG measurable_id
  rw [← lintegral_map hF (hXm.prodMk hD),
    hXD.map_prod_eq_prod_map_map hXm.aemeasurable hD.aemeasurable,
    lintegral_prod _ hF.aemeasurable, lintegral_map hF.lintegral_prod_right' hXm]
  exact lintegral_congr fun w =>
    lintegral_map (hF.comp (measurable_const.prodMk measurable_id)) hD

/-- At a subcritical power the expected genealogical birth weight has
geometric generation dependence. -/
theorem lintegral_genBirthSum_sub (h : IsCellDriving c ξ ζ μ) {α q : ℝ} (hq : 0 ≤ q)
    (hk : c.kappa q ≤ 0) (hn : c.levy (Iio 0) ≠ 0) (x : ℝ) (n : ℕ) :
    (∫⁻ w, N19.genBirthSum (ξ := ξ) (ζ := ζ) α x q n w ∂μ) =
      birthWeight q x * ENNReal.ofReal (subMean c q) ^ n := by
  let _ := (h.isDriver []).isProbabilityMeasure
  let W (w : Ω) (u : Ulam) := initialSize α x (ξ w) (ζ w) u
  let A (w : Ω) (u : Ulam) := birthWeight q (W w u)
  have he (n : ℕ) (w : Ω) :
      N19.genBirthSum (ξ := ξ) (ζ := ζ) α x q n w = ∑' u : {u : Ulam // u.length = n}, A w u := rfl
  induction n with
  | zero =>
    simp_rw [he, tsum_eq_single (⟨[], rfl⟩ : {u : Ulam // u.length = 0})
      (fun _ hu => (hu (Subsingleton.elim _ _)).elim)]
    simp [A, W, initialSize]
  | succ n ih =>
    let U := {u : Ulam // u.length = n}
    let G (p : ℝ × KilledDriver) := ∑' j, daughterBirthWeight α q p.1 p.2 j
    have hG : Measurable G := Measurable.tsum fun j =>
      (measurable_daughterBirthWeight α q).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    have hW (u : U) : Measurable[previousFiltration h u.1.length, inferInstance] (fun w => W w u) :=
      measurable_initialSize_previousFiltration h α x u.1 le_rfl
    have hWm (u : U) : Measurable (fun w => W w u) := (hW u).mono ((previousFiltration h).le _) le_rfl
    have hA (u : U) : Measurable (fun w => A w u) := (measurable_birthWeight q).comp (hWm u)
    have hg (w : Ω) : N19.genBirthSum (ξ := ξ) (ζ := ζ) α x q (n + 1) w =
        ∑' u : U, G (W w u, drivingArray h w u) := by
      rw [he, tsum_generation_cons]
      apply tsum_congr
      intro u
      apply tsum_congr
      intro j
      change birthWeight q (negJumpSize (cell α x (ξ w) (ζ w) u) j) = _
      rw [cell_eq_cellProcess' α x (ξ w) (ζ w) u]
      rfl
    have hpoint (u : U) (x' : ℝ) :
        (∫⁻ w, G (x', drivingArray h w u) ∂μ) =
          birthWeight q x' * ENNReal.ofReal (subMean c q) := by
      by_cases hh : 0 < x'
      · rw [show (∫⁻ w, G (x', drivingArray h w u) ∂μ) =
          ENNReal.ofReal (x' ^ q * subMean c q) from
          lintegral_tsum_daughterBirthWeight_sub (h.isDriver u) hq hk hn hh]
        rw [birthWeight, ite_eq_left hh, ENNReal.ofReal_mul (Real.rpow_nonneg hh.le _)]
      · have hz (w : Ω) : G (x', drivingArray h w u) = 0 := by
          apply ENNReal.tsum_eq_zero.mpr
          intro j
          change birthWeight q (negJumpSize (motherPath α x' (drivingArray h w u)) j) = 0
          rw [negJumpSize_motherPath_dead_start hh]
          simp [birthWeight]
        simp [hz, birthWeight, hh]
    have hG' (u : U) : Measurable (fun w => G (W w u, drivingArray h w u)) :=
      hG.comp ((hWm u).prodMk ((measurable_drivingArray h).eval))
    calc
      _ = ∑' u : U, ∫⁻ w, G (W w u, drivingArray h w u) ∂μ := by
        simp_rw [hg]
        exact lintegral_tsum (fun u => (hG' u).aemeasurable)
      _ = ∑' u : U, ∫⁻ w, A w u * ENNReal.ofReal (subMean c q) ∂μ := by
        refine tsum_congr fun u => ?_
        rw [lintegral_previous_cellDriver h u.1 (hW u) hG]
        exact lintegral_congr fun w => hpoint u (W w u)
      _ = (∫⁻ w, N19.genBirthSum (ξ := ξ) (ζ := ζ) α x q n w ∂μ) *
          ENNReal.ofReal (subMean c q) := by
        have hmul (u : U) : (∫⁻ w, A w u * ENNReal.ofReal (subMean c q) ∂μ) =
            (∫⁻ w, A w u ∂μ) * ENNReal.ofReal (subMean c q) :=
          lintegral_mul_const _ (hA u)
        simp_rw [hmul]
        rw [ENNReal.tsum_mul_right]
        simp_rw [he]
        rw [lintegral_tsum (fun u => (hA u).aemeasurable)]
      _ = _ := by rw [ih, pow_succ, mul_assoc]

end GrowthFragmentationMartingales.N28
