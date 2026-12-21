/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Area.GenerationCompensator
public import GrowthFragmentationMartingales.Proofs.L23.ExponentialFunctional

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.Probability

namespace GrowthFragmentationMartingales.N26

open N5 N6 N20

private theorem rpow_weighted_tsum_le {ι : Type} {a z : ι → ℝ≥0∞} {r : ℝ} (hr : 1 < r) :
    (∑' u, a u * z u) ^ r ≤ (∑' u, a u) ^ (r - 1) * (∑' u, a u * z u ^ r) := by
  let : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have hr₀ := zero_lt_one.trans hr
  have hθ := inv_pos.mpr hr₀
  have hη := sub_nonneg.mpr (inv_le_one_of_one_le₀ hr.le)
  have he (u : ι) : (a u * z u ^ r) ^ r⁻¹ * a u ^ (1 - r⁻¹) = a u * z u := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.le, ← ENNReal.rpow_mul,
      mul_inv_cancel₀ hr₀.ne', ENNReal.rpow_one, mul_right_comm,
      ← ENNReal.rpow_add_of_nonneg _ _ hθ.le hη, add_sub_cancel, ENNReal.rpow_one]
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := (Measure.count : Measure ι))
    (f := fun u => a u * z u ^ r) (g := a) measurable_from_top.aemeasurable
    measurable_from_top.aemeasurable hθ.le hη (by ring)
  simp_rw [he, lintegral_count] at h
  have h' := ENNReal.rpow_le_rpow h hr₀.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hr₀.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ hr₀.ne', ENNReal.rpow_one, show (1 - r⁻¹) * r = r - 1 by
      rw [sub_mul, one_mul, inv_mul_cancel₀ hr₀.ne'], mul_comm] at h'

private theorem measurable_exponentialIntegral_driver (m : ℝ) :
    Measurable (fun d : KilledDriver => N19.killedExponentialIntegral m d.1.1 d.2) := by
  let : SigmaFinite lebNN := BGW.StableTrees.sigmaFinite_lebNN
  have he := DLoc.measurable_eval₂.comp (measurable_fst.fst.prodMk
    (measurable_snd : Measurable (Prod.snd : KilledDriver × ℝ≥0 → ℝ≥0)))
  have hm : Measurable (fun p : KilledDriver × ℝ≥0 =>
      if (p.2 : ℝ≥0∞) < p.1.2 then ENNReal.ofReal (Real.exp (m * p.1.1.1 p.2)) else 0) :=
    ((measurable_const.mul he).exp.ennreal_ofReal).ite
      (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_snd) measurable_fst.snd)
      measurable_const
  exact hm.lintegral_prod_right'

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The compensators of successive generations have a uniform moment of some order
strictly larger than one. -/
theorem exists_lintegral_generationOccupation_rpow_bdd (h : IsCellDriving c ξ ζ μ) {α x m p : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x) (t : ℝ≥0) :
    ∃ r : ℝ, 1 < r ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n : ℕ,
      (∫⁻ w, (N2Shift.negativeMoment c m *
        generationOccupation α x (ξ w) (ζ w) n (m + α) t) ^ r ∂μ) ≤ C := by
  obtain ⟨q, ⟨hq, hqp⟩, hκ⟩ := exists_subcritical_power ha.2 hm.2.1
  let r := q / m
  have hr : 1 < r := (lt_div_iff₀ hm.1).mpr (by simpa using (le_max_right 0 m).trans_lt hq)
  have hrp : r < p / m := div_lt_div_of_pos_right hqp hm.1
  obtain ⟨C, hC, hgen⟩ := lintegral_generationBirthMass_rpow_bdd h ha hm hr hrp α hx
  have hψ : c.Psi q < 0 := (show c.Psi q ≤ c.kappa q from
    le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans_lt hκ
  have hqeq : r * m = q := div_mul_cancel₀ _ hm.1.ne'
  let M := N2Shift.negativeMoment c m
  have hM : M ≠ ⊤ := (root_negativeMoment ⟨hm.1.le, hm.2.2.1⟩).2.1
  let F (d : KilledDriver) : ℝ≥0∞ := M * N19.killedExponentialIntegral m d.1.1 d.2
  have hF : Measurable F := (measurable_exponentialIntegral_driver m).const_mul M
  let T (u : Ulam) := ∫⁻ w, F (drivingArray h w u) ^ r ∂μ
  have hT (u : Ulam) : T u = T [] := by
    let G (d : KilledDriver) := F d ^ r
    have hg : Measurable G := hF.pow_const _
    rw [show T u = ∫⁻ w, G (drivingArray h w u) ∂μ from rfl,
        show T [] = ∫⁻ w, G (drivingArray h w []) ∂μ from rfl,
        ← lintegral_map hg ((measurable_drivingArray h).eval (a := u)),
        ← lintegral_map hg ((measurable_drivingArray h).eval (a := []))]
    exact congrArg (fun ν => ∫⁻ d, G d ∂ν) (killedDriverLaw_eq (h.isDriver u) (h.isDriver []))
  have hTfin : T [] < ⊤ := by
    change (∫⁻ w, (M * N19.killedExponentialIntegral m (ξ w []) (ζ w [])) ^ r ∂μ) < ⊤
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (zero_lt_one.trans hr).le]
    have hmeas := (N19.measurable_killedExponentialIntegral (h.isDriver []) m).pow_const r
    rw [lintegral_const_mul _ hmeas]
    refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (zero_lt_one.trans hr).le hM) ?_
    have hneg : (c.Psi q).toReal < 0 := by
      exact EReal.coe_lt_coe_iff.mp
        (by rwa [EReal.coe_toReal (ne_top_of_lt hψ) (N2Shift.psi_ne_bot c q)])
    refine N19.lintegral_killedExponentialIntegral_rpow_lt_top (h.isDriver []) hm.1.le hr ?_ ?_
    · rw [hqeq]
      exact ne_top_of_lt hψ
    · rwa [hqeq]
  refine ⟨r, hr, C * T [], ENNReal.mul_lt_top hC hTfin, fun n => ?_⟩
  let U := {u : Ulam // u.length = n}
  let R := previous h n
  let D (u : U) (w : Ω) := drivingArray h w u
  let A (u : U) (w : Ω) := birthWeight m (initialSize α x (ξ w) (ζ w) u)
  let W (w : Ω) := ∑' u, A u w
  have hA (u : U) : Measurable[previousFiltration h n, _] (A u) :=
    (measurable_birthWeight m).comp (measurable_initialSize_previousFiltration h α x u u.property.le)
  have hW : Measurable[previousFiltration h n, _] W := by
    let := (previousFiltration h n : MeasurableSpace Ω)
    exact Measurable.tsum hA
  let B (u : U) (w : Ω) := W w ^ (r - 1) * A u w
  have hB (u : U) : Measurable[previousFiltration h n, _] (B u) := (hW.pow_const _).mul (hA u)
  have hB' (u : U) : Measurable (B u) := (hB u).mono ((previousFiltration h).le n) le_rfl
  have hF' (u : U) : Measurable (fun w => F (D u w) ^ r) :=
    (hF.pow_const _).comp ((measurable_drivingArray h).eval (a := u.val))
  have hind (u : U) : IndepFun (B u) (fun w => F (D u w) ^ r) μ := by
    obtain ⟨g, hg, he⟩ := (hB u).exists_eq_measurable_comp
    rw [he]
    let Tn : Set Ulam := {v | v.length = n}
    have hd : Disjoint {v : Ulam | v.length < n} Tn := Set.disjoint_left.mpr
      fun _ hlt he => (Nat.ne_of_lt hlt) he
    exact ((iIndepFun_drivingArray h).indepFun_set _ _ hd
      (fun v => (measurable_drivingArray h).eval (a := v))).comp hg
      ((hF.pow_const _).comp (measurable_pi_apply (⟨u.val, u.property⟩ : Tn)))
  have hpoint (w : Ω) : M * generationOccupation α x (ξ w) (ζ w) n (m + α) t ≤
      ∑' u, A u w * F (D u w) := by
    rw [generationOccupation_eq_tsum_lintegral h, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro u
    split_ifs with hb
    · have hinit := initialSize_nonneg (α := α) hx.le (ξ w) (ζ w) u.val
      rcases hinit.eq_or_lt with hz | hz
      · have he : ¬ 0 < initialSize α x (ξ w) (ζ w) u.val := by rw [← hz]; exact lt_irrefl 0
        simp [cell_eq_cellProcess', cellProcess, he, alivePow]
      · rw [cell_eq_cellProcess', lintegral_cutOccupation_path ((h.isDriver u.val).cadlag w) hz]
        simp only [A, birthWeight, hz, ite_true]
        change M * (ENNReal.ofReal (_ ^ m) * _) ≤
          ENNReal.ofReal (_ ^ m) * (M * N19.killedExponentialIntegral m (ξ w u.val) (ζ w u.val))
        rw [mul_left_comm]
        gcongr
        exact lintegral_mono fun s => by split_ifs <;> simp_all
    · simp
  calc
    _ ≤ ∫⁻ w, ∑' u, B u w * F (D u w) ^ r ∂μ := by
      refine lintegral_mono fun w => (ENNReal.rpow_le_rpow (hpoint w) (zero_lt_one.trans hr).le).trans ?_
      simpa only [B, mul_assoc, ENNReal.tsum_mul_left] using
        (rpow_weighted_tsum_le (a := fun u => A u w) (z := fun u => F (D u w)) hr)
    _ = (∫⁻ w, W w ^ r ∂μ) * T [] := by
      have hbf (u : U) : Measurable (fun w => B u w * F (D u w) ^ r) := (hB' u).mul (hF' u)
      rw [lintegral_tsum (fun u => (hbf u).aemeasurable)]
      have he (u : U) : (∫⁻ w, B u w * F (D u w) ^ r ∂μ) = (∫⁻ w, B u w ∂μ) * T [] :=
        (lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (hB' u).aemeasurable
          (hF' u).aemeasurable (hind u)).trans (by rw [← hT u])
      simp_rw [he, ENNReal.tsum_mul_right]
      rw [← lintegral_tsum (fun u => (hB' u).aemeasurable)]
      congr 1
      refine lintegral_congr fun w => ?_
      simp only [B, ENNReal.tsum_mul_left]
      change W w ^ (r - 1) * W w = W w ^ r
      calc
        _ = W w ^ (r - 1) * W w ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
        _ = _ := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hr.le) zero_le_one, sub_add_cancel]
    _ ≤ C * T [] := by
      exact mul_le_mul_left (show (∫⁻ w, W w ^ r ∂μ) ≤ C from hgen n) _

end GrowthFragmentationMartingales.N26
