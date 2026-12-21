/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.L34.ClockOccupation
public import GrowthFragmentationMartingales.Proofs.L34.CellLaw
public import GrowthFragmentationMartingales.Proofs.L34.Pointwise
public import GrowthFragmentationMartingales.Proofs.L34.Resolvent
public import GrowthFragmentationMartingales.Proofs.L34.TimeUniqueness
public import GrowthFragmentationMartingales.Proofs.P22.InfiniteMoment
public import PlanarMapsGrowthFragmentations.Limit.CellMeasurable
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Lemma 3.4 (L1)

* `N14.lintegral_alivePow_path` transports the live power integral from physical time to driver time
  for each càdlàg path.
* `lemma3_4_occupation` applies Tonelli and evaluates the integral of the killed exponential moment,
  including the infinite-moment and nonnegative-exponent cases.
* `N14.potential_eq_liveLaw` identifies the positive potential measures by the finite Mellin germ.
* `N14.timeIntegral_discount_eq_all` identifies the discounted potentials from the common
  undiscounted potential. `N14.ae_eq_of_discount_lintegral` yields equality of the time profiles
  almost everywhere.
* `N14.transition_eq_of_ae` uses normalized discounted integrals and right continuity at zero of the
  cell law to recover equality at each time.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations.LampertiPath

namespace GrowthFragmentationMartingales

namespace N14

open N5

private theorem lintegral_exp_Ioi {a : ℝ} (ha : a < 0) :
    (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (s * a))) =
      ENNReal.ofReal (-1 / a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  · simp [mul_comm _ a, integral_exp_mul_Ioi ha, neg_div]
  · simpa only [IntegrableOn, mul_comm _ a] using integrableOn_exp_mul_Ioi ha 0

private theorem lintegral_exp_Ioi_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (s * a))) = ⊤ := by
  apply top_unique
  calc
    ⊤ = ∫⁻ _ : ℝ in Ioi (0 : ℝ), (1 : ℝ≥0∞) := by simp [Real.volume_Ioi]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (mul_nonneg hs.le ha))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
  {c : Characteristics}

private theorem measurable_cell_pair (hξ : IsDriver c ξ ζ μ) {α x : ℝ} (hx : 0 < x) :
    Measurable (fun p : ℝ × Ω => cellProcess α x (ξ p.2) (ζ p.2) p.1.toNNReal) := by
  classical
  open PlanarMapsGrowthFragmentations.CellMeasurable in
  have hi := measurable_inverseClock hξ.cadlag hξ.measurable (-α)
  let t (r : ℝ) := N5.clockScale α x * r.toNNReal
  have ht : Measurable t := measurable_const.mul measurable_real_toNNReal
  have hy : Measurable (fun p : ℝ × Ω =>
      ξ p.2 (inverseClock (-α) (ξ p.2) (t p.1))) :=
    (PlanarMapsGrowthFragmentations.CellMeasurable.measurable_eval hξ.cadlag hξ.measurable).comp
      (measurable_snd.prodMk (hi.comp (measurable_snd.prodMk (ht.comp measurable_fst))))
  have htotal : Measurable (fun w => lampertiTotal α (ξ w) (ζ w)) := by
    have he (w : Ω) : lampertiTotal α (ξ w) (ζ w) =
        if ζ w = ⊤ then PlanarMapsGrowthFragmentations.lifetime (-α) (ξ w) else
          PlanarMapsGrowthFragmentations.clock (-α) (ξ w) (ζ w).toNNReal := by
      split_ifs with h
      · simp [h]
      · exact N5.lampertiTotal_eq_clock h
    simp_rw [he]
    exact (PlanarMapsGrowthFragmentations.CellMeasurable.measurable_lifetime
      hξ.cadlag hξ.measurable (-α)).ite
      (measurableSet_eq_fun hξ.measurable_lifetime measurable_const)
      ((PlanarMapsGrowthFragmentations.CellMeasurable.measurable_clock
        hξ.cadlag hξ.measurable (-α)).comp
        (measurable_id.prodMk (ENNReal.measurable_toNNReal.comp hξ.measurable_lifetime)))
  simp_rw [N5.cellProcess_eq_inverse (hξ.cadlag _) hx]
  exact (measurable_const.mul hy.exp).ite
    (measurableSet_lt (measurable_coe_nnreal_ennreal.comp (ht.comp measurable_fst))
      (htotal.comp measurable_snd)) measurable_const

private theorem measurable_alivePow_pair (hξ : IsDriver c ξ ζ μ) {α x : ℝ} (hx : 0 < x)
    (q : ℝ) :
    Measurable (fun p : ℝ × Ω =>
      alivePow (cellProcess α x (ξ p.2) (ζ p.2)) q p.1.toNNReal) := by
  have hcell := measurable_cell_pair (α := α) hξ hx
  exact (hcell.pow_const _).ennreal_ofReal.ite
    (measurableSet_lt measurable_const hcell) measurable_const

private theorem lintegral_killed_exp_time (hξ : IsDriver c ξ ζ μ) {q : ℝ} (hq : 0 ≤ q) :
    (∫⁻ s in Ici (0 : ℝ), ∫⁻ w, if (s.toNNReal : ℝ≥0∞) < ζ w then
      ENNReal.ofReal (Real.exp (q * ξ w s.toNNReal)) else 0 ∂μ) =
      open Classical in
      if c.Psi q < 0 then ENNReal.ofReal (-1 / (c.Psi q).toReal) else ⊤ := by
  classical
  rw [← restrict_Ioi_eq_restrict_Ici]
  by_cases hψ : c.Psi q = ⊤
  · rw [ite_eq_right (by simp [hψ])]
    have ht (s : ℝ) (hs : 0 < s) :
        (∫⁻ w, if (s.toNNReal : ℝ≥0∞) < ζ w then
          ENNReal.ofReal (Real.exp (q * ξ w s.toNNReal)) else 0 ∂μ) = ⊤ := by
      rw [lintegral_killed_exp_factor hξ,
        lintegral_driver_exp_of_psi_top hξ hq hψ (Real.toNNReal_pos.mpr hs),
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
    rw [setLIntegral_congr_fun measurableSet_Ioi ht, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Ioi]
    simp
  · have he (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
        (∫⁻ w, if (s.toNNReal : ℝ≥0∞) < ζ w then
          ENNReal.ofReal (Real.exp (q * ξ w s.toNNReal)) else 0 ∂μ) =
          ENNReal.ofReal (Real.exp (s * (c.Psi q).toReal)) := by
      rw [lintegral_killed_exp hξ hq hψ, Real.coe_toNNReal _ hs.le]
    rw [setLIntegral_congr_fun measurableSet_Ioi he]
    have hcoe := EReal.coe_toReal hψ (N2Shift.psi_ne_bot c q)
    by_cases hn : c.Psi q < 0
    · rw [ite_eq_left hn, lintegral_exp_Ioi]
      apply (EReal.coe_lt_coe_iff (y := 0)).mp
      rw [hcoe]
      exact hn
    · rw [ite_eq_right hn, lintegral_exp_Ioi_of_nonneg]
      apply (EReal.coe_le_coe_iff (x := 0)).mp
      rw [hcoe]
      exact le_of_not_gt hn

end N14

/-- Lemma 3.4 (L1), part (i). The expected live power integrated over physical time. -/
theorem lemma3_4_occupation {c : Characteristics} {α : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    (∫⁻ t in Ici (0 : ℝ), ∫⁻ w,
      alivePow (cellProcess α x (ξ w) (ζ w)) (q + α) t.toNNReal ∂μ) =
      open Classical in
      if c.Psi q < 0 then ENNReal.ofReal (-(x ^ q) / (c.Psi q).toReal) else ⊤ := by
  classical
  let := hξ.isProbabilityMeasure
  let K (s : ℝ) (w : Ω) : ℝ≥0∞ := if (s.toNNReal : ℝ≥0∞) < ζ w then
    ENNReal.ofReal (Real.exp (q * ξ w s.toNNReal)) else 0
  have hK : Measurable (Function.uncurry K) := by
    have he := (PlanarMapsGrowthFragmentations.CellMeasurable.measurable_eval
      hξ.cadlag hξ.measurable).comp
      (measurable_snd.prodMk (measurable_real_toNNReal.comp measurable_fst))
    exact ((measurable_const.mul he).exp.ennreal_ofReal).ite
      (measurableSet_lt (measurable_coe_nnreal_ennreal.comp
        (measurable_real_toNNReal.comp measurable_fst))
          (hξ.measurable_lifetime.comp measurable_snd)) measurable_const
  rw [lintegral_lintegral_swap (N14.measurable_alivePow_pair hξ hx _).aemeasurable]
  simp_rw [N14.lintegral_alivePow_path (hξ.cadlag _) hx q]
  change (∫⁻ w, ENNReal.ofReal (x ^ q) * (∫⁻ s in Ici (0 : ℝ), K s w) ∂μ) = _
  have hK' : Measurable (fun p : Ω × ℝ => K p.2 p.1) :=
    hK.comp measurable_swap
  rw [lintegral_const_mul _ hK'.lintegral_prod_right',
    ← lintegral_lintegral_swap hK.aemeasurable]
  change ENNReal.ofReal (x ^ q) * (∫⁻ s in Ici (0 : ℝ), ∫⁻ w, K s w ∂μ) = _
  dsimp only [K]
  rw [N14.lintegral_killed_exp_time hξ hq.le]
  split_ifs with h
  · rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
    congr 1
    ring
  · exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx _)).ne'

namespace N14

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
  {c : Characteristics}

/-- Under the hypotheses on support, scaling and moments in Lemma 3.4 (L1),
the undiscounted potential measures agree at every positive starting point. -/
theorem potential_eq_liveLaw (hξ : IsDriver c ξ ζ μ) {α : ℝ}
    (hneg : ∃ q : ℝ, 0 < q ∧ c.Psi q < 0) {ρ : ℝ≥0 → ℝ → Measure ℝ}
    (hm : ∀ B : Set ℝ, MeasurableSet B → Measurable (fun p : ℝ≥0 × ℝ => ρ p.1 p.2 B))
    (hpos : ∀ t y, ρ t y (Iic 0) = 0)
    (hscale : ∀ (t : ℝ≥0) (y : ℝ), 0 < y → ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ z, f z ∂ρ t y) = ∫⁻ z, f (y * z) ∂ρ (t * (y ^ α).toNNReal) 1)
    (hmoment : ∀ q : ℝ, 0 < q → c.Psi q < 0 →
      (∫⁻ t in Ici (0 : ℝ), ∫⁻ z, ENNReal.ofReal (z ^ (q + α)) ∂ρ t.toNNReal 1) =
        ENNReal.ofReal (-1 / (c.Psi q).toReal))
    {x : ℝ} (hx : 0 < x) :
    potential ρ x = potential (liveLaw α μ ξ ζ) x := by
  classical
  have hmρ := measurable_row hm
  have hmlive : Measurable (fun t : ℝ => liveLaw α μ ξ ζ t.toNNReal x) :=
    (measurable_liveLaw_joint hξ α).comp (measurable_real_toNNReal.prodMk measurable_const)
  have hsupp (t : ℝ≥0) : liveLaw α μ ξ ζ t x (Iic 0) = 0 := liveLaw_nonpos α t x
  obtain ⟨r, hr, hψ⟩ := hneg
  let q₀ := r / 2
  have hpower (q : ℝ) (hq : 0 < q) (hqψ : c.Psi q < 0) :
      (∫⁻ z, ENNReal.ofReal (z ^ (q + α)) ∂potential ρ x) =
          ENNReal.ofReal (-(x ^ q) / (c.Psi q).toReal) ∧
        (∫⁻ z, ENNReal.ofReal (z ^ (q + α)) ∂potential (liveLaw α μ ξ ζ) x) =
          ENNReal.ofReal (-(x ^ q) / (c.Psi q).toReal) := by
    have hf : Measurable (fun z : ℝ => ENNReal.ofReal (z ^ (q + α))) :=
      (measurable_id.pow_const _).ennreal_ofReal
    constructor
    · rw [lintegral_potential_rpow hmρ (fun t => hpos t 1) hscale hx,
        lintegral_potential (hmρ 1) hf, hmoment q hq hqψ,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
      congr 1
      ring
    · rw [lintegral_potential hmlive hf]
      simp_rw [lintegral_liveLaw_rpow hξ α x (q + α)]
      rw [lemma3_4_occupation hξ hq hx, ite_eq_left hqψ]
  refine measure_eq_of_mellin_germ (potential_Iic_zero (hmρ x) (fun t => hpos t x))
    (potential_Iic_zero hmlive hsupp) (a := q₀ + α) (δ := q₀) (half_pos hr) ?_ ?_
  · intro b hb
    have hlo : 0 < q₀ + b := by linarith [hb.1]
    have hhi : q₀ + b < r := by
      have hb' : b < r / 2 := hb.2
      dsimp only [q₀]
      linarith
    have hh := (hpower _ hlo (psi_neg_of_pos_lt hξ hlo hhi hψ)).1
    rw [show q₀ + α + b = q₀ + b + α by ring, hh]
    exact ENNReal.ofReal_ne_top
  · intro b hb
    have hlo : 0 < q₀ + b := by linarith [hb.1]
    have hhi : q₀ + b < r := by
      have hb' : b < r / 2 := hb.2
      dsimp only [q₀]
      linarith
    obtain ⟨hρ, hcell⟩ := hpower _ hlo (psi_neg_of_pos_lt hξ hlo hhi hψ)
    rw [show q₀ + α + b = q₀ + b + α by ring, hρ, hcell]

end N14

/-- Lemma 3.4 (L1), the occupation identity and the converse for the live transition law. -/
theorem lemma3_4_proof : Lemma3_4 := by
  classical
  intro c α Ω _ μ ξ ζ hξ
  refine ⟨fun q x hq hx => lemma3_4_occupation hξ hq hx, ?_⟩
  intro hn ρ hm hsupp _ht₀ hc hscale hmoment t x hx
  let η := N14.liveLaw α μ ξ ζ
  have he (y : ℝ) (hy : 0 < y) : N14.potential ρ y = N14.potential η y :=
    N14.potential_eq_liveLaw hξ hn hm (fun t y => (hsupp t y).1) hscale hmoment hy
  have hmρ : Measurable (fun p : ℝ≥0 × ℝ => ρ p.1 p.2) :=
    Measure.measurable_of_measurable_coe _ hm
  have hmη : Measurable (fun p : ℝ≥0 × ℝ => η p.1 p.2) :=
    N14.measurable_liveLaw_joint hξ α
  have hsρ (t : ℝ≥0) (y : ℝ) : ρ t y (Iic 0) = 0 := (hsupp t y).1
  have hsη (t : ℝ≥0) (y : ℝ) : η t y (Iic 0) = 0 := N14.liveLaw_nonpos α t y
  have hfρ (t : ℝ≥0) (y : ℝ) : ρ t y univ ≤ 1 := (hsupp t y).2
  have hfη (t : ℝ≥0) (y : ℝ) : η t y univ ≤ 1 := N14.liveLaw_mass_le_one hξ α t y
  have hcη (s t : ℝ≥0) (y : ℝ) (hy : 0 < y) (B : Set ℝ) (hB : MeasurableSet B) :
      η (s + t) y B = ∫⁻ z, η t z B ∂η s y := N14.liveLaw_add hξ hy s t hB
  have hU (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
      EqOn (N14.timeIntegral ρ 1 f) (N14.timeIntegral η 1 f) (Ioi 0) := by
    intro y hy
    have hmρ' : Measurable (fun t : ℝ => ρ t.toNNReal y) := N14.measurable_row hm y
    have hmη' : Measurable (fun t : ℝ => η t.toNNReal y) :=
      hmη.comp (measurable_real_toNNReal.prodMk measurable_const)
    simp only [N14.timeIntegral, N14.transition, Pi.one_apply, one_mul]
    rw [← N14.lintegral_potential hmρ' hf, ← N14.lintegral_potential hmη' hf, he y hy]
  obtain ⟨q, hq, hψ⟩ := hn
  let g (z : ℝ) := ENNReal.ofReal (z ^ (q + α))
  have hg : Measurable g := (measurable_id.pow_const _).ennreal_ofReal
  have hgp (y : ℝ) (hy : 0 < y) : g y ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hy _)).ne'
  have hgfin (y : ℝ) (hy : 0 < y) : N14.timeIntegral ρ 1 g y ≠ ⊤ := by
    simp only [N14.timeIntegral, N14.transition, Pi.one_apply, one_mul]
    rw [← N14.lintegral_potential (N14.measurable_row hm y) hg,
      N14.lintegral_potential_rpow (N14.measurable_row hm) (fun s => hsρ s 1) hscale hy q]
    have hunit : (∫⁻ z, g z ∂N14.potential ρ 1) =
        ENNReal.ofReal (-1 / (c.Psi q).toReal) := by
      rw [N14.lintegral_potential (N14.measurable_row hm 1) hg]
      exact hmoment q hq hψ
    rw [hunit]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  change ρ t x = η t x
  let : IsFiniteMeasure (ρ t x) := ⟨(hfρ t x).trans_lt ENNReal.one_lt_top⟩
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro F
  let f (z : ℝ) : ℝ≥0∞ := F z
  have hfc : Continuous f := ENNReal.continuous_coe.comp F.continuous
  obtain ⟨D, hD⟩ := F.bounded
  let C := ENNReal.ofReal (D + F 0)
  have hC : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hbound (z : ℝ) : f z ≤ C := by
    have hh := hD z 0
    change dist (F z : ℝ) (F 0 : ℝ) ≤ D at hh
    rw [Real.dist_eq, abs_le] at hh
    change (F z : ℝ≥0∞) ≤ ENNReal.ofReal (D + F 0)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith [hh.2])
  have hae (y : ℝ) (hy : 0 < y) :
      (fun s => N14.transition ρ s f y) =ᵐ[volume.restrict (Ici (0 : ℝ))]
        (fun s => N14.transition η s f y) := by
    apply N14.ae_eq_of_discount_lintegral
      ((N14.measurable_transition hmρ hfc.measurable).comp measurable_prodMk_right)
      ((N14.measurable_transition hmη hfc.measurable).comp measurable_prodMk_right)
      hC (fun s => N14.transition_le_of_bounded hfρ hbound s y)
      (fun s => N14.transition_le_of_bounded hfη hbound s y)
    intro a ha
    exact N14.timeIntegral_discount_eq_all hmρ hmη hsρ hsη hfρ hfη hc hcη hU
      hfc.measurable hg hgp ha hy (hgfin y hy)
  have hlim (y : ℝ) (hy : 0 < y) :=
    N14.tendsto_lintegral_liveLaw_zero (α := α) hξ hy hfc hC hbound
  have hh := N14.transition_eq_of_ae hmρ hmη hsρ hsη hfρ hfη hc hcη hfc.measurable
    hC hbound hae hlim (s := (t : ℝ)) t.2 hx
  simpa only [N14.transition, Real.toNNReal_coe] using hh

end GrowthFragmentationMartingales
