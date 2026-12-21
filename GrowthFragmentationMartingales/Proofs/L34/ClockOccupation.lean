/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P22.Clock
public import PlanarMapsGrowthFragmentations.Limit.CellMeasurable
public import Mathlib.Topology.Order.IntermediateValue

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations (clock)
open PlanarMapsGrowthFragmentations.LampertiPath

namespace GrowthFragmentationMartingales.N14

open N5

private theorem lintegral_clock_Ioc {F : ℝ → ℝ} {D g : ℝ → ℝ≥0∞}
    (hF : Continuous F) (hmono : StrictMonoOn F (Ici 0)) (hzero : F 0 = 0)
    (hD : Measurable D) (hg : Measurable g)
    (hclock : ∀ s ≥ 0, (∫⁻ u in Ioc 0 s, D u) = ENNReal.ofReal (F s))
    {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ t in Ioc 0 (F r), g t) = ∫⁻ s in Ioc 0 r, D s * g (F s) := by
  let ν := (volume.restrict (Ioc 0 r)).withDensity D
  have hmap : volume.restrict (Ioc 0 (F r)) = ν.map F := by
    apply Measure.ext_of_Iic
    intro b
    rw [Measure.restrict_apply measurableSet_Iic, Measure.map_apply hF.measurable measurableSet_Iic,
      withDensity_apply _ (hF.measurable measurableSet_Iic),
      Measure.restrict_restrict (hF.measurable measurableSet_Iic)]
    have hFr : 0 ≤ F r := hzero ▸ hmono.monotoneOn (by simp) hr hr
    by_cases hb₀ : b ≤ 0
    · have hleft : Iic b ∩ Ioc 0 (F r) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ h => (h.2.1.not_ge (h.1.trans hb₀))
      have hright : F ⁻¹' Iic b ∩ Ioc 0 r = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro s hs
        have hpos : 0 < F s := hzero ▸ hmono (by simp) hs.2.1.le hs.2.1
        exact hpos.not_ge (hs.1.trans hb₀)
      simp [hleft, hright]
    · have hb : 0 < b := lt_of_not_ge hb₀
      let a := min b (F r)
      have ha : Iic b ∩ Ioc 0 (F r) = Ioc 0 a := by
        ext t
        change t ≤ b ∧ (0 < t ∧ t ≤ F r) ↔ 0 < t ∧ t ≤ min b (F r)
        rw [le_min_iff]
        tauto
      rw [ha, Real.volume_Ioc, sub_zero]
      by_cases hr₀ : r = 0
      · subst r
        simp [a, hzero, min_eq_right hb.le]
      · have hFrpos : 0 < F r := hzero ▸ hmono (by simp) hr (lt_of_le_of_ne hr (Ne.symm hr₀))
        obtain ⟨s, hs, he⟩ := intermediate_value_Ioc hr hF.continuousOn
          (show a ∈ Ioc (F 0) (F r) from
            ⟨by rw [hzero]; exact lt_min hb hFrpos, min_le_right _ _⟩)
        have hset : F ⁻¹' Iic b ∩ Ioc 0 r = Ioc 0 s := by
          ext u
          change F u ≤ b ∧ (0 < u ∧ u ≤ r) ↔ 0 < u ∧ u ≤ s
          constructor
          · rintro ⟨hub, hu, hur⟩
            have hua : F u ≤ a := le_min hub (hmono.monotoneOn hu.le hr hur)
            rw [← he] at hua
            exact ⟨hu, (hmono.le_iff_le hu.le hs.1.le).mp hua⟩
          · rintro ⟨hu, hus⟩
            exact ⟨(hmono.monotoneOn hu.le hs.1.le hus).trans
              (he.trans_le (min_le_left _ _)), hu, hus.trans hs.2⟩
        rw [hset, hclock s hs.1.le, he]
  rw [hmap, lintegral_map hg hF.measurable]
  exact lintegral_withDensity_eq_lintegral_mul _ hD (hg.comp hF.measurable)

/-- Change from physical time to driver time in the live occupation integral. -/
theorem lintegral_alivePow_path {α x : ℝ} {y : Path} {ζ : ℝ≥0∞}
    (hy : IsCadlag y) (hx : 0 < x) (q : ℝ) :
    (∫⁻ t in Ici (0 : ℝ), alivePow (cellProcess α x y ζ) (q + α) t.toNNReal) =
      ENNReal.ofReal (x ^ q) *
        ∫⁻ s in Ici (0 : ℝ), if (s.toNNReal : ℝ≥0∞) < ζ then
          ENNReal.ofReal (Real.exp (q * y s.toNNReal)) else 0 := by
  classical
  let F (s : ℝ) : ℝ := eventTime α x y s.toNNReal
  let d : ℝ := x ^ (-α)
  let D (s : ℝ) := ENNReal.ofReal (d * Real.exp (-α * y s.toNNReal))
  let g (t : ℝ) := alivePow (cellProcess α x y ζ) (q + α) t.toNNReal
  let k (s : ℝ) : ℝ≥0∞ := if (s.toNNReal : ℝ≥0∞) < ζ then
    ENNReal.ofReal (Real.exp (q * y s.toNNReal)) else 0
  have hd : 0 < d := Real.rpow_pos_of_pos hx _
  have hscale : (clockScale α x : ℝ) = x ^ α :=
    Real.coe_toNNReal _ (Real.rpow_nonneg hx.le _)
  have hevent (s : ℝ) : ENNReal.ofReal (F s) =
      ENNReal.ofReal d * clock (-α) y s.toNNReal := by
    have hc := clockScale_eventTime (α := α) hy hx s.toNNReal
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, hscale] at hc
    rw [← hc, ← ENNReal.ofReal_mul hd.le]
    congr 1
    change F s = d * (x ^ α * F s)
    rw [← mul_assoc, ← Real.rpow_add hx]
    simp
  have hF : Continuous F := by
    have hc : Continuous (fun s : ℝ≥0 => (clock (-α) y s).toNNReal) :=
      (ENNReal.continuousOn_toNNReal.comp_continuous (continuous_clock hy)
        (fun s => clock_ne_top hy s))
    exact NNReal.continuous_coe.comp ((hc.comp continuous_real_toNNReal).div_const _)
  have hmono : StrictMonoOn F (Ici 0) := by
    intro a ha b hb hab
    exact NNReal.coe_lt_coe.mpr (eventTime_strictMono hy hx (by
      exact NNReal.coe_lt_coe.mp (by simpa [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb] using hab)))
  have hzero : F 0 = 0 := by simp [F]
  have hym : Measurable y :=
    (PlanarMapsGrowthFragmentations.CellMeasurable.measurable_eval
      (Z := fun _ : Unit => y) (fun _ => hy) (fun _ => measurable_const)).comp
      ((measurable_const (a := ())).prodMk measurable_id)
  have hD : Measurable D := by
    exact (measurable_const.mul ((measurable_const.mul
      (hym.comp measurable_real_toNNReal)).exp)).ennreal_ofReal
  have hk : Measurable k := by
    apply Measurable.ite (measurableSet_lt
      (measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal) measurable_const)
    · exact (measurable_const.mul (hym.comp measurable_real_toNNReal)).exp.ennreal_ofReal
    · exact measurable_const
  have hg : Measurable g := by
    have hi := PlanarMapsGrowthFragmentations.CellMeasurable.measurable_inverseClock
      (Z := fun _ : Unit => y) (fun _ => hy) (fun _ => measurable_const) (-α)
    have hcell : Measurable (cellProcess α x y ζ) := by
      have he : cellProcess α x y ζ = fun t =>
          if ((clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ζ then
            x * Real.exp (y (inverseClock (-α) y (clockScale α x * t))) else 0 :=
        funext (cellProcess_eq_inverse hy hx)
      rw [he]
      have hτ : Measurable (fun t : ℝ≥0 => inverseClock (-α) y (clockScale α x * t)) :=
        hi.comp ((measurable_const (a := ())).prodMk
          ((measurable_const (a := clockScale α x)).mul measurable_id))
      exact (measurable_const.mul (hym.comp hτ).exp).ite
        (measurableSet_lt (measurable_coe_nnreal_ennreal.comp
          (measurable_const.mul measurable_id)) measurable_const) measurable_const
    have hz := hcell.comp measurable_real_toNNReal
    exact ((hz.pow_const _).ennreal_ofReal).ite
      (measurableSet_lt measurable_const hz) measurable_const
  have hclock (s : ℝ) (hs : 0 ≤ s) : (∫⁻ u in Ioc 0 s, D u) = ENNReal.ofReal (F s) := by
    rw [hevent, clock, Real.coe_toNNReal _ hs]
    simp_rw [D, ENNReal.ofReal_mul hd.le]
    exact lintegral_const_mul _ ((measurable_const.mul
      (hym.comp measurable_real_toNNReal)).exp.ennreal_ofReal)
  have hpower (s : ℝ) : D s * g (F s) = ENNReal.ofReal (x ^ q) * k s := by
    have ht : (F s).toNNReal = eventTime α x y s.toNNReal := by simp [F]
    by_cases hs : (s.toNNReal : ℝ≥0∞) < ζ
    · dsimp only [g, k, D]
      rw [ht, alivePow, cellProcess_eventTime hy hx hs,
        ite_eq_left (mul_pos hx (Real.exp_pos _)), ite_eq_left hs,
        ← ENNReal.ofReal_mul (mul_nonneg hd.le (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
      congr 1
      rw [Real.mul_rpow hx.le (Real.exp_pos _).le, ← Real.exp_mul]
      calc
        _ = (x ^ (-α) * x ^ (q + α)) *
            Real.exp (-α * y s.toNNReal + y s.toNNReal * (q + α)) := by
              rw [Real.exp_add]
              unfold d
              ring
        _ = _ := by rw [← Real.rpow_add hx]; ring_nf
    · have hcell : cellProcess α x y ζ (eventTime α x y s.toNNReal) = 0 := by
        have hdead : ¬ ((clockScale α x * eventTime α x y s.toNNReal : ℝ≥0) : ℝ≥0∞) <
            lampertiTotal α y ζ := by
          rwa [clockScale_eventTime hy hx, clock_lt_lampertiTotal_iff hy]
        rw [cellProcess_eq_inverse hy hx, ite_eq_right hdead]
      simp [g, ht, alivePow, hcell, k, hs]
  have hfinite (n : ℕ) : (∫⁻ t in Ioc 0 (F n), g t) =
      ENNReal.ofReal (x ^ q) * ∫⁻ s in Ioc 0 (n : ℝ), k s := by
    rw [lintegral_clock_Ioc hF hmono hzero hD hg hclock (Nat.cast_nonneg n)]
    simp_rw [hpower]
    exact lintegral_const_mul _ hk
  let B : ℕ → Set ℝ := fun n => Ioc 0 (F n)
  let A : ℕ → Set ℝ := fun n => Ioc 0 (n : ℝ)
  have hA : (⋃ n, A n) = Ioi 0 := by
    ext s
    constructor
    · intro hs
      obtain ⟨n, hn⟩ := mem_iUnion.mp hs
      exact hn.1
    · intro hs
      obtain ⟨n, hn⟩ := exists_nat_ge s
      exact mem_iUnion.mpr ⟨n, hs, hn⟩
  have hB : (⋃ n, B n) ⊆ Ioi 0 := by
    intro t ht
    obtain ⟨n, hn⟩ := mem_iUnion.mp ht
    exact hn.1
  have hg_zero : ∀ t ∈ Ioi (0 : ℝ), t ∉ ⋃ n, B n → g t = 0 := by
    intro t ht hnot
    by_contra hgpos
    have halive : ((clockScale α x * t.toNNReal : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ζ := by
      by_contra hn
      have hdead := (cellProcess_eq_inverse hy hx (t.toNNReal)).trans (ite_eq_right hn)
      simp [g, alivePow, hdead] at hgpos
    let s := inverseClock (-α) y (clockScale α x * t.toNNReal)
    have hs : F (s : ℝ) = t := by
      simpa [F, s, Real.coe_toNNReal _ ht.le] using
        congrArg (fun u : ℝ≥0 => (u : ℝ)) (eventTime_inverseClock hy hx halive)
    obtain ⟨n, hn⟩ := exists_nat_ge (s : ℝ)
    apply hnot
    exact mem_iUnion.mpr ⟨n, ht, hs ▸ hmono.monotoneOn s.2 (Nat.cast_nonneg n) hn⟩
  have hremove : (∫⁻ t in Ioi (0 : ℝ), g t) = ∫⁻ t in ⋃ n, B n, g t := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator (MeasurableSet.iUnion
      fun _ => measurableSet_Ioc)]
    apply lintegral_congr
    intro t
    change (Ioi (0 : ℝ)).indicator g t = (⋃ n, B n).indicator g t
    by_cases ht : t ∈ ⋃ n, B n
    · rw [indicator_of_mem (hB ht), indicator_of_mem ht]
    · rw [indicator_of_notMem ht]
      by_cases ht₀ : t ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem ht₀, hg_zero t ht₀ ht]
      · rw [indicator_of_notMem ht₀]
  change (∫⁻ t in Ici (0 : ℝ), g t) = _ * ∫⁻ s in Ici (0 : ℝ), k s
  rw [← restrict_Ioi_eq_restrict_Ici, hremove, ← hA]
  rw [setLIntegral_iUnion_of_directed g
        (show Directed (· ⊆ ·) B from (show Monotone B from fun i j hij =>
          Ioc_subset_Ioc_right (hmono.monotoneOn (Nat.cast_nonneg i) (Nat.cast_nonneg j)
            (Nat.cast_le.mpr hij))).directed_le),
      setLIntegral_iUnion_of_directed k
        (show Directed (· ⊆ ·) A from (show Monotone A from fun _ _ hij =>
          Ioc_subset_Ioc_right (Nat.cast_le.mpr hij)).directed_le)]
  change (⨆ n : ℕ, ∫⁻ t in Ioc 0 (F n), g t) =
    ENNReal.ofReal (x ^ q) * ⨆ n : ℕ, ∫⁻ s in Ioc 0 (n : ℝ), k s
  rw [ENNReal.mul_iSup]
  exact iSup_congr hfinite

end GrowthFragmentationMartingales.N14
