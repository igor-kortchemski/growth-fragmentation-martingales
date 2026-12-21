/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.RankedConvergenceInMean
public import GrowthFragmentationMartingales.Proofs.S42.ExactSideObservation
public import GrowthFragmentationMartingales.Proofs.S42.EveCutConvergence

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N28

open N6 N20 N22 N26

abbrev EveCellIndex := Unit ⊕ (ℕ × Ulam)

/-- Keep the tagged mass and all the side cells whose births occur after the cut. -/
noncomputable def cutEveCell (α : ℝ) (e : Path) (ξ : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    (b t : ℝ≥0) : EveCellIndex → ℝ :=
  Sum.elim (fun _ => max (e (b + t)) 0)
    (fun p => cutEveSideCell α e ξ ζ b t p.1 p.2)

theorem measurable_cutEveCell_array (α : ℝ) (t : ℝ≥0) (i : EveCellIndex) :
    Measurable (fun p : DLoc × ℝ≥0 × DrivingArray =>
      cutEveCell α p.1.1 (fun u => (p.2.2 u).1.1) (fun u => (p.2.2 u).2) p.2.1 t i) := by
  cases i with
  | inl i =>
    exact (DLoc.measurable_eval₂.comp (measurable_fst.prodMk (measurable_snd.fst.add_const t))).max
      measurable_const
  | inr i =>
    let j := i.1
    let u := i.2
    let F (p : DLoc × ℝ≥0 × DrivingArray) := eveJumpTime p.1.1 j
    have hF : Measurable F := (measurable_eveRank_dloc j).1.comp measurable_fst
    have hZ := (measurable_eveRank_dloc j).2.comp
      (measurable_fst : Measurable (Prod.fst : DLoc × ℝ≥0 × DrivingArray → DLoc))
    have hD (v : Ulam) : Measurable (fun p : DLoc × ℝ≥0 × DrivingArray => p.2.2 (v ++ [j])) :=
      (measurable_pi_apply (v ++ [j])).comp measurable_snd.snd
    have hT : Measurable (fun p : DLoc × ℝ≥0 × DrivingArray => p.2.1 + t) :=
      measurable_snd.fst.add_const t
    have hm := measurable_cellAt_param hZ (fun v => (hD v).fst) (fun v => (hD v).snd)
      α u (hT.sub hF.ennreal_toNNReal)
    exact hm.ite ((measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_snd.fst) hF).inter
      (measurableSet_le hF (measurable_coe_nnreal_ennreal.comp hT))) measurable_const

theorem cutEveCell_nonneg (α : ℝ) (e : Path) (ξ : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    (b t : ℝ≥0) (i : EveCellIndex) : 0 ≤ cutEveCell α e ξ ζ b t i := by
  cases i with
  | inl j => exact le_max_right _ _
  | inr j =>
    unfold cutEveCell cutEveSideCell
    simp only [Sum.elim_inr]
    split_ifs with h
    · obtain ⟨s, hs⟩ := eveJumpTime_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.coe_ne_top h.2)
      refine cellAt_nonneg ?_ _ _ _ _
      rw [eveDaughterSize_of_rank hs]
      exact ((discountedJump_pos_iff _ _).mp hs.1).le
    · exact le_rfl

theorem cutEveSidePopulation_eq_pointPopulation (α : ℝ) (e : Path) (ξ : Ulam → Path)
    (ζ : Ulam → ℝ≥0∞) (b t : ℝ≥0) :
    cutEveSidePopulation e (fun j z => pop α z (fun u => ξ (u ++ [j])) (fun u => ζ (u ++ [j]))) b t =
      pointPopulation (cutEveCell α e ξ ζ b t) := by
  classical
  ext S hS
  simp only [cutEveSidePopulation, pointPopulation, Measure.add_apply, Measure.sum_apply _ hS,
    tsum_sum_cases, tsum_eq_single () (fun i hi => (hi (Subsingleton.elim _ _)).elim), ENNReal.tsum_prod']
  have he : liveAtom (max (e (b + t)) 0) = liveAtom (e (b + t)) := by
    by_cases h : 0 < e (b + t)
    · rw [max_eq_left h.le]
    · simp [max_eq_right (not_lt.mp h), liveAtom, h]
  rw [show cutEveCell α e ξ ζ b t (Sum.inl ()) = max (e (b + t)) 0 from rfl, he]
  congr 1
  apply tsum_congr
  intro j
  by_cases hj : (b : ℝ≥0∞) < eveJumpTime e j ∧ eveJumpTime e j ≤ (b + t : ℝ≥0)
  · simp only [ite_eq_left hj, pop_eq_pointPopulation, pointPopulation, Measure.sum_apply _ hS,
      cutEveCell, Sum.elim_inr, cutEveSideCell]
  · simp only [ite_eq_right hj, cutEveCell, Sum.elim_inr, cutEveSideCell]
    simp [liveAtom]

private theorem eveJumpTime_pos' (e : Path) (j : ℕ) : 0 < eveJumpTime e j := by
  by_cases h : eveJumpTime e j = ⊤
  · simp [h]
  obtain ⟨s, hs⟩ := eveJumpTime_ne_top_iff.mp h
  have hp := (discountedJump_pos_iff _ _).mp hs.1
  have hs₀ : 0 < s := pos_of_ne_zero (fun he => by simp only [he, negJump_zero, lt_irrefl] at hp)
  rw [eveJumpTime_of_rank hs]
  exact ENNReal.coe_pos.mpr hs₀

theorem cutEveSidePopulation_zero (α : ℝ) (e : Path) (ξ : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    (t : ℝ≥0) :
    cutEveSidePopulation e (fun j z => pop α z (fun u => ξ (u ++ [j])) (fun u => ζ (u ++ [j]))) 0 t =
      popE α e ξ ζ t := by
  rw [cutEveSidePopulation_eq_pointPopulation, popE_eq_pointPopulation]
  ext S hS
  simp only [pointPopulation, Measure.sum_apply _ hS, tsum_sum_cases,
    tsum_eq_single () (fun i hi => (hi (Subsingleton.elim _ _)).elim), ENNReal.tsum_prod']
  rw [tsum_root_add_rows (fun u => liveAtom (cellAtE α e ξ ζ u t) S), cellAtE_nil]
  have he : liveAtom (max (e t) 0) = liveAtom (e t) := by
    by_cases h : 0 < e t
    · rw [max_eq_left h.le]
    · simp [max_eq_right (not_lt.mp h), liveAtom, h]
  simp only [cutEveCell, Sum.elim_inl, zero_add, he]
  congr 1
  apply tsum_congr
  intro j
  apply tsum_congr
  intro u
  simp only [Sum.elim_inr, cutEveSideCell, zero_add, ENNReal.coe_zero, eveJumpTime_pos', true_and,
    cellAtE_daughter]

private theorem ofReal_abs_sub_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal |a - b| = (ENNReal.ofReal a - ENNReal.ofReal b) +
      (ENNReal.ofReal b - ENNReal.ofReal a) := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub, ← ENNReal.ofReal_sub b ha,
      tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), zero_add]
  · rw [abs_of_nonneg (sub_nonneg.mpr h), ← ENNReal.ofReal_sub a hb,
      tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), add_zero]

private theorem birthWeight_eq_ofReal_pow {z q : ℝ} (hz : 0 ≤ z) (hq : 0 < q) :
    birthWeight q z = ENNReal.ofReal (z ^ q) := by
  rcases hz.eq_or_lt with he | hp
  · simp [← he, birthWeight, Real.zero_rpow hq.ne']
  · exact ite_eq_left hp

/-- Conditional finite-dimensional convergence after deleting the side families
born through a cut, for a fixed càdlàg Eve path. -/
theorem tendsto_integral_cutEve_test {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ω α q : ℝ} (hc : c.IsAdmissible ω) (hq : 0 < q) (hk : c.kappa q ≤ 0)
    (h : IsCellDriving c ξ ζ μ) {e : Path} (he : IsCadlag e)
    {k : ℕ} (s : Fin k → ℝ≥0) (hJ : ∀ i, jumpPowerSum e q (s i + 1 : ℝ≥0) ≠ ⊤)
    {g : (Fin k → ℕ → ℝ) → ℝ} (hg : Measurable g)
    (hgb : ∃ C, ∀ v, |g v| ≤ C)
    (hLip : ∃ L, ∀ v v', (∀ i, Summable fun j => |v i j| ^ q) →
      (∀ i, Summable fun j => |v' i j| ^ q) →
      |g v - g v'| ≤ L * ⨆ i, lqDist q (v i) (v' i)) :
    Tendsto (fun b => ∫ w, g (fun i => rankedAtom
      (cutEveSidePopulation e (fun j z => pop α z (fun u => ξ w (u ++ [j]))
        (fun u => ζ w (u ++ [j]))) b (s i))) ∂μ) (𝓝 0)
      (𝓝 (∫ w, g (fun i => rankedAtom (popE α e (ξ w) (ζ w) (s i))) ∂μ)) := by
  let _ := (h.isDriver []).isProbabilityMeasure
  let Z (b : ℝ≥0) (w : Ω) (i : Fin k) := cutEveCell α e (ξ w) (ζ w) b (s i)
  have hn := fun b w i => cutEveCell_nonneg α e (ξ w) (ζ w) b (s i)
  let E : DLoc := ⟨e, he⟩
  have hZm (b : ℝ≥0) (i : Fin k) (j : EveCellIndex) : Measurable (fun w => Z b w i j) :=
    (measurable_cutEveCell_array α (s i) j).comp
      ((measurable_const (a := E)).prodMk ((measurable_const (a := b)).prodMk (measurable_drivingArray h)))
  have hfin : ∀ᵐ w ∂μ, ∀ i, (∑' j, ENNReal.ofReal (Z 0 w i j ^ q)) ≠ ⊤ := by
    apply ae_all_iff.mpr
    intro i
    have hsub := lintegral_cutEveSideCell_zero_ne_top (α := α) hc hq.le hk h e (s i) (hJ i)
    let W (w : Ω) := ∑' j, ∑' u, birthWeight q (cutEveSideCell α e (ξ w) (ζ w) 0 (s i) j u)
    have hW : Measurable W := Measurable.tsum fun j => Measurable.tsum fun u =>
      (measurable_birthWeight q).comp (hZm 0 i (Sum.inr (j, u)))
    filter_upwards [ae_lt_top hW hsub] with w hw
    rw [tsum_sum_cases, tsum_eq_single () (fun u hu => (hu (Subsingleton.elim _ _)).elim), ENNReal.tsum_prod']
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ?_⟩
    have H (j : ℕ) (u : Ulam) :
        ENNReal.ofReal (Z 0 w i (Sum.inr (j, u)) ^ q) =
          birthWeight q (cutEveSideCell α e (ξ w) (ζ w) 0 (s i) j u) :=
      (birthWeight_eq_ofReal_pow (hn 0 w i (Sum.inr (j, u))) hq).symm
    simp_rw [H]
    exact hw.ne
  have hconv (i : Fin k) : Tendsto (fun b => ∫⁻ w, ∑' j,
      ENNReal.ofReal |Z b w i j ^ q - Z 0 w i j ^ q| ∂μ) (𝓝[>] 0) (𝓝 0) := by
    have hside := tendsto_lintegral_cutEveSideCell_powerDifference (α := α) hc hq hk h e (s i) (hJ i)
    have heq (b : ℝ≥0) (w : Ω) : (∑' j, ENNReal.ofReal |Z b w i j ^ q - Z 0 w i j ^ q|) =
        ENNReal.ofReal |(max (e (b + s i)) 0) ^ q - (max (e (s i)) 0) ^ q| +
          ∑' j, ∑' u, ((birthWeight q (cutEveSideCell α e (ξ w) (ζ w) b (s i) j u) -
            birthWeight q (cutEveSideCell α e (ξ w) (ζ w) 0 (s i) j u)) +
            (birthWeight q (cutEveSideCell α e (ξ w) (ζ w) 0 (s i) j u) -
            birthWeight q (cutEveSideCell α e (ξ w) (ζ w) b (s i) j u))) := by
      rw [tsum_sum_cases, tsum_eq_single () (fun u hu => (hu (Subsingleton.elim _ _)).elim), ENNReal.tsum_prod']
      simp only [Z, cutEveCell, Sum.elim_inl, Sum.elim_inr, zero_add]
      congr 1
      apply tsum_congr
      intro j
      apply tsum_congr
      intro u
      have hb (d : ℝ≥0) : 0 ≤ cutEveSideCell α e (ξ w) (ζ w) d (s i) j u :=
        hn d w i (Sum.inr (j, u))
      rw [ofReal_abs_sub_eq (Real.rpow_nonneg (hb b) _) (Real.rpow_nonneg (hb 0) _),
        ← birthWeight_eq_ofReal_pow (hb b) hq, ← birthWeight_eq_ofReal_pow (hb 0) hq]
    simp_rw [heq, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    have htime : Tendsto (fun b : ℝ≥0 => b + s i) (𝓝[>] 0) (𝓝[>] (s i)) := by
      have hh : Tendsto (fun b : ℝ≥0 => b + s i) (𝓝 0) (𝓝 (0 + s i)) :=
        (continuous_add_const _).continuousAt
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero_add] using hh.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0))] with b hb
      exact lt_add_of_pos_left _ hb
    have hr : Tendsto e (𝓝[>] (s i)) (𝓝 (e (s i))) := he.isRightContinuous _
    have hE := (hr.comp htime).max (tendsto_const_nhds (x := (0 : ℝ)))
    have hpow : Continuous (fun z : ℝ => z ^ q) := Real.continuous_rpow_const hq.le
    have hd := ((hpow.continuousAt.tendsto.comp hE).sub
      (tendsto_const_nhds (x := (max (e (s i)) 0) ^ q))).abs
    have hm := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hd
    simpa only [Function.comp_apply, sub_self, abs_zero, ENNReal.ofReal_zero, zero_add] using hm.add hside
  let X (b : ℝ≥0) := ∫ w, g (fun i => rankedAtom (pointPopulation (Z b w i))) ∂μ
  have H : ContinuousWithinAt X (Ioi 0) 0 :=
    tendsto_integral_rankedTests_of_powerDifference (a := Z) (b := Z 0)
      hq hn (hn 0) hZm (hZm 0) hfin hconv hg hgb hLip
  have H' := continuousWithinAt_Ioi_iff_Ici.mp H
  rw [show Ici (0 : ℝ≥0) = univ from Ici_bot, continuousWithinAt_univ] at H'
  have heX (b : ℝ≥0) : X b = ∫ w, g (fun i => rankedAtom
      (cutEveSidePopulation e (fun j z => pop α z (fun u => ξ w (u ++ [j]))
        (fun u => ζ w (u ++ [j]))) b (s i))) ∂μ := by
    unfold X
    congr 1
    funext w
    congr 1
    funext i
    rw [show pointPopulation (Z b w i) = _ from
      (cutEveSidePopulation_eq_pointPopulation α e (ξ w) (ζ w) b (s i)).symm]
  refine (H'.tendsto.congr fun b => heX b).trans_eq ?_
  simp only [heX, cutEveSidePopulation_zero]

end GrowthFragmentationMartingales.N28
