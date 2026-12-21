/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.FirstPassage
public import GrowthFragmentationMartingales.Proofs.L32.DriverLaw
public import BGW.Probability.KeyRenewal

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

/-- Running supremum including the value at the right endpoint. -/
noncomputable def runningSup (y : Path) (t : ℝ≥0) : ℝ :=
  sSup (y '' Iic t)

theorem isLUB_runningSup {y : Path} (hy : IsCadlag y) (t : ℝ≥0) :
    IsLUB (y '' Iic t) (runningSup y t) := by
  have hc : IsCompact (Iic t) := by
    rw [← Icc_bot]
    exact isCompact_Icc
  exact isLUB_csSup ⟨y t, mem_image_of_mem y le_rfl⟩
    (isBounded_image_of_isCadlag_of_isCompact hy hc).bddAbove

/-- A closed set containing zero and the passage heights at a dense set of positive levels
contains every running supremum. -/
theorem runningSup_mem_of_passage {y : Path} {G : Set ℝ} (hy : IsCadlag y)
    (hy0 : y 0 = 0) (hG : IsClosed G) (hG0 : 0 ∈ G)
    (hdense : ∀ a b : ℝ, 0 ≤ a → a < b → ∃ r ∈ Ioo a b,
      y (upperPassage r y).toNNReal ∈ G) (t : ℝ≥0) :
    runningSup y t ∈ G := by
  let M := runningSup y t
  have hM := isLUB_runningSup hy t
  have hM0 : 0 ≤ M := by
    rw [← hy0]
    exact hM.1 (mem_image_of_mem y (show (0 : ℝ≥0) ≤ t from zero_le))
  by_cases h : M = 0
  · change M ∈ G
    rwa [h]
  have hpos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm h)
  rw [← hG.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨r, hr, hgood⟩ := hdense (max 0 (M - ε)) M (le_max_left _ _)
    (max_lt hpos (sub_lt_self _ hε))
  obtain ⟨_, ⟨s, hs, rfl⟩, hcross⟩ := (lt_isLUB_iff hM).mp hr.2
  have hτ : upperPassage r y ≤ (t : ℝ≥0∞) :=
    (upperPassage_le_of_lt hcross).trans (ENNReal.coe_le_coe.mpr hs)
  have hfin : upperPassage r y < ⊤ := hτ.trans_lt ENNReal.coe_lt_top
  have htime : (upperPassage r y).toNNReal ≤ t := by
    rwa [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin.ne]
  have hheight : y (upperPassage r y).toNNReal ≤ M := hM.1 (mem_image_of_mem y htime)
  refine ⟨_, hgood, ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hheight)]
  have hlevel := level_le_at_upperPassage hy hfin
  have hlower := (le_max_right 0 (M - ε)).trans_lt hr.1
  change M - y (upperPassage r y).toNNReal < ε
  linarith

/-- A sampling level charging every positive interval detects membership of all running
suprema in a closed set containing zero. -/
theorem ae_runningSup_mem_of_ae_passage {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ν : Measure ℝ} [SFinite ν] {y : Ω → Path} {G : Set ℝ}
    (hy : ∀ w, IsCadlag (y w)) (hy0 : ∀ w, y w 0 = 0)
    (hG : IsClosed G) (hG0 : 0 ∈ G)
    (hν : ∀ a b : ℝ, 0 ≤ a → a < b → 0 < ν (Ioo a b))
    (hpass : ∀ᵐ p ∂μ.prod ν, y p.1 (upperPassage p.2 (y p.1)).toNNReal ∈ G) :
    ∀ᵐ w ∂μ, ∀ t, runningSup (y w) t ∈ G := by
  filter_upwards [Measure.ae_ae_of_ae_prod hpass] with w hw
  apply runningSup_mem_of_passage (hy w) (hy0 w) hG hG0
  intro a b ha hab
  by_contra! h
  have hn : ∀ᵐ r ∂ν, r ∉ Ioo a b := hw.mono fun r hr hmem => h r hmem hr
  exact (hν a b ha hab).ne' (measure_eq_zero_iff_ae_notMem.mpr hn)

/-- If the running suprema before and after the shift lie in a subgroup, the shift
height belongs to the subgroup once the path exceeds its pre-shift supremum. -/
theorem mem_subgroup_of_runningSup {y : Path} {s : ℝ≥0} {G : AddSubgroup ℝ}
    (hy : IsCadlag y) (hy' : IsCadlag (fun u => y (s + u) - y s))
    (hdrift : Tendsto y atTop atTop)
    (hG : ∀ t, runningSup y t ∈ G)
    (hG' : ∀ t, runningSup (fun u => y (s + u) - y s) t ∈ G) :
    y s ∈ G := by
  obtain ⟨t, hst, ht⟩ := ((eventually_ge_atTop s).and
    (hdrift.eventually_gt_atTop (runningSup y s))).exists
  let u := t - s
  have hsu : s + u = t := add_tsub_cancel_of_le hst
  let K := runningSup (fun v => y (s + v) - y s) u
  have hK := isLUB_runningSup hy' u
  have hKs : y t - y s ≤ K := hsu ▸ hK.1 (mem_image_of_mem _ (show u ∈ Iic u from le_rfl))
  have he : runningSup y t = K + y s := by
    refine (isLUB_runningSup hy t).unique ⟨?_, ?_⟩
    · rintro x ⟨v, hv, rfl⟩
      change v ≤ t at hv
      by_cases hvs : v ≤ s
      · have hb := (isLUB_runningSup hy s).1 (mem_image_of_mem _ hvs)
        linarith
      · have hsv : s + (v - s) = v := add_tsub_cancel_of_le (le_of_not_ge hvs)
        have hvu : v - s ≤ u := tsub_le_tsub_right hv s
        have hk := hK.1 (mem_image_of_mem (fun v => y (s + v) - y s) hvu)
        rw [hsv] at hk
        linarith
    · intro b hb
      have hk : K ≤ b - y s := hK.2 (by
        rintro x ⟨v, hv, rfl⟩
        change v ≤ u at hv
        have hvt : s + v ≤ t := by
          rw [← hsu]
          gcongr
        exact sub_le_sub_right (hb (mem_image_of_mem y hvt)) _)
      linarith
  have hg := G.sub_mem (hG t) (hG' u)
  change runningSup y t - K ∈ G at hg
  rw [he, add_sub_cancel_left] at hg
  exact hg

private theorem driver_dloc_law_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {y y' : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (hy' : IsDriver c y' ζ μ) :
    μ.map (N4.driverPath hy) = μ.map (N4.driverPath hy') := by
  have he : (inferInstance : MeasurableSpace DLoc) =
      MeasurableSpace.comap (fun f : DLoc => f.1) (inferInstance : MeasurableSpace Path) := by
    change (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) =
      MeasurableSpace.comap (fun f : DLoc => f.1)
        (⨆ t : ℝ≥0, MeasurableSpace.comap (fun f : Path => f t) inferInstance)
    rw [MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]
    rfl
  ext S hS
  have hm := N4.measurable_driverPath hy
  have hm' := N4.measurable_driverPath hy'
  rw [Measure.map_apply hm hS, Measure.map_apply hm' hS]
  have hS' := Eq.mp (congrArg (fun m => @MeasurableSet DLoc m S) he) hS
  obtain ⟨T, hT, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS'
  change μ (y ⁻¹' T) = μ (y' ⁻¹' T)
  rw [← Measure.map_apply (measurable_pi_iff.mpr hy.measurable) hT,
    ← Measure.map_apply (measurable_pi_iff.mpr hy'.measurable) hT, N6.driverPathLaw_eq hy hy']

/-- For an unkilled driver drifting to infinity, a first-passage height at an independent
level charging every positive interval can be lattice only if the driver is lattice. -/
theorem isLatticeProcess_of_passage_height {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {ν : Measure ℝ} [SFinite ν]
    {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver c y ζ μ)
    (hdrift : ∀ᵐ w ∂μ, Tendsto (y w) atTop atTop)
    (hν : ∀ a b : ℝ, 0 ≤ a → a < b → 0 < ν (Ioo a b))
    {h : ℝ} (hh : 0 < h)
    (hpass : ∀ᵐ p ∂μ.prod ν, ∃ n : ℤ, y p.1 (upperPassage p.2 (y p.1)).toNNReal = n * h) :
    IsLatticeProcess y μ := by
  let G := AddSubgroup.zmultiples h
  have hg : ∀ x : ℝ, x ∈ G ↔ ∃ n : ℤ, x = n * h := by
    intro x
    simp only [G, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
    exact exists_congr fun _ => eq_comm
  have hG : IsClosed (G : Set ℝ) := by
    have he : (G : Set ℝ) = (fun x : ℝ => x * h) '' range (fun n : ℤ => (n : ℝ)) := by
      ext x
      simp only [SetLike.mem_coe, hg, mem_image, mem_range, exists_exists_eq_and]
      exact exists_congr fun _ => eq_comm
    rw [he]
    exact (Homeomorph.mulRight₀ h hh.ne').isClosedMap _ Real.isClosed_range_intCast
  let P (p : DLoc × ℝ) : Prop :=
    p.1.1 (upperPassage p.2 p.1.1).toNNReal ∈ G
  have hmP : MeasurableSet {p | P p} := by
    apply hG.measurableSet.preimage
    exact DLoc.measurable_eval₂.comp (measurable_fst.prodMk
      (ENNReal.measurable_toNNReal.comp (measurable_upperPassage measurable_snd
        (fun t => (DLoc.measurable_eval t).comp measurable_fst) fun p => p.1.2)))
  have hp : ∀ᵐ p ∂μ.prod ν, y p.1 (upperPassage p.2 (y p.1)).toNNReal ∈ G :=
    hpass.mono fun _ hw => (hg _).mpr hw
  have hs (s : ℝ≥0) : ∀ᵐ w ∂μ, y w s ∈ G := by
    let hy' := N4.isDriver_shift hy s
    have ht (hη : IsDriver c (fun w u => y w (s + u) - y w s) ζ μ) :
        ∀ᵐ p ∂μ.prod ν, P (Prod.map (N4.driverPath hη) id p) := by
      apply (ae_map_iff ((N4.measurable_driverPath hη).prodMap measurable_id).aemeasurable hmP).mp
      rw [← Measure.map_prod_map μ ν (N4.measurable_driverPath hη) measurable_id,
        ← driver_dloc_law_eq hy hη,
        Measure.map_prod_map μ ν (N4.measurable_driverPath hy) measurable_id]
      exact (ae_map_iff ((N4.measurable_driverPath hy).prodMap measurable_id).aemeasurable hmP).mpr hp
    filter_upwards [hdrift, ae_runningSup_mem_of_ae_passage hy.cadlag hy.zero hG G.zero_mem hν hp,
      ae_runningSup_mem_of_ae_passage hy'.cadlag hy'.zero hG G.zero_mem hν (ht hy')] with w hω h₁ h₂
    exact mem_subgroup_of_runningSup (hy.cadlag w) (hy'.cadlag w) hω h₁ h₂
  refine ⟨h, hh, ?_⟩
  have hrat := ae_all_iff.mpr (fun q : ℚ => hs (Real.toNNReal q))
  filter_upwards [hrat] with w hw t
  apply (hg _).mp
  by_contra ht
  have hopen : (G : Set ℝ)ᶜ ∈ 𝓝 (y w t) := hG.isOpen_compl.mem_nhds ht
  have hn := (continuousWithinAt_Ioi_iff_Ici.mp ((hy.cadlag w).isRightContinuous t)).tendsto hopen
  obtain ⟨b, hb, hsub⟩ := (nhdsGE_basis_of_exists_gt (exists_gt t)).mem_iff.mp hn
  obtain ⟨q, _, htq, hqb⟩ := (NNReal.lt_iff_exists_rat_btwn t b).mp hb
  exact hsub ⟨htq.le, hqb⟩ (hw q)

/-- The non-lattice assumption on the driver supplies the arithmetic hypothesis of the
key renewal theorem for the positive passage heights. -/
theorem passageHeight_isNonLattice {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {ν : Measure ℝ} [SFinite ν]
    {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver c y ζ μ)
    (hdrift : ∀ᵐ w ∂μ, Tendsto (y w) atTop atTop)
    (hν : ∀ a b : ℝ, 0 ≤ a → a < b → 0 < ν (Ioo a b))
    (hlat : ¬ IsLatticeProcess y μ) :
    BGW.Probability.IsNonLattice
      ((μ.prod ν).map (fun p => y p.1 (upperPassage p.2 (y p.1)).toNNReal)) := by
  let H (p : Ω × ℝ) := y p.1 (upperPassage p.2 (y p.1)).toNNReal
  have hm : Measurable H :=
    DLoc.measurable_eval₂.comp (((N4.measurable_driverPath hy).comp measurable_fst).prodMk
      (ENNReal.measurable_toNNReal.comp (measurable_upperPassage measurable_snd
        (fun t => (hy.measurable t).comp measurable_fst) fun p => hy.cadlag p.1)))
  intro h hh
  by_contra! hz
  have hzero : (μ.prod ν).map H (BGW.Probability.scaledNats h)ᶜ = 0 := nonpos_iff_eq_zero.mp hz
  have hgrid : MeasurableSet (BGW.Probability.scaledNats h) :=
    (countable_range _).measurableSet
  rw [Measure.map_apply hm hgrid.compl, measure_eq_zero_iff_ae_notMem] at hzero
  apply hlat (isLatticeProcess_of_passage_height hy hdrift hν hh ?_)
  filter_upwards [hzero] with p hp
  have hmem : H p ∈ BGW.Probability.scaledNats h := by simpa using hp
  obtain ⟨n, hn⟩ := hmem
  exact ⟨(n : ℤ), by simpa using hn.symm⟩

end GrowthFragmentationMartingales.N17
