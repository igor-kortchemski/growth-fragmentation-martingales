/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.TaggedMeasurable
public import GrowthFragmentationMartingales.Proofs.T42.TaggedPath
public import GrowthFragmentationMartingales.Proofs.P22.CellAdapted
public import GrowthFragmentationMartingales.Proofs.T33.ShiftedLaw
public import PlanarMapsGrowthFragmentations.Paths.LawRepresentation

public section

open Set Filter MeasureTheory ProbabilityTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

/-- The spatial projection of a marked driver has the shifted
characteristics and infinite killing time. -/
theorem isDriver_of_markedDriver {c d : Characteristics} {r : ℝ} (hr : c.kappa r = 0)
    (hd : d.IsShiftOf c r) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {y : Ω → Path} {N : Ω → ℝ≥0 → ℕ} (h : IsMarkedDriver c r y N μ) :
    IsDriver d y (fun _ => ⊤) μ := by
  let : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hk := N13.killing_eq_zero_of_shift hr hd
  refine ⟨inferInstance,h.measurable,measurable_const,h.cadlag,h.zero,?_,?_,?_,?_⟩
  · intro n u hu
    exact (h.indep n u hu).comp (fun (_ : Fin n) (x : ℝ × ℝ) => x.1) (fun _ => measurable_fst)
  · intro s t hst q hq hfin
    have H := h.transform s t hst q hq (by rw [← hd q hq]; exact hfin) 1 zero_le_one le_rfl
    simpa [mgf,hk,hd q hq] using H
  · exact indepFun_const_left (⊤ : ℝ≥0∞) y
  · intro t
    simp [hk]

private theorem cellProcess_rightContinuous {α x : ℝ} {y : Path} {ζ : ℝ≥0∞}
    (hy : IsCadlag y) (t : ℝ≥0) : ContinuousWithinAt (cellProcess α x y ζ) (Ioi t) t := by
  by_cases hx : 0 < x
  · let d := N5.clockScale α x
    have hd := N5.clockScale_pos (α := α) hx
    by_cases h : ((d*t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ζ
    · obtain ⟨r,hr,hR⟩ := exists_between h
      have hRtop : r ≠ ⊤ := ne_of_lt (hR.trans_le le_top)
      let T := r.toNNReal / d
      have hclock : d*T = r.toNNReal := mul_div_cancel₀ _ hd.ne'
      have htT : t < T := by
        apply (lt_div_iff₀ hd).mpr
        rw [mul_comm]
        exact ENNReal.coe_lt_coe.mp (by rwa [ENNReal.coe_toNNReal hRtop])
      have hpos : 0 < cellProcess α x y ζ T := (N5.cellProcess_pos_iff hy hx T).mpr (by
        change ((d*T : ℝ≥0) : ℝ≥0∞) < _
        rwa [hclock,ENNReal.coe_toNNReal hRtop])
      have H := ((N5.isCadlag_cellProcess_stop hy hx hpos).isRightContinuous t).tendsto
      rw [min_eq_left htT.le] at H
      apply H.congr'
      filter_upwards [(eventually_lt_nhds htT).filter_mono (nhdsWithin_le_nhds : 𝓝[Ioi t] t ≤ 𝓝 t)] with s hs
      rw [min_eq_left hs.le]
    · have hzero (s : ℝ≥0) (hs : t ≤ s) : cellProcess α x y ζ s = 0 := by
        rw [N5.cellProcess_eq_inverse hy hx,ite_eq_right]
        exact fun H => h ((ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left hs hd.le)).trans_lt H)
      change Tendsto _ _ (𝓝 (cellProcess α x y ζ t))
      rw [hzero t le_rfl]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hzero s hs.le).symm
  · have he : cellProcess α x y ζ = fun _ => 0 := by
      funext s
      simp [cellProcess,hx]
    rw [he]
    exact continuousWithinAt_const

private theorem cellAt_rightContinuous {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    (hy : ∀ u, IsCadlag (y u)) (u : Ulam) (t : ℝ≥0) :
    ContinuousWithinAt (cellAt α x y ζ u) (Ioi t) t := by
  let b := birthTime α x y ζ u
  have hc (s : ℝ≥0) : ContinuousWithinAt (cell α x y ζ u) (Ioi s) s := by
    cases u <;> exact cellProcess_rightContinuous (hy _) s
  by_cases h : b ≤ (t : ℝ≥0∞)
  · have hb : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h
    have hbt : b.toNNReal ≤ t := ENNReal.coe_le_coe.mp (by rwa [ENNReal.coe_toNNReal hb])
    have hsub : Continuous (fun s : ℝ≥0 => s-b.toNNReal) :=
      continuous_id.sub continuous_const
    have H := (hc (t-b.toNNReal)).comp (f := fun s : ℝ≥0 => s-b.toNNReal) (s := Ioi t)
      hsub.continuousWithinAt
      (fun s hs => (tsub_lt_tsub_iff_right hbt).mpr hs)
    have hval (s : ℝ≥0) (hs : t ≤ s) :
        cellAt α x y ζ u s = cell α x y ζ u (s-b.toNNReal) :=
      ite_eq_left (h.trans (ENNReal.coe_le_coe.mpr hs))
    change Tendsto _ _ (𝓝 (cellAt α x y ζ u t))
    rw [hval t le_rfl]
    apply H.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hval s hs.le).symm
  · have hcont : Continuous fun s : ℝ≥0 => (s : ℝ≥0∞) := ENNReal.continuous_coe
    have hs := (hcont.tendsto t).eventually_lt_const (lt_of_not_ge h)
    change Tendsto _ _ (𝓝 (cellAt α x y ζ u t))
    rw [show cellAt α x y ζ u t = 0 from ite_eq_right h]
    apply tendsto_const_nhds.congr'
    filter_upwards [hs.filter_mono (nhdsWithin_le_nhds : 𝓝[Ioi t] t ≤ 𝓝 t)] with s hS
    exact (show cellAt α x y ζ u s = 0 from ite_eq_right hS.not_ge).symm

/-- At every time the tagged mass is right-continuous. This fact does
not require a left limit at the accumulation of ancestral birth times. -/
theorem taggedMass_rightContinuous {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    (hy : ∀ u, IsCadlag (y u)) (l : ℕ → ℕ) (t : ℝ≥0) :
    ContinuousWithinAt (fun s => (taggedPath α x y ζ l s).1) (Ioi t) t := by
  by_cases ht : (t : ℝ≥0∞) < leafBirthTime α x y ζ l
  · obtain ⟨k,hk,hkn⟩ := N21.exists_birthInterval_of_lt_leafBirthTime ht
    have H := (cellAt_rightContinuous (α := α) (x := x) (ζ := ζ) hy (leafAncestor l k) t).tendsto
    change Tendsto _ _ (𝓝 (taggedPath α x y ζ l t).1)
    rw [N21.taggedPath_eq_of_birthInterval hk hkn]
    have hcont : Continuous fun s : ℝ≥0 => (s : ℝ≥0∞) := ENNReal.continuous_coe
    have hnear := (hcont.tendsto t).eventually_lt_const hkn
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin,hnear.filter_mono (nhdsWithin_le_nhds : 𝓝[Ioi t] t ≤ 𝓝 t)]
      with s hs hn
    rw [N21.taggedPath_eq_of_birthInterval (hk.trans (ENNReal.coe_le_coe.mpr hs.le)) hn]
  · have hval (s : ℝ≥0) (hs : t ≤ s) : (taggedPath α x y ζ l s).1 = 0 := by
      unfold taggedPath
      rw [ite_eq_right (not_lt_of_ge ((le_of_not_gt ht).trans (ENNReal.coe_le_coe.mpr hs)))]
    change Tendsto _ _ (𝓝 (taggedPath α x y ζ l t).1)
    rw [hval t le_rfl]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hval s hs.le).symm

/-- Equality in law on the evaluation space transfers càdlàg regularity
to a right-continuous version. -/
theorem aePath_of_map_eq_of_rightContinuous
    {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    {μ : Measure Ω} {ν : Measure V} {Y : Ω → Path} {Z : V → Path}
    (hY : Measurable Y) (hZ : AEPath ν Z)
    (hr : ∀ᵐ w ∂μ, ∀ t, ContinuousWithinAt (Y w) (Ioi t) t)
    (hlaw : μ.map Y = ν.map Z) : AEPath μ Y := by
  refine ⟨fun t => ((measurable_pi_apply t).comp hY).aemeasurable,?_⟩
  let rat : Path → ℚ → ℝ := CadlagPath.evalRat
  let S := range (fun x : CadlagPath ℝ => CadlagPath.evalRat x)
  have hS : MeasurableSet S := CadlagPath.measurableEmbedding_evalRat.measurableSet_range
  have hz : ∀ᵐ w ∂ν, rat (Z w) ∈ S := hZ.2.mono fun w hw => ⟨⟨Z w,hw⟩,rfl⟩
  have hRat : Measurable rat := CadlagPath.measurable_evalRat
  have hYrat : ∀ᵐ w ∂μ, rat (Y w) ∈ S := by
    have hT : MeasurableSet (rat ⁻¹' S) := hRat hS
    have H : ∀ᵐ z ∂ν.map Z, z ∈ rat ⁻¹' S :=
      (ae_map_iff hZ.aemeasurable hT).mpr hz
    exact ae_of_ae_map hY.aemeasurable (hlaw.symm ▸ H)
  filter_upwards [hr,hYrat] with w hw ⟨p,hp⟩
  have he : Y w = (p : Path) := by
    funext t
    let R : Set ℝ≥0 := range fun q : ℚ => Real.toNNReal q
    have hne : (𝓝[>] t ⊓ 𝓟 R).NeBot := by
      refine inf_principal_neBot_iff.2 fun U hU => ?_
      obtain ⟨u,_,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
      obtain ⟨q,_,h1,h2⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 ‹t < u›
      exact ⟨_,hsub ⟨h1,h2⟩,q,rfl⟩
    refine tendsto_nhds_unique ((hw t).tendsto.mono_left (inf_le_left (b := 𝓟 R)))
      (((p.isCadlag.isRightContinuous t).tendsto.mono_left (inf_le_left (b := 𝓟 R))).congr' ?_)
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with s hs
    obtain ⟨q,rfl⟩ := hs
    exact congrFun hp q
  exact he.symm ▸ p.isCadlag

/-- A section of a law on the evaluation space gives the same
Skorokhod limit once the section is right-continuous. -/
theorem tendstoInLaw_of_rightContinuous_map_eq
    {V Ω Ω' : Type*} [MeasurableSpace V] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : ℕ → Measure V} {ν : Measure Ω} {ν' : Measure Ω'}
    {Y : ℕ → V → Path} {Z : Ω → Path} {Z' : Ω' → Path}
    (h : TendstoInLaw atTop μ Y ν Z)
    (hm : Measurable Z') (hr : ∀ᵐ w ∂ν', ∀ t, ContinuousWithinAt (Z' w) (Ioi t) t)
    (hlaw : ν'.map Z' = ν.map Z) :
    TendstoInLaw atTop μ Y ν' Z' := by
  have H := aePath_of_map_eq_of_rightContinuous hm h.aePath_limit hr hlaw
  refine ⟨h.1,⟨H.1,aemeasurable_const⟩,h.2.2.1,H.2,?_⟩
  intro F hF hb hc
  let G (z : Path) := F (z,())
  have hG : Measurable G := hF.comp (measurable_id.prodMk measurable_const)
  have he : (∫ w, F (Z' w,()) ∂ν') = ∫ w, F (Z w,()) ∂ν := by
    change (∫ w, G (Z' w) ∂ν') = ∫ w, G (Z w) ∂ν
    rw [← integral_map hm.aemeasurable hG.aestronglyMeasurable,hlaw,
      integral_map h.aePath_limit.aemeasurable hG.aestronglyMeasurable]
  rw [he]
  exact h.2.2.2.2 F hF hb hc

end GrowthFragmentationMartingales.T68
