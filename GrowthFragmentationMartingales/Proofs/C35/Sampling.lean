/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T33.SwitchLaw

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Topology Pointwise

namespace GrowthFragmentationMartingales.N22

open N13 BGW.Skorokhod

private theorem switchTimeLaw_Ioc_pos {a : ℝ} (ha : a < 0) {s t : ℝ≥0} (hst : s < t) :
    0 < switchTimeLaw a (Ioc s t) := by
  let _ := isProbabilityMeasure_switchTimeLaw ha
  have he : Ioi s \ Ioi t = Ioc s t := by ext u; simp [and_comm]
  rw [← he, measure_sdiff (Ioi_subset_Ioi hst.le) measurableSet_Ioi.nullMeasurableSet
    (measure_ne_top _ _), switchTimeLaw_Ioi ha, switchTimeLaw_Ioi ha]
  exact tsub_pos_of_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_pos _).le |>.2
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_right (by exact_mod_cast hst) ha)))

private theorem measurable_sampledDriver {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {c : Characteristics} {η : Ω → Path} {l : Ω → ℝ≥0∞}
    (hη : IsDriver c η l ν) : Measurable (fun p : Ω × ℝ≥0 => η p.1 p.2) :=
  DLoc.measurable_eval₂.comp (((N4.measurable_driverPath hη).comp measurable_fst).prodMk measurable_snd)

/-- A càdlàg driver sampled at an independent exponential time belongs to a closed set
almost surely exactly when its entire path belongs to the set almost surely. -/
theorem ae_forall_mem_iff_ae_sampled_mem {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {c : Characteristics} {η : Ω → Path} {l : Ω → ℝ≥0∞}
    (hη : IsDriver c η l ν) {a : ℝ} (ha : a < 0) {S : Set ℝ} (hS : IsClosed S) :
    (∀ᵐ v ∂ν, ∀ t, η v t ∈ S) ↔
      ∀ᵐ p ∂ν.prod (switchTimeLaw a), η p.1 p.2 ∈ S := by
  let _ : IsProbabilityMeasure ν := hη.isProbabilityMeasure
  let _ := isProbabilityMeasure_switchTimeLaw ha
  rw [Measure.ae_prod_iff_ae_ae (hS.measurableSet.preimage (measurable_sampledDriver hη))]
  constructor
  · intro h
    exact h.mono fun _ hv => ae_of_all _ hv
  · intro h
    filter_upwards [h] with v hv
    intro t
    by_contra ht
    have hmem : {u | η v u ∈ Sᶜ} ∈ 𝓝[>] t :=
      (hη.cadlag v).isRightContinuous t (hS.isOpen_compl.mem_nhds ht)
    obtain ⟨u, htu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hmem
    obtain ⟨b, htb, hbu⟩ := exists_between (α := ℝ≥0) htu
    have hnull := ae_iff.mp hv
    exact (switchTimeLaw_Ioc_pos ha htb).ne'
      (measure_mono_null (fun _ hs => hu ⟨hs.1, hs.2.trans_lt hbu⟩) hnull)

/-- A non-lattice driver remains non-arithmetic when sampled at an independent exponential
time. The excluded grids are signed integer lattices, as required for signed increments. -/
theorem sampledDriver_compl_lattice_pos {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {c : Characteristics} {η : Ω → Path} {l : Ω → ℝ≥0∞}
    (hη : IsDriver c η l ν) (hnon : ¬ IsLatticeProcess η ν)
    {a : ℝ} (ha : a < 0) {b : ℝ} (hb : 0 < b) :
    0 < ((ν.prod (switchTimeLaw a)).map (fun p : Ω × ℝ≥0 => η p.1 p.2))
      (range (fun n : ℤ => (n : ℝ) * b))ᶜ := by
  let S := range (fun n : ℤ => (n : ℝ) * b)
  have hc : IsClosed S := by
    have he : S = b • range ((↑) : ℤ → ℝ) := by
      ext z
      simp only [S, Set.mem_smul_set, Set.mem_range, smul_eq_mul]
      aesop (add simp [mul_comm])
    rw [he]
    exact Real.isClosed_range_intCast.smul_of_ne_zero hb.ne'
  by_contra! h
  have hzero := nonpos_iff_eq_zero.mp h
  have hs : ∀ᵐ z ∂(ν.prod (switchTimeLaw a)).map (fun p : Ω × ℝ≥0 => η p.1 p.2), z ∈ S :=
    ae_iff.mpr hzero
  have hs' := (ae_map_iff (measurable_sampledDriver hη).aemeasurable hc.measurableSet).mp hs
  exact hnon ⟨b, hb, ((ae_forall_mem_iff_ae_sampled_mem hη ha hc).mpr hs').mono
    fun _ hv t => let ⟨n, hn⟩ := hv t; ⟨n, hn.symm⟩⟩

end GrowthFragmentationMartingales.N22
