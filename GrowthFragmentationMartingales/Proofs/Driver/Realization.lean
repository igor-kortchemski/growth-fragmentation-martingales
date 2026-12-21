/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.CellSystem
public import BGW.Probability.Levy.CadlagLaw
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.InfinitePi

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open BGW.Skorokhod

namespace GrowthFragmentationMartingales

namespace N1

/-- A lifetime law with the desired survival function, also at rate zero. -/
theorem exists_lifetime (k : ℝ≥0) :
    ∃ ν : ProbabilityMeasure ℝ≥0∞, ∀ t : ℝ≥0,
      (ν : Measure ℝ≥0∞) (Ioi (t : ℝ≥0∞)) =
        ENNReal.ofReal (Real.exp (-((k : ℝ) * t))) := by
  by_cases hk : k = 0
  · subst k
    exact ⟨⟨Measure.dirac ⊤, inferInstance⟩, fun t => by
      simp [Measure.dirac_apply' _ measurableSet_Ioi]⟩
  have hk' : 0 < (k : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero hk)
  let μ := expMeasure k
  let : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure hk'
  let f : ℝ → ℝ≥0∞ := ENNReal.ofReal
  have hf : Measurable f := ENNReal.measurable_ofReal
  refine ⟨⟨μ.map f, inferInstance⟩, fun t => ?_⟩
  change μ.map f (Ioi (t : ℝ≥0∞)) = _
  rw [Measure.map_apply hf measurableSet_Ioi]
  have hpre : f ⁻¹' Ioi (t : ℝ≥0∞) = Ioi (t : ℝ) := by
    ext x
    change (↑t : ℝ≥0∞) < ENNReal.ofReal x ↔ (t : ℝ) < x
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.coe_nonneg]
  rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  congr 1
  change μ.real (Ioi (t : ℝ)) = _
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    cdf_expMeasure_eq hk', ite_eq_left t.coe_nonneg]
  ring

private theorem indepIncrements_comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {f : Ω' → Ω} (hf : MeasurePreserving f ν μ)
    {ξ : Ω → Path} (hm : ∀ t, Measurable (ξ · t))
    (hξ : HasIndepIncrements (fun t ω => ξ ω t) μ) :
    HasIndepIncrements (fun t ω => ξ (f ω) t) ν := by
  have : IsProbabilityMeasure μ :=
    (hξ 0 (fun _ => 0) monotone_const).isProbabilityMeasure
  have : IsProbabilityMeasure ν := by
    rw [← Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable, hf.map_eq]
    infer_instance
  intro n t ht
  let Z (i : Fin n) (ω : Ω) := ξ ω (t i.succ) - ξ ω (t i.castSucc)
  have hZ (i : Fin n) : Measurable (Z i) := (hm _).sub (hm _)
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((hZ i).comp hf.measurable).aemeasurable)).2
  change ν.map ((fun ω i => Z i ω) ∘ f) = Measure.pi (fun i => ν.map (Z i ∘ f))
  simp_rw [← Measure.map_map (hZ _) hf.measurable, hf.map_eq]
  rw [← Measure.map_map (Measurable.of_eval hZ) hf.measurable, hf.map_eq]
  exact (hξ n t ht).map_fun_eq_pi_map (fun i => (hZ i).aemeasurable)

/-- Pulling a driver back by a measure-preserving map preserves its defining properties. -/
theorem driver_comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {f : Ω' → Ω} (hf : MeasurePreserving f ν μ)
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} (h : IsDriver c ξ ζ μ) :
    IsDriver c (ξ ∘ f) (ζ ∘ f) ν := by
  let := h.isProbabilityMeasure
  have : IsProbabilityMeasure ν := by
    rw [← Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable, hf.map_eq]
    infer_instance
  have hξ : Measurable ξ := Measurable.of_eval h.measurable
  refine ⟨inferInstance, fun t => (h.measurable t).comp hf.measurable,
    h.measurable_lifetime.comp hf.measurable, fun ω => h.cadlag _,
    fun ω => h.zero _, indepIncrements_comp hf h.measurable h.indep, ?_, ?_, ?_⟩
  · intro s t hst q hq hfin
    change mgf ((fun ω => ξ ω t - ξ ω s) ∘ f) ν q = _
    rw [← mgf_map hf.measurable.aemeasurable (by exact
      ((measurable_const.mul ((h.measurable t).sub (h.measurable s))).exp).aestronglyMeasurable),
      hf.map_eq]
    exact h.laplace s t hst q hq hfin
  · apply (indepFun_iff_map_prod_eq_prod_map_map
      (h.measurable_lifetime.comp hf.measurable).aemeasurable
      (hξ.comp hf.measurable).aemeasurable).2
    change ν.map ((fun ω => (ζ ω, ξ ω)) ∘ f) =
      (ν.map (ζ ∘ f)).prod (ν.map (ξ ∘ f))
    rw [← Measure.map_map (h.measurable_lifetime.prodMk hξ) hf.measurable,
      ← Measure.map_map h.measurable_lifetime hf.measurable,
      ← Measure.map_map hξ hf.measurable, hf.map_eq]
    exact h.indepFun_lifetime.map_prod_eq_prod_map_map
      h.measurable_lifetime.aemeasurable hξ.aemeasurable
  · intro t
    change ν (f ⁻¹' (ζ ⁻¹' Ioi (t : ℝ≥0∞))) = _
    rw [← Measure.map_apply hf.measurable (h.measurable_lifetime measurableSet_Ioi), hf.map_eq]
    exact h.lifetime_gt t

/-- Realize a convolution semigroup satisfying the moment identities as a single driver. -/
theorem driver_of_semigroup (c : Characteristics) (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (hzero : (ν 0 : Measure ℝ) = Measure.dirac 0)
    (hadd : ∀ s t, (ν (s + t) : Measure ℝ) =
      ((ν s : Measure ℝ).prod (ν t : Measure ℝ)).map (fun p => p.1 + p.2))
    (hcont : Continuous ν)
    (hmom : ∀ t q, 0 ≤ q → c.Psi q ≠ ⊤ →
      mgf id (ν t : Measure ℝ) q = Real.exp ((t : ℝ) * ((c.Psi q).toReal + c.killing))) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (ξ : Ω → Path)
      (ζ : Ω → ℝ≥0∞), IsDriver c ξ ζ μ := by
  obtain ⟨μ, _, hind, hinc⟩ := BGW.Probability.Levy.exists_cadlag_convolution_law ν hzero hadd hcont
  obtain ⟨life, hlife⟩ := exists_lifetime c.killing
  let ξ (p : DLoc × ℝ≥0∞) (t : ℝ≥0) := p.1.1 t - p.1.1 0
  have hm (t : ℝ≥0) : Measurable (fun p : DLoc => p.1 t) := DLoc.measurable_eval t
  have hp := measurePreserving_fst (μ := (μ : Measure DLoc)) (ν := (life : Measure ℝ≥0∞))
  refine ⟨DLoc × ℝ≥0∞, inferInstance, (μ : Measure DLoc).prod (life : Measure ℝ≥0∞),
    ξ, Prod.snd, ⟨inferInstance, fun t => ((hm t).sub (hm 0)).comp measurable_fst,
      measurable_snd, ?_, fun p => sub_self _, ?_, ?_, ?_, ?_⟩⟩
  · intro p
    exact p.1.2.sub IsCadlag.const
  · intro n t ht
    simpa only [ξ, sub_sub_sub_cancel_right] using
      indepIncrements_comp hp hm hind n t ht
  · intro s t hst q hq hfin
    let Δ (p : DLoc) := p.1 t - p.1 s
    simp only [ξ, sub_sub_sub_cancel_right]
    change mgf (Δ ∘ Prod.fst) _ q = _
    rw [← mgf_map hp.measurable.aemeasurable (by exact
      ((measurable_const.mul ((hm t).sub (hm s))).exp).aestronglyMeasurable), hp.map_eq,
      ← mgf_id_map (show Measurable Δ from (hm t).sub (hm s)).aemeasurable]
    rw [show (μ : Measure DLoc).map Δ = (ν (t - s) : Measure ℝ) from hinc s t hst]
    simpa only [NNReal.coe_sub hst] using hmom (t - s) q hq hfin
  · exact (indepFun_prod (μ := (μ : Measure DLoc)) (ν := (life : Measure ℝ≥0∞))
      (Measurable.of_eval fun t => (hm t).sub (hm 0)) measurable_id).symm
  · intro t
    have hs := measurePreserving_snd (μ := (μ : Measure DLoc)) (ν := (life : Measure ℝ≥0∞))
    change ((μ : Measure DLoc).prod (life : Measure ℝ≥0∞)) (Prod.snd ⁻¹' Ioi ↑t) = _
    rw [← Measure.map_apply measurable_snd measurableSet_Ioi, hs.map_eq]
    exact hlife t

/-- Independent copies of a single driver indexed by the Ulam tree. -/
theorem cellDriving_of_driver {c : Characteristics} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} (h : IsDriver c ξ ζ μ) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (ν : Measure Ω') (ξ' : Ω' → Ulam → Path)
      (ζ' : Ω' → Ulam → ℝ≥0∞), IsCellDriving c ξ' ζ' ν := by
  let := h.isProbabilityMeasure
  let measures : Ulam → Measure Ω := fun _ => μ
  have : ∀ u, IsProbabilityMeasure (measures u) := fun _ => h.isProbabilityMeasure
  refine ⟨Ulam → Ω, inferInstance, Measure.infinitePi measures,
    fun ω u => ξ (ω u), fun ω u => ζ (ω u), ⟨?_, ?_⟩⟩
  · intro u
    exact driver_comp (measurePreserving_eval_infinitePi measures u) h
  · exact iIndepFun_infinitePi (P := measures)
      (fun _ => (Measurable.of_eval h.measurable).prodMk h.measurable_lifetime)

end N1

end GrowthFragmentationMartingales
