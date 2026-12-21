/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StableClockChange
public import GrowthFragmentationMartingales.Proofs.P52.StableSurvival
public import GrowthFragmentationMartingales.Proofs.L32.DriverArrays

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod

namespace GrowthFragmentationMartingales.P52

open N6 (KilledDriver)

private def canonicalPath (p : KilledDriver) : Path := (DLoc.shift 0 p.1).1

private theorem measurable_canonicalPath_eval (t : ℝ≥0) :
    Measurable (fun p : KilledDriver => canonicalPath p t) := by
  change Measurable (fun p : KilledDriver => p.1.1 (0 + t) - p.1.1 0)
  exact ((DLoc.measurable_eval _).comp measurable_fst).sub
    ((DLoc.measurable_eval _).comp measurable_fst)

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {c : Characteristics}
  {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} {η : Ω' → Path} {ζ' : Ω' → ℝ≥0∞}

private def canonicalSample (hξ : IsDriver c ξ ζ μ) (ω : Ω) : KilledDriver :=
  (N4.driverPath hξ ω, ζ ω)

private theorem measurable_canonicalSample (hξ : IsDriver c ξ ζ μ) :
    Measurable (canonicalSample hξ) :=
  (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime

private theorem canonicalPath_sample (hξ : IsDriver c ξ ζ μ) (ω : Ω) :
    canonicalPath (canonicalSample hξ ω) = ξ ω := by
  funext t
  change ξ ω (0 + t) - ξ ω 0 = ξ ω t
  rw [zero_add, hξ.zero, sub_zero]

private theorem canonical_driver (hξ : IsDriver c ξ ζ μ) :
    IsDriver c canonicalPath Prod.snd (μ.map (canonicalSample hξ)) := by
  let F := canonicalSample hξ
  have hF : Measurable F := measurable_canonicalSample hξ
  let := hξ.isProbabilityMeasure
  have hpath (ω : Ω) : canonicalPath (F ω) = ξ ω := canonicalPath_sample hξ ω
  refine ⟨inferInstance, measurable_canonicalPath_eval, measurable_snd,
    fun p => (DLoc.shift 0 p.1).2, fun p => by simp [canonicalPath, DLoc.shift], ?_, ?_, ?_, ?_⟩
  · intro n u hu
    let Z (i : Fin n) (p : KilledDriver) := canonicalPath p (u i.succ) - canonicalPath p (u i.castSucc)
    have hZ (i : Fin n) : Measurable (Z i) :=
      (measurable_canonicalPath_eval _).sub (measurable_canonicalPath_eval _)
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hZ i).aemeasurable)).2
    change (μ.map F).map (fun p i => Z i p) = Measure.pi (fun i => (μ.map F).map (Z i))
    rw [Measure.map_map (measurable_pi_iff.mpr hZ) hF]
    simp_rw [Measure.map_map (hZ _) hF]
    have he (i : Fin n) : Z i ∘ F = fun ω => ξ ω (u i.succ) - ξ ω (u i.castSucc) := by
      funext ω
      dsimp only [Z, Function.comp_apply]
      rw [hpath]
    have he' : (fun p i => Z i p) ∘ F = fun ω i => ξ ω (u i.succ) - ξ ω (u i.castSucc) := by
      funext ω i
      exact congrFun (he i) ω
    rw [he']
    simp_rw [he]
    exact (hξ.indep n u hu).map_fun_eq_pi_map
      (fun i => ((hξ.measurable _).sub (hξ.measurable _)).aemeasurable)
  · intro s t hst q hq hfin
    have hm : Measurable (fun p : KilledDriver => canonicalPath p t - canonicalPath p s) :=
      (measurable_canonicalPath_eval _).sub (measurable_canonicalPath_eval _)
    change mgf _ (μ.map F) q = _
    rw [mgf_map hF.aemeasurable ((hm.const_mul q).exp.aestronglyMeasurable)]
    change (∫ ω, Real.exp (q * (canonicalPath (F ω) t - canonicalPath (F ω) s)) ∂μ) = _
    simp_rw [hpath]
    exact hξ.laplace s t hst q hq hfin
  · have hm : Measurable canonicalPath := measurable_pi_iff.mpr measurable_canonicalPath_eval
    apply (indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable hm.aemeasurable).2
    change (μ.map F).map (fun p : KilledDriver => (p.2, canonicalPath p)) =
      ((μ.map F).map Prod.snd).prod ((μ.map F).map canonicalPath)
    rw [Measure.map_map (measurable_snd.prodMk hm) hF,
      Measure.map_map measurable_snd hF, Measure.map_map hm hF]
    have he : canonicalPath ∘ F = ξ := funext hpath
    have he' : (fun p : KilledDriver => (p.2, canonicalPath p)) ∘ F = fun ω => (ζ ω, ξ ω) := by
      funext ω
      exact congrArg (Prod.mk (ζ ω)) (hpath ω)
    change μ.map _ = (μ.map ζ).prod (μ.map (canonicalPath ∘ F))
    rw [he', he]
    exact hξ.indepFun_lifetime.map_prod_eq_prod_map_map hξ.measurable_lifetime.aemeasurable
      (measurable_pi_iff.mpr hξ.measurable).aemeasurable
  · intro t
    rw [Measure.map_apply hF (measurableSet_lt measurable_const measurable_snd)]
    exact hξ.lifetime_gt t

private theorem map_live_cellPast_canonical (hξ : IsDriver c ξ ζ μ)
    {α x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    let E := {p : KilledDriver | 0 < cellProcess α x (canonicalPath p) p.2 t}
    let Y (p : KilledDriver) (s : Iic t) := cellProcess α x (canonicalPath p) ⊤ s
    (((μ.map (canonicalSample hξ)).restrict E).map Y) =
      (μ.restrict {v | 0 < cellProcess α x (ξ v) (ζ v) t}).map
        (fun v (s : Iic t) => cellProcess α x (ξ v) ⊤ s) := by
  dsimp only
  let Z (p : KilledDriver) : DLoc := DLoc.shift 0 p.1
  have hZ : Measurable Z := (measurable_stable_shift 0).comp measurable_fst
  have he : MeasurableSet {p : KilledDriver | 0 < cellProcess α x (canonicalPath p) p.2 t} :=
    measurableSet_lt measurable_const ((N5.measurable_dloc_cellProcess hx α t).comp
      (measurable_snd.prodMk hZ))
  have hY : Measurable (fun p : KilledDriver => fun s : Iic t => cellProcess α x (canonicalPath p) ⊤ s) :=
    measurable_pi_iff.mpr fun s => (N5.measurable_dloc_cellProcess hx α s).comp
      ((measurable_const (a := ⊤)).prodMk hZ)
  rw [Measure.restrict_map (measurable_canonicalSample hξ) he,
    Measure.map_map hY (measurable_canonicalSample hξ)]
  have he' : canonicalSample hξ ⁻¹' {p : KilledDriver | 0 < cellProcess α x (canonicalPath p) p.2 t} =
      {v | 0 < cellProcess α x (ξ v) (ζ v) t} := by
    ext ω
    change 0 < cellProcess α x (canonicalPath (canonicalSample hξ ω)) (ζ ω) t ↔ _
    rw [canonicalPath_sample]
    rfl
  rw [he']
  congr 1
  funext ω s
  change cellProcess α x (canonicalPath (canonicalSample hξ ω)) ⊤ s = _
  rw [canonicalPath_sample]

/-- The inverse-clock Esscher change for arbitrary carriers of the two drivers. -/
theorem map_cellPast_esscher_of_psi_any_spaces {c₀ c₁ : Characteristics}
    {F : ℝ → ℝ} {e₀ e₁ R : ℝ}
    (hR₀ : e₀ < R) (hR₁ : e₁ < R)
    (hΨ₀ : ∀ q ≥ 0, e₀ + q < R → c₀.Psi q = (F (e₀ + q) : EReal))
    (hΨ₁ : ∀ q ≥ 0, e₁ + q < R → c₁.Psi q = (F (e₁ + q) : EReal))
    (hξ : IsDriver c₀ ξ ζ μ) (hη : IsDriver c₁ η ζ' ν)
    {α x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    let E₀ := {v | 0 < cellProcess α x (ξ v) (ζ v) t}
    let E₁ := {v | 0 < cellProcess α x (η v) (ζ' v) t}
    let Y₀ (v : Ω) (s : Iic t) := cellProcess α x (ξ v) ⊤ s
    let Y₁ (v : Ω') (s : Iic t) := cellProcess α x (η v) ⊤ s
    let W (f : Iic t → ℝ) := if 0 < f ⟨t, le_rfl⟩ then
      ENNReal.ofReal ((f ⟨t, le_rfl⟩ / x) ^ (e₁ - e₀)) else 1
    ((μ.restrict E₀).map Y₀).withDensity W = (ν.restrict E₁).map Y₁ := by
  have ht := map_cellPast_esscher_of_psi hR₀ hR₁ hΨ₀ hΨ₁ (canonical_driver hξ) (canonical_driver hη)
    (α := α) hx t
  dsimp only at ht ⊢
  rw [map_live_cellPast_canonical hξ (α := α) hx t, map_live_cellPast_canonical hη (α := α) hx t] at ht
  exact ht

/-- The inverse-clock change of live path law for stable log characteristics
on arbitrary driver spaces. -/
theorem map_stableLog_cellPast_tilt_any_spaces {γ h e₀ e₁ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hh : h ∈ Ioo (0 : ℝ) 1)
    (he₀ : e₀ ∈ Icc (h - 1) h) (he₁ : e₁ ∈ Icc (h - 1) h)
    (hξ : IsDriver (stableLogCharacteristics hγ hh he₀) ξ ζ μ)
    (hη : IsDriver (stableLogCharacteristics hγ hh he₁) η ζ' ν)
    {α x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    let E₀ := {v | 0 < cellProcess α x (ξ v) (ζ v) t}
    let E₁ := {v | 0 < cellProcess α x (η v) (ζ' v) t}
    let Y₀ (v : Ω) (s : Iic t) := cellProcess α x (ξ v) ⊤ s
    let Y₁ (v : Ω') (s : Iic t) := cellProcess α x (η v) ⊤ s
    let W (f : Iic t → ℝ) := if 0 < f ⟨t, le_rfl⟩ then
      ENNReal.ofReal ((f ⟨t, le_rfl⟩ / x) ^ (e₁ - e₀)) else 1
    ((μ.restrict E₀).map Y₀).withDensity W = (ν.restrict E₁).map Y₁ := by
  exact map_cellPast_esscher_of_psi_any_spaces (R := γ + h)
    (by linarith [he₀.2, hγ.1]) (by linarith [he₁.2, hγ.1])
    (fun _ => stableLogCharacteristics_psi hγ hh he₀)
    (fun _ => stableLogCharacteristics_psi hγ hh he₁) hξ hη hx t

end GrowthFragmentationMartingales.P52
