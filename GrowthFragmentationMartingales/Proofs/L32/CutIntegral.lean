/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L32.SumRows
public import GrowthFragmentationMartingales.Proofs.L32.CutObservations
public import GrowthFragmentationMartingales.Proofs.L32.CutForest
public import GrowthFragmentationMartingales.Proofs.L32.CutRowLaw

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N6

/-- An integrand which depends only on the selected rows is unchanged in
expectation under an injective relabeling on those rows. -/
theorem lintegral_reindex_rows {I J E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (r : I → J) (S : Set I) (hr : InjOn r S)
    (F : (I → E) → ℝ≥0∞) (hF : Measurable F) (hcongr : ∀ A B, EqOn A B S → F A = F B) :
    (∫⁻ D : J → E, F (D ∘ r) ∂Measure.infinitePi (fun _ => ν)) =
      ∫⁻ D : I → E, F D ∂Measure.infinitePi (fun _ => ν) := by
  classical
  let e (i : I) := if i ∈ S then Sum.inr (r i) else Sum.inl i
  have he : Function.Injective e := by
    intro i j h
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · exact hr hi hj (by simpa [e, hi, hj] using h)
    · simp [e, hi, hj] at h
    · simp [e, hi, hj] at h
    · simpa [e, hi, hj] using h
  let Q := Measure.infinitePi (fun _ : I ⊕ J => ν)
  let A (w : I ⊕ J → E) (i : I) := w (e i)
  let B (w : I ⊕ J → E) (j : J) := w (.inr j)
  have hA : Measurable A := Measurable.of_eval fun i => measurable_pi_apply (e i)
  have hB : Measurable B := Measurable.of_eval fun j => measurable_pi_apply (Sum.inr j : I ⊕ J)
  have hm : Measurable (fun D : J → E => F (D ∘ r)) :=
    hF.comp (Measurable.of_eval fun i => measurable_pi_apply (r i))
  have hQA : Q.map A = Measure.infinitePi (fun _ : I => ν) :=
    Measure.map_infinitePi_infinitePi_of_inj he
  have hQB : Q.map B = Measure.infinitePi (fun _ : J => ν) :=
    Measure.map_infinitePi_infinitePi_of_inj Sum.inr_injective
  rw [← hQA, ← hQB, lintegral_map hF hA, lintegral_map hm hB]
  apply lintegral_congr
  intro w
  apply hcongr
  intro i hi
  simp [A, B, e, hi]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

/-- The mother's restart can be substituted in a scalar test retaining both
her entire observed trajectory and its càdlàg stopped version. -/
theorem lintegral_motherRestartDriver_with_prefix (hξ : IsDriver c ξ ζ μ) {α x : ℝ}
    (hx : 0 < x) (t : ℝ≥0)
    (F : ((Iic t → ℝ) × DLoc) × KilledDriver → ℝ≥0∞) (hF : Measurable F) :
    let R (w : Ω) : KilledDriver := (N4.driverPath hξ w, ζ w)
    let Y (d : KilledDriver) (s : Iic t) := motherPath α x d s
    let E := {w | 0 < motherPath α x (R w) t}
    (∫⁻ w in E, F ((Y (R w), stoppedMother (α := α) hx t (R w)),
      motherRestartDriver α x t (R w)) ∂μ) =
      ∫⁻ w in E, ∫⁻ d, F ((Y (R w), stoppedMother (α := α) hx t (R w)), d) ∂(μ.map R) ∂μ := by
  let := hξ.isProbabilityMeasure
  let R (w : Ω) : KilledDriver := (N4.driverPath hξ w, ζ w)
  let Y (d : KilledDriver) (s : Iic t) := motherPath α x d s
  let E := {w | 0 < motherPath α x (R w) t}
  let p (v : KilledDriver × KilledDriver) := (Y v.1, v.2)
  let g (v : KilledDriver × KilledDriver) := ((Y v.1, stoppedMother (α := α) hx t v.1), v.2)
  have hcam : MeasurableSpace.comap p inferInstance =
      ((inferInstance : MeasurableSpace (Iic t → ℝ)).comap Y).prod
        (inferInstance : MeasurableSpace KilledDriver) := by
    change MeasurableSpace.comap (Prod.map Y id)
      ((inferInstance : MeasurableSpace (Iic t → ℝ)).prod
        (inferInstance : MeasurableSpace KilledDriver)) = _
    rw [MeasurableSpace.comap_prodMap, MeasurableSpace.comap_id]
  have hg : Measurable[MeasurableSpace.comap p inferInstance] g := by
    rw [hcam]
    exact ((Measurable.of_comap_le le_rfl).comp measurable_fst |>.prodMk
      ((measurable_stoppedMother_past hx t).comp measurable_fst)).prodMk measurable_snd
  obtain ⟨K, hK, he⟩ := (hF.comp hg).exists_eq_measurable_comp
  have he' (d e : KilledDriver) :
      F ((Y d, stoppedMother (α := α) hx t d), e) = K (Y d, e) := congrFun he (d, e)
  change (∫⁻ w in E, F ((Y (R w), stoppedMother (α := α) hx t (R w)),
    motherRestartDriver α x t (R w)) ∂μ) =
    ∫⁻ w in E, ∫⁻ d, F ((Y (R w), stoppedMother (α := α) hx t (R w)), d) ∂(μ.map R) ∂μ
  simp_rw [he']
  have hR : Measurable R := (N4.measurable_driverPath hξ).prodMk hξ.measurable_lifetime
  have hY : Measurable Y := Measurable.of_eval fun s => measurable_motherEval α x s
  have hL : Measurable (fun w => (Y (R w), motherRestartDriver α x t (R w))) :=
    (hY.comp hR).prodMk ((measurable_motherRestartDriver α x t).comp hR)
  have h := map_cellPast_restartDriver hξ (α := α) hx t MeasurableSet.univ
  dsimp only at h
  simp only [preimage_univ, univ_inter] at h
  change (μ.restrict E).map (fun w => (Y (R w), motherRestartDriver α x t (R w))) =
    ((μ.restrict E).map (Y ∘ R)).prod (μ.map R) at h
  rw [← lintegral_map hK hL, h, lintegral_prod _ hK.aemeasurable,
    lintegral_map hK.lintegral_prod_right' (hY.comp hR)]
  rfl

end GrowthFragmentationMartingales.N6
