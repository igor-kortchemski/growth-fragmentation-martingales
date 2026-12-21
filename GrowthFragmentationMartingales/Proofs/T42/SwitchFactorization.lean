/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T42.SwitchRows
public import GrowthFragmentationMartingales.Proofs.T42.RestartLaw

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N21

/-- A joint test of the stopped mother, her continuation, and the daughter
rows can be computed with a fresh product of rows. The test only has to
ignore unused slots on the conditioning event. -/
theorem lintegral_switchFactorization
    {A E B C : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (e : E) {s : A → ℝ≥0} {before after : A → Path} {time : A → ℕ → ℝ≥0∞}
    (hs : Measurable s) (hb : ∀ k, Measurable (fun a => negJumpTime (before a) k))
    (ha : ∀ k, Measurable (fun a => negJumpTime (after a) k))
    (ht : ∀ k, Measurable (fun a => time a k))
    {U : Set A} (hU : MeasurableSet U) {H : A → B} {R : A → C}
    (hH : Measurable H) (hR : Measurable R) (ρ : Measure C)
    (hprod : (μ.restrict U).map (fun a => (H a, R a)) = ((μ.restrict U).map H).prod ρ)
    {F : (B × C) × (SwitchSlot → E) → ℝ≥0∞} (hF : Measurable F)
    (hmask : ∀ᵐ a ∂μ.restrict U, ∀ D,
      F ((H a, R a), maskSwitchRows e (s a) (before a) (after a) (time a) D) = F ((H a, R a), D)) :
    (∫⁻ p, F ((H p.1, R p.1),
      selectSwitchRows e (s p.1) (before p.1) (after p.1) (time p.1) p.2)
      ∂((μ.restrict U).prod (Measure.infinitePi fun _ : ℕ => ν))) =
    ∫⁻ p, F p ∂((((μ.restrict U).map H).prod ρ).prod (Measure.infinitePi fun _ : SwitchSlot => ν)) := by
  classical
  let Q : Measure (ℕ → E) := Measure.infinitePi fun _ => ν
  let Q' : Measure (SwitchSlot → E) := Measure.infinitePi fun _ => ν
  let K (a : A) (D : SwitchSlot → E) := maskSwitchRows e (s a) (before a) (after a) (time a) D
  let L (a : A) (D : ℕ → E) := selectSwitchRows e (s a) (before a) (after a) (time a) D
  let D₀ := U ×ˢ (univ : Set (SwitchSlot → E))
  let V (p : A × (SwitchSlot → E)) := ((H p.1, R p.1), p.2)
  let J := D₀.indicator (F ∘ V)
  have hV : Measurable V := ((hH.prodMk hR).comp measurable_fst).prodMk measurable_snd
  have hJ : Measurable J := (hF.comp hV).indicator (hU.prod MeasurableSet.univ)
  have hm (i : SwitchSlot) := measurable_switchTarget hs hb ha i
  have hselect (i : SwitchSlot) :
      MeasurableSet {a | switchSelected (s a) (before a) (after a) (time a) i} :=
    by simpa only [switchSelected] using measurableSet_hasAlignedRank ht (hm i)
  have hK : Measurable (fun p : A × (SwitchSlot → E) => (p.1, K p.1 p.2)) :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
      ((measurable_pi_apply i).comp measurable_snd).ite (measurable_fst (hselect i)) measurable_const)
  have hL : Measurable (fun p : A × (ℕ → E) => (p.1, L p.1 p.2)) :=
    measurable_fst.prodMk (measurable_selectSwitchRows e hs hb ha ht)
  have hlaw := map_selectSwitchRows μ ν e hs hb ha ht
  have htest := congrArg (fun M => ∫⁻ p, J p ∂M) hlaw
  rw [lintegral_map hJ hL, lintegral_map hJ hK] at htest
  have hleft (p : A × (ℕ → E)) :
      J (p.1, L p.1 p.2) = (U ×ˢ (univ : Set (ℕ → E))).indicator
        (fun p : A × (ℕ → E) => F ((H p.1, R p.1), L p.1 p.2)) p := by
    by_cases hp : p.1 ∈ U <;> simp [J, D₀, V, hp]
  have hmright : Measurable (fun p : A × (SwitchSlot → E) => F ((H p.1, R p.1), K p.1 p.2)) :=
    (hF.comp hV).comp hK
  have hright : (fun p : A × (SwitchSlot → E) => F ((H p.1, R p.1), K p.1 p.2)) =ᵐ[
      (μ.restrict U).prod Q'] (fun p => F (V p)) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hmright (hF.comp hV))).mpr
    filter_upwards [hmask] with a h
    exact Filter.Eventually.of_forall h
  have hrightIndicator (p : A × (SwitchSlot → E)) :
      J (p.1, K p.1 p.2) = D₀.indicator
        (fun p : A × (SwitchSlot → E) => F ((H p.1, R p.1), K p.1 p.2)) p := by
    by_cases hp : p.1 ∈ U <;> simp [J, D₀, V, hp]
  simp only [hleft, hrightIndicator] at htest
  rw [lintegral_indicator (hU.prod MeasurableSet.univ),
    lintegral_indicator (hU.prod MeasurableSet.univ), ← Measure.restrict_prod_eq_prod_univ,
    ← Measure.restrict_prod_eq_prod_univ, lintegral_congr_ae hright] at htest
  have hj : (∫⁻ p, F (V p) ∂((μ.restrict U).prod Q')) =
      ∫⁻ p, F p ∂((((μ.restrict U).map H).prod ρ).prod Q') := by
    rw [← lintegral_map hF hV]
    congr 1
    change (((μ.restrict U).prod Q').map (Prod.map (fun a => (H a, R a)) id)) = _
    rw [← Measure.map_prod_map _ _ (hH.prodMk hR) measurable_id, Measure.map_id, hprod]
  exact htest.trans hj

end GrowthFragmentationMartingales.N21
