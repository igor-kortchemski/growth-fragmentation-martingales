/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.RandomCutoffCoupling
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
For a coupled row, retain the parent observation in each product law.
The volume mixture has an ordinary product when the point lies outside
both selected children, and one singly pointed product for each child.
Apply the moving-cutoff laws along the random child perimeters, then use
lower bounds on the weights and the total probability mass.
-/

public section

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68P

private theorem sum_liminf_le_liminf_sum {I : Type*} (s : Finset I)
    (f : I → ℕ → ℝ≥0∞) :
    (∑ i ∈ s, liminf (f i) atTop) ≤ liminf (fun n => ∑ i ∈ s, f i n) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      refine (add_le_add_right ih _).trans ?_
      simp only [liminf_eq_iSup_iInf_of_nat]
      rw [ENNReal.iSup_add_iSup_of_monotone
        (fun a b hab => iInf_le_iInf_of_subset fun _ hk => hab.trans hk)
        (fun a b hab => iInf_le_iInf_of_subset fun _ hk => hab.trans hk)]
      exact iSup_mono fun j => le_iInf₂ fun n hn =>
        add_le_add (iInf₂_le n hn) (iInf₂_le n hn)

/-- The probability normalization of a finite mixture suffices for
weak convergence when the approximating mixture is a lower bound
for the tested probabilities and the limiting mixture is exact. -/
theorem tendsto_weighted_restart_mixture_of_le
    {W E I : Type*} [MeasurableSpace W] [Fintype I] [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure W)
    (d : ℕ → W → I → ℝ≥0∞) (e : W → I → ℝ≥0∞)
    (Q : ℕ → W → I → ProbabilityMeasure E) (R : W → I → ProbabilityMeasure E)
    (hd : ∀ n i, AEMeasurable (fun w => d n w i) ρ)
    (hQ : ∀ n i, Measurable (fun w => (Q n w i : Measure E)))
    (hw : ∀ i, ∀ᵐ w ∂ρ, e w i ≤ liminf (fun n => d n w i) atTop)
    (hlim : ∀ i, ∀ᵐ w ∂ρ, Tendsto (fun n => Q n w i) atTop (𝓝 (R w i)))
    {U : ℕ → ProbabilityMeasure E} {V : ProbabilityMeasure E}
    (hU : ∀ n S, MeasurableSet S →
      (∑ i, ∫⁻ w, d n w i * (Q n w i : Measure E) S ∂ρ) ≤ (U n : Measure E) S)
    (hV : ∀ S, MeasurableSet S →
      (V : Measure E) S = ∑ i, ∫⁻ w, e w i * (R w i : Measure E) S ∂ρ) :
    Tendsto U atTop (𝓝 V) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro S hS
  have heq (n : ℕ) := hU n S hS.measurableSet
  rw [hV S hS.measurableSet]
  refine (Finset.sum_le_sum fun i _ => ?_).trans
    ((sum_liminf_le_liminf_sum Finset.univ _).trans
      (liminf_le_liminf (Eventually.of_forall heq) (hu := isCobounded_ge_of_top) (hv := isBounded_ge_of_bot)))
  have hm (n : ℕ) :
      AEMeasurable (fun w => d n w i * (Q n w i : Measure E) S) ρ :=
    (hd n i).mul (((Measure.measurable_coe hS.measurableSet).comp (hQ n i)).aemeasurable)
  refine (lintegral_mono_ae ?_).trans (lintegral_liminf_le' hm)
  filter_upwards [hw i, hlim i] with w hweight hweak
  exact (mul_le_mul' hweight (ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    hweak hS)).trans ENNReal.le_liminf_mul

/-- The probability normalization of a finite mixture suffices for
weak convergence when its weights have joint lower limits. -/
theorem tendsto_weighted_restart_mixture
    {W E I : Type*} [MeasurableSpace W] [Fintype I] [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure W)
    (d : ℕ → W → I → ℝ≥0∞) (e : W → I → ℝ≥0∞)
    (Q : ℕ → W → I → ProbabilityMeasure E) (R : W → I → ProbabilityMeasure E)
    (hd : ∀ n i, AEMeasurable (fun w => d n w i) ρ)
    (hQ : ∀ n i, Measurable (fun w => (Q n w i : Measure E)))
    (hw : ∀ i, ∀ᵐ w ∂ρ, e w i ≤ liminf (fun n => d n w i) atTop)
    (hlim : ∀ i, ∀ᵐ w ∂ρ, Tendsto (fun n => Q n w i) atTop (𝓝 (R w i)))
    {U : ℕ → ProbabilityMeasure E} {V : ProbabilityMeasure E}
    (hU : ∀ n S, MeasurableSet S →
      (U n : Measure E) S = ∑ i, ∫⁻ w, d n w i * (Q n w i : Measure E) S ∂ρ)
    (hV : ∀ S, MeasurableSet S →
      (V : Measure E) S = ∑ i, ∫⁻ w, e w i * (R w i : Measure E) S ∂ρ) :
    Tendsto U atTop (𝓝 V) :=
  tendsto_weighted_restart_mixture_of_le ρ d e Q R hd hQ hw hlim
    (fun n S hS => (hU n S hS).ge) hV

/-- The conditional product used when the point lies outside the two
selected siblings, or lies in the selected left or right sibling. -/
noncomputable def pointedSiblingProduct {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (a : A) (Q R : Bool → ProbabilityMeasure E) (slot : Option Bool) :
    ProbabilityMeasure (A × E × E) :=
  (diracProba a).prod
    ((if slot = some false then R false else Q false).prod
      (if slot = some true then R true else Q true))

/-- For binary siblings the ordinary and pointed moving-cutoff
hypotheses can be evaluated at the same random history and inherited
cutoff. The weights may depend on the entire history. -/
theorem tendsto_volume_weighted_siblings_at_random_cutoff
    {W A E : Type*} [MeasurableSpace W] (ρ : Measure W)
    [PseudoMetricSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : ℕ → W → A} {P' : W → A} (hP : ∀ n, Measurable (P n))
    (hlim : ∀ᵐ w ∂ρ, Tendsto (fun n => P n w) atTop (𝓝 (P' w)))
    (Q O : ℕ → ℕ → ProbabilityMeasure E) (R L : ℝ → ProbabilityMeasure E) {S : Set ℝ}
    (hQ : ∀ (u v : ℕ → ℕ) {b : ℝ}, b ∈ S → Tendsto u atTop atTop →
      Tendsto (fun n => (v n : ℝ) / u n) atTop (𝓝 b) →
      Tendsto (fun n => Q (u n) (v n)) atTop (𝓝 (R b)))
    (hO : ∀ (u v : ℕ → ℕ) {b : ℝ}, b ∈ S → Tendsto u atTop atTop →
      Tendsto (fun n => (v n : ℝ) / u n) atTop (𝓝 b) →
      Tendsto (fun n => O (u n) (v n)) atTop (𝓝 (L b)))
    {p : Bool → ℕ → W → ℕ} {K : ℕ → W → ℕ} {b : Bool → W → ℝ}
    (hp : ∀ i n, Measurable (p i n)) (hK : ∀ n, Measurable (K n))
    (hpar : ∀ i, ∀ᵐ w ∂ρ, b i w ∈ S ∧ Tendsto (fun n => p i n w) atTop atTop ∧
      Tendsto (fun n => (K n w : ℝ) / p i n w) atTop (𝓝 (b i w)))
    {d : ℕ → W → Option Bool → ℝ≥0∞} {e : W → Option Bool → ℝ≥0∞}
    (hd : ∀ n i, AEMeasurable (fun w => d n w i) ρ)
    (hw : ∀ i, ∀ᵐ w ∂ρ, e w i ≤ liminf (fun n => d n w i) atTop)
    {U : ℕ → ProbabilityMeasure (A × E × E)} {V : ProbabilityMeasure (A × E × E)} :
    let Q' (n : ℕ) (w : W) := pointedSiblingProduct (P n w)
      (fun i => Q (p i n w) (K n w)) (fun i => O (p i n w) (K n w))
    let R' (w : W) := pointedSiblingProduct (P' w) (fun i => R (b i w)) (fun i => L (b i w))
    (∀ n B, MeasurableSet B →
      (U n : Measure (A × E × E)) B = ∑ i, ∫⁻ w, d n w i * (Q' n w i : Measure _) B ∂ρ) →
    (∀ B, MeasurableSet B →
      (V : Measure (A × E × E)) B = ∑ i, ∫⁻ w, e w i * (R' w i : Measure _) B ∂ρ) →
    Tendsto U atTop (𝓝 V) := by
  intro Q' R' hU hV
  refine tendsto_weighted_restart_mixture ρ d e Q' R' hd (fun n i => ?_) hw (fun i => ?_) hU hV
  · have hm (j : Bool) : Measurable (fun w =>
        (if i = some j then O (p j n w) (K n w) else Q (p j n w) (K n w))) :=
      (measurable_of_countable (fun z : ℕ × ℕ => if i = some j then O z.1 z.2 else Q z.1 z.2)).comp
        ((hp j n).prodMk (hK n))
    have hdirac : Measurable (fun w => diracProba (P n w)) :=
      (Measure.measurable_dirac.comp (hP n)).subtype_mk
    exact ProbabilityMeasure.measurable_fun_prod.comp
      (hdirac.prodMk ((ProbabilityMeasure.measurable_fun_prod.comp
        ((hm false).prodMk (hm true))).subtype_mk))
  · have H (j : Bool) := T68R.ae_tendsto_restartLaw_at_random_cutoff Q R hQ (hpar j)
    have J (j : Bool) := T68R.ae_tendsto_restartLaw_at_random_cutoff O L hO (hpar j)
    filter_upwards [hlim, H false, H true, J false, J true] with w hP h₀ h₁ ho₀ ho₁
    have hc (j : Bool) :
        Tendsto (fun n => if i = some j then O (p j n w) (K n w) else Q (p j n w) (K n w))
          atTop (𝓝 (if i = some j then L (b j w) else R (b j w))) := by
      by_cases he : i = some j
      · simp only [ite_eq_left he]
        cases j <;> assumption
      · simp only [ite_eq_right he]
        cases j <;> assumption
    exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      ((continuous_diracProba.continuousAt.tendsto.comp hP).prodMk_nhds
        (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp ((hc false).prodMk_nhds (hc true))))

private theorem tendsto_map_of_sequential_join
    {E F : Type*} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {Q : ℕ → ProbabilityMeasure E} {R : ProbabilityMeasure E}
    (hQ : Tendsto Q atTop (𝓝 R)) {J : ℕ → E → F} {J' : E → F}
    (hJ : ∀ n, Measurable (J n)) (hJ' : Measurable J')
    (hlim : ∀ᵐ z ∂(R : Measure E), ∀ u : ℕ → E, Tendsto u atTop (𝓝 z) →
      Tendsto (fun n => J n (u n)) atTop (𝓝 (J' z))) :
    Tendsto (fun n => (Q n).map (J n)) atTop (𝓝 (R.map J')) := by
  obtain ⟨U, V, hU, hV, hUlaw, hVlaw, hUV⟩ :=
    PlanarMapsGrowthFragmentations.exists_tendsto_ae_of_standardBorel hQ
  apply ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
  intro f
  let F (z : F) : ℝ≥0∞ := (f z : ℝ≥0∞)
  have hF : Measurable F := f.continuous.measurable.coe_nnreal_ennreal
  have he (n : ℕ) : (∫⁻ z, F z ∂((Q n).map (J n) : Measure _)) =
      ∫⁻ w, F (J n (U n w)) ∂(volume : Measure unitInterval) := by
    rw [ProbabilityMeasure.toMeasure_map, lintegral_map hF (hJ n), ← hUlaw n]
    exact lintegral_map (hF.comp (hJ n)) (hU n)
  have he' : (∫⁻ z, F z ∂(R.map J' : Measure _)) =
      ∫⁻ w, F (J' (V w)) ∂(volume : Measure unitInterval) := by
    rw [ProbabilityMeasure.toMeasure_map, lintegral_map hF hJ', ← hVlaw]
    exact lintegral_map (hF.comp hJ') hV
  change Tendsto (fun n => ∫⁻ z, F z ∂((Q n).map (J n) : Measure _)) atTop
    (𝓝 (∫⁻ z, F z ∂(R.map J' : Measure _)))
  simp_rw [he, he']
  let C := nndist f 0
  refine tendsto_lintegral_of_dominated_convergence (fun _ => (C : ℝ≥0∞))
    (fun n => hF.comp ((hJ n).comp (hU n))) (fun _ => ae_of_all _ fun _ =>
      ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound f _)) (by simp) ?_
  have hgood := (show MeasurePreserving V (volume : Measure unitInterval) R from
    ⟨hV, hVlaw⟩).quasiMeasurePreserving.ae hlim
  filter_upwards [hUV, hgood] with w hw hg
  exact (ENNReal.continuous_coe.tendsto _).comp ((f.continuous.tendsto _).comp (hg _ hw))

/-- The volume-weighted mixture can also test joined paths when
the join varies with the approximating history. The almost-sure
sequential condition can encode separation of restart jumps. -/
theorem tendsto_weighted_restart_mixture_with_joins
    {W E F I : Type*} [MeasurableSpace W] [Fintype I]
    [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    (ρ : Measure W) (d : ℕ → W → I → ℝ≥0∞) (e : W → I → ℝ≥0∞)
    (Q : ℕ → W → I → ProbabilityMeasure E) (R : W → I → ProbabilityMeasure E)
    (J : ℕ → W → I → E → F) (J' : W → I → E → F)
    (hd : ∀ n i, AEMeasurable (fun w => d n w i) ρ)
    (hw : ∀ i, ∀ᵐ w ∂ρ, e w i ≤ liminf (fun n => d n w i) atTop)
    (hQ : ∀ i, ∀ᵐ w ∂ρ, Tendsto (fun n => Q n w i) atTop (𝓝 (R w i)))
    (hJ : ∀ n w i, Measurable (J n w i)) (hJ' : ∀ w i, Measurable (J' w i))
    (hlim : ∀ i, ∀ᵐ w ∂ρ, ∀ᵐ z ∂(R w i : Measure E),
      ∀ u : ℕ → E, Tendsto u atTop (𝓝 z) → Tendsto (fun n => J n w i (u n)) atTop (𝓝 (J' w i z)))
    (hm : ∀ n i, Measurable (fun w => ((Q n w i).map (J n w i) : Measure F)))
    {U : ℕ → ProbabilityMeasure F} {V : ProbabilityMeasure F}
    (hU : ∀ n S, MeasurableSet S →
      (U n : Measure F) S = ∑ i, ∫⁻ w, d n w i * ((Q n w i).map (J n w i) : Measure F) S ∂ρ)
    (hV : ∀ S, MeasurableSet S →
      (V : Measure F) S = ∑ i, ∫⁻ w, e w i * ((R w i).map (J' w i) : Measure F) S ∂ρ) :
    Tendsto U atTop (𝓝 V) := by
  refine tendsto_weighted_restart_mixture ρ d e (fun n w i => (Q n w i).map (J n w i))
    (fun w i => (R w i).map (J' w i)) hd hm hw (fun i => ?_) hU hV
  filter_upwards [hQ i, hlim i] with w hQw hlimw
  exact tendsto_map_of_sequential_join hQw (fun n => hJ n w i) (hJ' w i) hlimw

/-- For independent limiting continuations, an additive intrinsic
area splits a joined test into an ordinary product and the two
products with one area-biased factor. -/
theorem lintegral_area_weighted_sibling_product
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) [SigmaFinite μ] [SigmaFinite ν]
    {d : E → ℝ≥0∞} {e : F → ℝ≥0∞} (hd : Measurable d) (he : Measurable e)
    {Φ : E × F → ℝ≥0∞} (hΦ : Measurable Φ) (a b c : ℝ≥0∞) :
    (∫⁻ z, (a + b * d z.1 + c * e z.2) * Φ z ∂(μ.prod ν)) =
      a * (∫⁻ z, Φ z ∂(μ.prod ν)) +
        b * (∫⁻ z, Φ z ∂((μ.withDensity d).prod ν)) +
        c * (∫⁻ z, Φ z ∂(μ.prod (ν.withDensity e))) := by
  have hl : Measurable (fun z : E × F => d z.1 * Φ z) := (hd.comp measurable_fst).mul hΦ
  have hr : Measurable (fun z : E × F => e z.2 * Φ z) := (he.comp measurable_snd).mul hΦ
  have H := lintegral_add_left (μ := μ.prod ν) ((hΦ.const_mul a).add (hl.const_mul b))
    (fun z => c * (e z.2 * Φ z))
  have H' := lintegral_add_left (μ := μ.prod ν) (hΦ.const_mul a) (fun z => b * (d z.1 * Φ z))
  have hleft : (∫⁻ z, Φ z ∂((μ.withDensity d).prod ν)) =
      ∫⁻ z, d z.1 * Φ z ∂(μ.prod ν) := by
    rw [prod_withDensity_left hd]
    exact lintegral_withDensity_eq_lintegral_mul _ (hd.comp measurable_fst) hΦ
  have hright : (∫⁻ z, Φ z ∂(μ.prod (ν.withDensity e))) =
      ∫⁻ z, e z.2 * Φ z ∂(μ.prod ν) := by
    rw [prod_withDensity_right he]
    exact lintegral_withDensity_eq_lintegral_mul _ (he.comp measurable_snd) hΦ
  calc
    _ = (∫⁻ z, a * Φ z + b * (d z.1 * Φ z) + c * (e z.2 * Φ z) ∂(μ.prod ν)) :=
      lintegral_congr fun _ => by rw [add_mul, add_mul, mul_assoc, mul_assoc]
    _ = (∫⁻ z, a * Φ z + b * (d z.1 * Φ z) ∂(μ.prod ν)) +
        ∫⁻ z, c * (e z.2 * Φ z) ∂(μ.prod ν) := H
    _ = _ := by
      rw [H', lintegral_const_mul _ hΦ, lintegral_const_mul _ hl, lintegral_const_mul _ hr,
        hleft, hright]

end GrowthFragmentationMartingales.T68P
