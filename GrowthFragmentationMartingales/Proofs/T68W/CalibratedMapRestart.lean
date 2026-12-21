/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.CalibratedRestartSeed

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.K4InverseSampling
open PlanarMapsGrowthFragmentations.PeelingD2
open scoped ENNReal NNReal Classical Topology GrowthFragmentationMartingales.InfBoltzmann

namespace GrowthFragmentationMartingales.T68W

open T68

/-- A standard Borel sampler of map fillings can be recoupled so that
the labeled inputs retain their exact map laws and both clocks converge
along every diverging sequence of positive perimeters. -/
theorem exists_calibrated_map_restart_seed
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {C D : Type} [MeasurableSpace C] [StandardBorelSpace C]
    [MeasurableSpace D] [StandardBorelSpace D]
    {V : Type*} [MeasurableSpace V]
    {s : Measure C} [IsProbabilityMeasure s]
    {ν : Measure D} [IsProbabilityMeasure ν]
    (law : ℕ → Measure V) (M : ℕ → C → V)
    (hM : ∀ l > 0, MeasurePreserving (M l) s (law l))
    (d : ℕ → ℝ) (hdpos : ∀ l > 0, 0 < d l)
    (F H : V → ℕ → ℕ) (y : D → Path) (ζ : D → ℝ≥0∞)
    (hlive : ∀ᵐ w ∂ν, IsCadlag (y w) ∧ IsCadlag (cellProcess (-θ) 1 (y w) (ζ w)))
    (hErr : ∀ {f b T ε : ℝ}, 0 < f → 0 < b → 0 ≤ T → 0 < ε →
      Tendsto (fun l => law l {u |
        (∀ i ≤ ⌊(l : ℝ)*d l*T⌋₊,
          f ≤ (F u i : ℝ) / l ∧ (F u i : ℝ) / l ≤ b) ∧
        ∃ t ∈ Icc (0:ℝ) T, ε ≤ |watchReciprocalError q γ l (d l) t (F u) (H u)|})
        atTop (𝓝 0)) :
    let a (l : ℕ) := Real.toNNReal ((l : ℝ) * d l)
    let u (l : ℕ) w i := (F w i : ℝ) / l
    let qtime := (cq c θ).toNNReal
    let speed := (2 * cq c θ / aq q γ).toNNReal
    let τ w := lampertiTotal (-θ) (y w) (ζ w) / (qtime : ℝ≥0∞)
    let Z w t := cellProcess (-θ) 1 (y w) (ζ w) (qtime*t)
    TendstoInLaw atTop law (fun l w => meshPath (a l) (u l w)) ν Z →
    let P := (volume : Measure unitInterval).prod (volume : Measure unitInterval)
    ∃ (X : ℕ → unitInterval × unitInterval → V) (L : unitInterval × unitInterval → D),
      (∀ l > 0, MeasurePreserving (X l) P (law l)) ∧ MeasurePreserving L P ν ∧
      ∀ᵐ w ∂P, ∀ {p : ℕ → ℕ}, Tendsto p atTop atTop →
        J1Tendsto (fun n => meshPath (a (p n)) (u (p n) (X (p n) w))) (Z (L w)) ∧
        ∀ T ∈ beforeAbsorption (τ (L w)), TendstoUniformlyOn
          (fun n => meshPath (a (p n)) (fun j =>
            (H (X (p n) w) j : ℝ≥0) / (d (p n)).toNNReal))
          (calibratedHeight θ (y (L w)) qtime speed) atTop (Iic T) := by
  intro a u qtime speed τ Z h P
  let Y l w := meshPath (a l) (u l w)
  have he (n : ℕ) := hM (n+1) (Nat.succ_pos n)
  have hL : TendstoInLaw atTop (fun _ : ℕ => s) (fun n => Y (n+1) ∘ M (n+1)) ν Z := by
    refine ⟨fun n => ⟨fun t => ((he n).map_eq.symm ▸ (h.aePath (n+1)).1 t).comp_aemeasurable
      (he n).measurable.aemeasurable,aemeasurable_const⟩,h.2.1,
      fun n => (he n).quasiMeasurePreserving.ae (h.aePath (n+1)).2,h.2.2.2.1,?_⟩
    intro Φ hΦ hb hc
    apply ((h.2.2.2.2 Φ hΦ hb hc).comp (tendsto_add_atTop_nat 1)).congr
    intro n
    change (∫ w, Φ (Y (n+1) w, ()) ∂law (n+1)) = ∫ w, Φ (Y (n+1) (M (n+1) w), ()) ∂s
    have H : AEMeasurable (fun w => Φ (Y (n+1) w, ())) (law (n+1)) :=
      hΦ.comp_aemeasurable ((h.aePath (n+1)).aemeasurable.prodMk aemeasurable_const)
    rw [← (he n).map_eq]
    exact integral_map (he n).measurable.aemeasurable ((he n).map_eq.symm ▸ H.aestronglyMeasurable)
  have hseed := exists_calibrated_restart_seed (μ := fun _ => s) hq hθ d hdpos
    (fun n x => F (M (n+1) x)) (fun n x => H (M (n+1) x)) y ζ hlive
    (fun {f b T ε} hf hb hT hε => by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((hErr hf hb hT hε).comp (tendsto_add_atTop_nat 1)) (fun _ => bot_le) (fun n => ?_)
      let E := {u : V |
        (∀ i ≤ ⌊((n+1 : ℕ) : ℝ)*d (n+1)*T⌋₊,
          f ≤ (F u i : ℝ) / (n+1 : ℕ) ∧ (F u i : ℝ) / (n+1 : ℕ) ≤ b) ∧
        ∃ t ∈ Icc (0:ℝ) T, ε ≤ |watchReciprocalError q γ (n+1) (d (n+1)) t (F u) (H u)|}
      exact measure_preimage_le_of_map (he n).measurable.aemeasurable (he n).map_eq E) hL
  obtain ⟨K,L,hK,hL,hconv⟩ := hseed
  let X l w := M l (K (l-1) w)
  have hidx (l : ℕ) (hl : 0 < l) : l - 1 + 1 = l := by omega
  refine ⟨X,L,fun l hl => (hM l hl).comp (hK (l-1)),hL,?_⟩
  filter_upwards [hconv] with w hw p hp
  have hp' : Tendsto (fun n => p n - 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [hp.eventually_ge_atTop (N+1)] with n hn
    omega
  obtain ⟨⟨φ,hφ,hJ⟩,hH⟩ := hw hp'
  refine ⟨⟨φ,hφ,fun T => ?_⟩,fun T hT => ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hJ T) ε hε,
      hp.eventually_gt_atTop 0] with n hn hn' t ht
    simpa only [X, hidx _ hn'] using hn t ht
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hH T hT) ε hε,
      hp.eventually_gt_atTop 0] with n hn hn' t ht
    simpa only [X, hidx _ hn'] using hn t ht

end GrowthFragmentationMartingales.T68W
