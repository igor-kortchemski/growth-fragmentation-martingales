/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Area.AreaProjection
public import Mathlib.Probability.Martingale.Convergence

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N26

open N6 N19 N20

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

omit mΩ in
theorem monotone_enrichedFiltration (α x : ℝ) :
    Monotone (enrichedFiltration α x ξ ζ) :=
  fun _ _ hst => iSup₂_le fun r hr => le_iSup₂_of_le r (hr.trans hst) le_rfl

/-- On each nondecreasing cofinal sequence of times the population converges to the
terminal genealogical mass projected onto the entire enriched history. -/
theorem ae_popSum_tendsto_cofinal_projection (h : IsCellDriving c ξ ζ μ) {α x m p : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x) (hα : 0 ≤ α)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) m (A w))
    (t : ℕ → ℝ≥0) (ht : Monotone t) (hcof : Tendsto t atTop atTop) :
    ∀ᵐ w ∂μ, Tendsto (fun n => popSum α x (ξ w) (ζ w) m (t n)) atTop
      (𝓝 (ENNReal.ofReal
        (μ[fun v => (genLimit α x (ξ v) (ζ v) m).toReal | ⨆ s, enrichedFiltration α x ξ ζ s] w))) := by
  have := (h.isDriver []).isProbabilityMeasure
  let F : Filtration ℕ mΩ :=
    ⟨enrichedFiltration α x ξ ζ ∘ t, (monotone_enrichedFiltration α x).comp ht,
      fun n => enrichedFiltration_le h α x (t n)⟩
  let Z (w : Ω) := (genLimit α x (ξ w) (ζ w) m).toReal
  have hs : (⨆ n, F n) = ⨆ s, enrichedFiltration α x ξ ζ s := by
    refine le_antisymm (iSup_le fun n => le_iSup (enrichedFiltration α x ξ ζ) (t n)) ?_
    refine iSup_le fun s => ?_
    obtain ⟨n, hn⟩ := ((tendsto_atTop.mp hcof) s).exists
    exact (monotone_enrichedFiltration α x hn).trans (le_iSup (fun n => F n) n)
  have he (n : ℕ) : μ[Z | F n] =ᵐ[μ] fun w => (popSum α x (ξ w) (ζ w) m (t n)).toReal := by
    filter_upwards [condExp_genLimit_eq_area_add_popSum_of_nonneg h ha hm hx hα hA (t n),
      ae_areaMeasure_finiteTime_eq_zero h ha hm hx hα hA] with w hw hz
    have hz' : A w {l | leafBirthTime α x (ξ w) (ζ w) l ≤ t n} = 0 :=
      le_antisymm ((measure_mono fun l (hl : leafBirthTime α x (ξ w) (ζ w) l ≤ t n) =>
        hl.trans_lt ENNReal.coe_lt_top).trans_eq hz) bot_le
    have hnF : F n = enrichedFiltration α x ξ ζ (t n) := rfl
    rw [hnF]
    change μ[fun v => (genLimit α x (ξ v) (ζ v) m).toReal | enrichedFiltration α x ξ ζ (t n)] w = _
    simpa only [hz', ENNReal.toReal_zero, zero_add] using hw
  have hfin (n : ℕ) : ∀ᵐ w ∂μ, popSum α x (ξ w) (ζ w) m (t n) < ⊤ :=
    ae_lt_top (measurable_popSum h α x m (t n)) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (lintegral_popSum_le h ⟨hm.1.le, hm.2.2.1⟩ ha.1 hx (t n)))
  have hlim := tendsto_ae_condExp (ℱ := F) (μ := μ) Z
  rw [hs] at hlim
  filter_upwards [ae_all_iff.mpr he, ae_all_iff.mpr hfin, hlim] with w he' hf' hw
  refine ((ENNReal.continuous_ofReal.tendsto _).comp hw).congr fun n => ?_
  change ENNReal.ofReal (μ[Z | F n] w) = _
  rw [he' n, ENNReal.ofReal_toReal (hf' n).ne]

end GrowthFragmentationMartingales.N26
