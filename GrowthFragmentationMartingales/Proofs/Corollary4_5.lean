/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Statements.Section6
public import GrowthFragmentationMartingales.Proofs.Corollary4_4
public import GrowthFragmentationMartingales.Proofs.S42.Extinction
public import GrowthFragmentationMartingales.Proofs.S42.GenerationLifetime
public import GrowthFragmentationMartingales.Proofs.S42.SubcriticalGeneration
public import GrowthFragmentationMartingales.Proofs.S42.GenerationLifetimeMoments
public import GrowthFragmentationMartingales.Proofs.S42.UnitLifetimeMoments
public import GrowthFragmentationMartingales.Proofs.S42.ExtinctionBranching
public import GrowthFragmentationMartingales.Proofs.S42.SubcriticalCompensation
public import GrowthFragmentationMartingales.Proofs.S42.KillingRate
public import GrowthFragmentationMartingales.Proofs.S42.PopulationKillingRate
public import GrowthFragmentationMartingales.Proofs.S42.KillingPowerDecay
public import GrowthFragmentationMartingales.Proofs.S42.SurvivalTilt
public import GrowthFragmentationMartingales.Proofs.S42.PowerDecay
public import GrowthFragmentationMartingales.Proofs.S42.PopulationPowerTest
public import GrowthFragmentationMartingales.Proofs.S42.TiltedPowerTightness
public import GrowthFragmentationMartingales.Proofs.ExistsTiltedLaw
public import GrowthFragmentationMartingales.Proofs.T42.SideLawTransfer
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Proof of `Corollary4_5`

The upper bound is proved here. The lower bound uses the tilted
population convergence from Corollary 4.4.

Done here:
* `N28.measure_extinction_gt_eq`: self-similarity and absorption of the population,
  `ℙ_1(ϵ > t) = ℙ_{t^{1/α}}(some cell is alive at time 1)` on any realization of the cell system.
  It combines the pathwise scaling `N28.extinction_gt_iff_scaled` (`c ϵ^{(mx)} = ϵ^{(x)}`,
  `c = m^α`) with `N28.lt_extinctionTime_iff` (`ϵ > t` iff some cell is alive at `t`).
* The subcritical population bound `N28.lintegral_popSum_le_sub`
  (`E_x[F_q(𝐗(t))] ≤ x^q` for `κ(q) ≤ 0`), used for `u_q` in the upper bound.

* `N28.tilted_measure_popEvent` gives the upper-root population power as the fixed-time
  change of measure. `N28.eventual_extinction_lower_of_tilted_small_pop` reduces the lower
  bound to a bounded power event of uniformly positive tilted probability for small masses.
* `N28.exists_power_decay_of_dissipation` gives the scalar polynomial bound from the
  interval inequality in the upper-bound argument.

* `N28.eventual_tilted_small_power` deduces the uniform tilted probability
  estimate from Corollary 4.4. `N28.eventual_extinction_lower_of_corollary4_4`
  then gives the lower bound on every driving realization.
* `N28.extinctionTime_le_tsum_generationLifetime` bounds the extinction
  time by the sum of generation-wise lifetime suprema.

* `N28.lintegral_popSum_killing_interval` supplies the integrated killing-rate identity.
* `N28.lintegral_tsum_generationLifetime_moment_lt_top` gives the moment estimate
  for the sum of the generation-wise lifetime suprema.
* `N28.eventual_extinction_upper` combines the resulting polynomial power decay
  with the branching upper bound at half the observation time.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

/-- `ℙ_1(ϵ > t) = ℙ_{t^{1/α}}(∃ u, 𝒳_u` is alive at time `1)`, with the same drivers. -/
theorem measure_extinction_gt_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t) :
    μ {w | ENNReal.ofReal t < extinctionTime α 1 (ξ w) (ζ w)} =
      μ {w | ∃ u, 0 < cellAt α (t ^ (1 / α)) (ξ w) (ζ w) u 1} := by
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq]
  rw [extinction_gt_iff_scaled hα ht, ← ENNReal.coe_one,
    lt_extinctionTime_iff (fun u => (h.isDriver u).cadlag w) 1]

/-- For the extinction lower bound it suffices to find a fixed bounded
population-power event with uniformly positive tilted probability for
small initial masses. -/
theorem eventual_extinction_lower_of_tilted_small_pop {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ω α : ℝ} (hc : c.IsAdmissible ω) (hα : α < 0) (h : IsCellDriving c ξ ζ μ)
    {P : ℝ → Measure (Ω × (ℕ → ℕ))}
    (hP : ∀ x > 0, IsTiltedLaw α x ξ ζ μ ω (P x))
    {K δ : ℝ≥0} (hK : 0 < K) (hδ : 0 < δ)
    (htilt : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      (δ : ℝ≥0∞) ≤ P x {p | popSum α x (ξ p.1) (ζ p.1) ω 1 ≤ (K : ℝ≥0∞)}) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ t : ℝ in atTop,
      a * t ^ (ω / α) ≤
        (μ {w | ENNReal.ofReal t < extinctionTime α 1 (ξ w) (ζ w)}).toReal := by
  let _ := (h.isDriver []).isProbabilityMeasure
  have hx : Tendsto (fun t : ℝ => t ^ (1 / α)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [neg_neg] using
        (tendsto_rpow_neg_atTop (neg_pos.mpr (div_neg_of_pos_of_neg one_pos hα)))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact Real.rpow_pos_of_pos ht _
  refine ⟨(δ : ℝ) / K, div_pos hδ hK, ?_⟩
  filter_upwards [hx htilt, eventually_gt_atTop (0 : ℝ)] with t ht ht₀
  let x := t ^ (1 / α)
  have hx₀ : 0 < x := Real.rpow_pos_of_pos ht₀ _
  let S := {w | ∃ u, 0 < cellAt α x (ξ w) (ζ w) u 1}
  have hineq : ENNReal.ofReal (x ^ ω) * (δ : ℝ≥0∞) ≤ (K : ℝ≥0∞) * μ S :=
    (mul_le_mul_right ht _).trans (tilted_small_pop_mul_le_survival hc hx₀ hα.le h (hP x hx₀) 1 K)
  have hS : μ S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (prob_le_one)
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hS) hineq
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hx₀.le _),
    ENNReal.coe_toReal, ENNReal.coe_toReal] at hh
  rw [measure_extinction_gt_eq h hα.ne ht₀]
  change ((δ : ℝ) / K) * t ^ (ω / α) ≤ (μ S).toReal
  have he : x ^ ω = t ^ (ω / α) := by
    change (t ^ (1 / α)) ^ ω = _
    rw [← Real.rpow_mul ht₀.le, one_div, mul_comm, div_eq_mul_inv]
  rw [← he, div_mul_eq_mul_div, div_le_iff₀ (show (0 : ℝ) < K from hK)]
  nlinarith

private theorem entranceOnProduct {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} {μ : Measure B} [IsProbabilityMeasure μ] {c : Characteristics} {α : ℝ}
    {Z : A → Path} (hZ : IsEntranceLaw c α Z ν) :
    IsEntranceLaw c α (Z ∘ (Prod.fst : A × B → A)) (ν.prod μ) := by
  let _ := hZ.1
  refine ⟨inferInstance, fun t => (hZ.2.1 t).comp measurable_fst,
    Measure.quasiMeasurePreserving_fst.ae hZ.2.2.1, ?_⟩
  intro Ω _ γ η l hη k s g hg hgb
  have he : (∫ p : A × B, g (fun i => Z p.1 (s i)) ∂ν.prod μ) =
      ∫ a : A, g (fun i => Z a (s i)) ∂ν := by
    let V (a : A) := g (fun i => Z a (s i))
    have hm : Measurable V := hg.measurable.comp (Measurable.of_eval fun i => hZ.2.1 (s i))
    change (∫ p : A × B, V p.1 ∂ν.prod μ) = _
    rw [← integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable,
      (measurePreserving_fst (μ := ν) (ν := μ)).map_eq]
  simp only [Function.comp_apply]
  rw [he]
  exact hZ.2.2.2 Ω γ η l hη k s g hg hgb

private theorem cellDrivingOnProduct {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} {μ : Measure B} [IsProbabilityMeasure ν] {c : Characteristics}
    {ξ : B → Ulam → Path} {ζ : B → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) :
    IsCellDriving c (ξ ∘ (Prod.snd : A × B → B)) (ζ ∘ Prod.snd) (ν.prod μ) := by
  let _ := (h.isDriver []).isProbabilityMeasure
  let S (p : A × B) := p.2
  have hS : MeasurePreserving S (ν.prod μ) μ := measurePreserving_snd
  refine ⟨fun u => N1.driver_comp hS (h.isDriver u), ?_⟩
  let X (u : Ulam) (b : B) := (ξ b u, ζ b u)
  have hX (u : Ulam) : Measurable (X u) :=
    (Measurable.of_eval (h.isDriver u).measurable).prodMk (h.isDriver u).measurable_lifetime
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun u => (hX u).comp hS.measurable)).mpr
  change (ν.prod μ).map ((fun b u => X u b) ∘ S) =
    Measure.infinitePi (fun u => (ν.prod μ).map (X u ∘ S))
  simp_rw [← Measure.map_map (hX _) hS.measurable, hS.map_eq]
  rw [← Measure.map_map (Measurable.of_eval hX) hS.measurable, hS.map_eq]
  exact h.indep.map_fun_eq_infinitePi_map hX

private theorem survival_measure_eq {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {c : Characteristics}
    {ξ : A → Ulam → Path} {ζ : A → Ulam → ℝ≥0∞}
    {y : B → Ulam → Path} {l : B → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) (h' : IsCellDriving c y l ν) (α x : ℝ) (t : ℝ≥0) :
    μ {w | ∃ u, 0 < cellAt α x (ξ w) (ζ w) u t} =
      ν {w | ∃ u, 0 < cellAt α x (y w) (l w) u t} := by
  let D := N6.DrivingArray
  let F (d : D) (u : Ulam) := cellAt α x (fun v => (d v).1.1) (fun v => (d v).2) u t
  let S : Set D := ⋃ u : Ulam, {d | 0 < F d u}
  have hm (u : Ulam) : Measurable (fun d => F d u) :=
    N6.measurable_cellAt_param (x := fun _ : D => x) measurable_const
      (fun v => (measurable_pi_apply v).fst) (fun v => (measurable_pi_apply v).snd)
      α u measurable_const
  have hS : MeasurableSet S := MeasurableSet.iUnion fun u => measurableSet_lt measurable_const (hm u)
  have he := congrArg (fun M : Measure D => M S) (N21.map_drivingArray_eq_of_isCellDriving h h')
  rw [Measure.map_apply (N6.measurable_drivingArray h) hS,
    Measure.map_apply (N6.measurable_drivingArray h') hS] at he
  have hpre : N6.drivingArray h ⁻¹' S = {w | ∃ u, 0 < cellAt α x (ξ w) (ζ w) u t} := by
    ext w
    change N6.drivingArray h w ∈ S ↔ _
    simp only [S, mem_iUnion, mem_ofPred_eq]
    rfl
  have hpre' : N6.drivingArray h' ⁻¹' S = {w | ∃ u, 0 < cellAt α x (y w) (l w) u t} := by
    ext w
    change N6.drivingArray h' w ∈ S ↔ _
    simp only [S, mem_iUnion, mem_ofPred_eq]
    rfl
  rwa [hpre, hpre'] at he

/-- The lower bound of Corollary 4.5 follows from Corollary 4.4.
The canonical tilted law supplies the positive-size populations and the
independent product supplies the entrance population. -/
theorem eventual_extinction_lower_of_corollary4_4 (h44 : Corollary4_4)
    {c : Characteristics} {ω α : ℝ} (hc : c.IsAdmissible ω) (hα : α < 0)
    (hn : c.levy (Ioi 0) = 0)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (h : IsCellDriving c ξ ζ μ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ t : ℝ in atTop,
      a * t ^ (ω / α) ≤ (μ {w | ENNReal.ofReal t < extinctionTime α 1 (ξ w) (ζ w)}).toReal := by
  obtain ⟨c', _, _, _, hs, _⟩ := lemma2_1_analytic c ω hc
  obtain ⟨A, mA, ν, Z, hZ⟩ := existsEntranceLaw_proof c c' ω α hc hα
    (spineNonLattice_of_levy_Ioi_eq_zero hc hn) hs
  obtain ⟨B, mB, μ', y, l, hB, hTilt⟩ := existsTiltedLaw_proof c ω α hc
  let _ := mA
  let _ := mB
  let _ := hZ.1
  let _ := (hB.isDriver []).isProbabilityMeasure
  let Y (p : A × B) := y p.2
  let L (p : A × B) := l p.2
  let Z₀ (p : A × B) := Z p.1
  have h₀ : IsCellDriving c Y L (ν.prod μ') := cellDrivingOnProduct hB
  have hZ₀ : IsEntranceLaw c' α Z₀ (ν.prod μ') := entranceOnProduct hZ
  have hy : Measurable (fun w : B => (y w, l w)) :=
    (Measurable.of_eval fun u => Measurable.of_eval (hB.isDriver u).measurable).prodMk
      (Measurable.of_eval fun u => (hB.isDriver u).measurable_lifetime)
  have hi : IndepFun Z₀ (fun p => (Y p, L p)) (ν.prod μ') :=
    indepFun_prod (Measurable.of_eval hZ.2.1) hy
  classical
  let P (x : ℝ) : Measure (B × (ℕ → ℕ)) := if hx : 0 < x then (hTilt x hx).choose else 0
  have hP (x : ℝ) (hx : 0 < x) : IsTiltedLaw α x y l μ' ω (P x) := by
    rw [show P x = (hTilt x hx).choose from dite_eq_left hx]
    exact (hTilt x hx).choose_spec.2
  obtain ⟨K, δ, hK, hδ, ht⟩ := eventual_tilted_small_power h44 hc hα hn hs hB hP hZ₀ h₀ hi
  obtain ⟨a, ha, he⟩ := eventual_extinction_lower_of_tilted_small_pop hc hα hB hP hK hδ ht
  refine ⟨a, ha, ?_⟩
  filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with t ht ht₀
  rw [measure_extinction_gt_eq hB hα.ne ht₀] at ht
  rw [measure_extinction_gt_eq h hα.ne ht₀, survival_measure_eq h hB]
  exact ht

/-- The upper bound of Corollary 4.5 follows from the subcritical
killing-rate identity and the extinction moment. -/
theorem eventual_extinction_upper {c : Characteristics} {ω α : ℝ} (hc : c.IsAdmissible ω)
    (hα : α < 0) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (h : IsCellDriving c ξ ζ μ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t : ℝ in atTop,
      (μ {w | ENNReal.ofReal t < extinctionTime α 1 (ξ w) (ζ w)}).toReal ≤ b * t ^ (ω / α) := by
  obtain ⟨q, hq, hk⟩ := N26.exists_subcritical_power hc.2 hc.2.1
  have hq₀ : 0 < q := (le_max_left 0 0).trans_lt hq.1
  let p := q / (-α)
  have hp : 0 < p := div_pos hq₀ (neg_pos.mpr hα)
  have hpq : -(α * p) = q := by
    unfold p
    field_simp [hα.ne]
  have hpexp : -p = q / α := by simp [p, div_neg]
  let M := ∫⁻ w, extinctionTime α 1 (ξ w) (ζ w) ^ p ∂μ
  have hM : M ≠ ⊤ := (lintegral_extinctionTime_moment_lt_top h hc hα hq₀ hq.2 hk zero_le_one).ne
  obtain ⟨C, hC, hdec⟩ := exists_linIntegral_popSum_power_decay h hc hα hq₀ hq.2 hk
  let b := (1 + M.toReal) * C * (2 : ℝ) ^ (-(ω / α))
  have hb : 0 < b := mul_pos (mul_pos (by linarith [ENNReal.toReal_nonneg (a := M)]) hC)
    (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨b, hb, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
  let s := (t / 2).toNNReal
  have hts : (s : ℝ) = t / 2 := Real.coe_toNNReal _ (by linarith)
  have hs₁ : 1 ≤ s := NNReal.coe_le_coe.mp (by rw [NNReal.coe_one, hts]; linarith)
  have hs₀ : 0 < s := zero_lt_one.trans_le hs₁
  have htime : ((s + s : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_add, hts]
    exact congrArg ENNReal.ofReal (by ring)
  have hB := measure_survival_le_moment_popSum (α := α) h hc hp s hs₀
  rw [htime, hpq] at hB
  have hUfin : (∫⁻ w, popSum α 1 (ξ w) (ζ w) q s ∂μ) ≠ ⊤ := ne_top_of_le_ne_top
    ENNReal.one_ne_top (by simpa [N20.birthWeight] using lintegral_popSum_le_sub (α := α) h hq₀.le hk.le hc.1 1 s)
  have hspos : (s : ℝ≥0∞) ^ p ≠ 0 := (ENNReal.rpow_pos (p := p) (ENNReal.coe_pos.mpr hs₀) ENNReal.coe_ne_top).ne'
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.div_ne_top hM hspos) hUfin) hB
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ← ENNReal.toReal_rpow, ENNReal.coe_toReal] at he
  have hden : 0 < (s : ℝ) ^ p := Real.rpow_pos_of_pos hs₀ _
  have hle : M.toReal / (s : ℝ) ^ p ≤ (1 + M.toReal) * (s : ℝ) ^ (-p) := by
    rw [Real.rpow_neg (show 0 ≤ (s : ℝ) from s.coe_nonneg), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hden.le)
  calc
    _ ≤ (M.toReal / (s : ℝ) ^ p) * (∫⁻ w, popSum α 1 (ξ w) (ζ w) q s ∂μ).toReal := he
    _ ≤ ((1 + M.toReal) * (s : ℝ) ^ (-p)) * (C * (s : ℝ) ^ ((ω - q) / α)) :=
      mul_le_mul hle (hdec s hs₁) ENNReal.toReal_nonneg (by positivity)
    _ = b * t ^ (ω / α) := by
      have hh : (s : ℝ) ^ (-p) * (s : ℝ) ^ ((ω - q) / α) = (s : ℝ) ^ (ω / α) := by
        rw [← Real.rpow_add (show 0 < (s : ℝ) from hs₀), hpexp, ← add_div]
        congr 1
        ring
      rw [mul_mul_mul_comm, hh, hts, Real.div_rpow (by linarith : 0 ≤ t) (by norm_num),
        div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      unfold b
      ring

end GrowthFragmentationMartingales.N28

namespace GrowthFragmentationMartingales

/-- Corollary 4.5 follows from the positive-start convergence in Corollary 4.4. -/
theorem corollary4_5_of_corollary4_4 (h44 : Corollary4_4) : Corollary4_5 := by
  intro c ω α hc hα hn Ω _ μ ξ ζ h
  obtain ⟨a, ha, hlower⟩ := N28.eventual_extinction_lower_of_corollary4_4 h44 hc hα hn h
  obtain ⟨b, hb, hupper⟩ := N28.eventual_extinction_upper hc hα h
  exact ⟨a, b, ha, hb, hlower.and hupper⟩

/-- **Corollary 4.5** (`C4`). -/
theorem corollary4_5_proof : Corollary4_5 :=
  corollary4_5_of_corollary4_4 corollary4_4_proof

end GrowthFragmentationMartingales
