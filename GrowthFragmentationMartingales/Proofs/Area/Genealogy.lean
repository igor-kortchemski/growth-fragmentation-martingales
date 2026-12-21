/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P41.BirthMass
public import GrowthFragmentationMartingales.Proofs.P41.CellObservations
public import GrowthFragmentationMartingales.Proofs.L23.Generations
public import Mathlib.Probability.Martingale.Convergence

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N26

open N5 N6 N19 N20

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

@[expose] def previous (h : IsCellDriving c ξ ζ μ) (n : ℕ) (w : Ω) :
    {v : Ulam // v.length < n} → KilledDriver := fun v => drivingArray h w v

theorem measurable_previous (h : IsCellDriving c ξ ζ μ) (n : ℕ) :
    Measurable (previous h n) := Measurable.of_eval fun v => (measurable_drivingArray h).eval (a := v.val)

@[expose] noncomputable def previousFiltration (h : IsCellDriving c ξ ζ μ) : Filtration ℕ mΩ where
  seq n := MeasurableSpace.comap (previous h n) inferInstance
  mono' i j hij := by
    let f (d : {v : Ulam // v.length < j} → KilledDriver) (v : {v : Ulam // v.length < i}) :=
      d ⟨v.val, v.property.trans_le hij⟩
    have hf : Measurable f := Measurable.of_eval fun v => measurable_pi_apply _
    change MeasurableSpace.comap (f ∘ previous h j) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hf.comap_le
  le' n := (measurable_previous h n).comap_le

private noncomputable def previousSize (α x : ℝ) {n : ℕ}
    (d : {v : Ulam // v.length < n} → KilledDriver) : (u : Ulam) → u.length ≤ n → ℝ
  | [], _ => x
  | j :: u, hu =>
    let h := Nat.lt_of_succ_le hu
    let a := d ⟨u, h⟩
    negJumpSize (cellProcess α (previousSize α x d u h.le) a.1.1 a.2) j

private theorem measurable_previousSize (α x : ℝ) {n : ℕ} (u : Ulam) (hu : u.length ≤ n) :
    Measurable (fun d => previousSize α x d u hu) := by
  induction u with
  | nil => exact measurable_const
  | cons j u ih =>
    have h := Nat.lt_of_succ_le hu
    have hd := measurable_pi_apply (⟨u, h⟩ : {v : Ulam // v.length < n}) (X := fun _ => KilledDriver)
    exact (measurable_ranked_cellProcess (ih h.le) hd.fst hd.snd α j).2

private theorem previousSize_eq (h : IsCellDriving c ξ ζ μ) (α x : ℝ) {n : ℕ}
    (w : Ω) (u : Ulam) (hu : u.length ≤ n) :
    previousSize α x (previous h n w) u hu = initialSize α x (ξ w) (ζ w) u := by
  induction u with
  | nil => rfl
  | cons j u ih =>
    have hle := Nat.lt_of_succ_le hu
    have he : cell α x (ξ w) (ζ w) u =
        cellProcess α (initialSize α x (ξ w) (ζ w) u) (ξ w u) (ζ w u) := by cases u <;> rfl
    change negJumpSize (cellProcess α (previousSize α x (previous h n w) u hle.le)
      (ξ w u) (ζ w u)) j = negJumpSize (cell α x (ξ w) (ζ w) u) j
    rw [ih hle.le, he]

/-- The drivers through generation `k` determine its cell histories. -/
theorem genFiltration_le_previousFiltration (h : IsCellDriving c ξ ζ μ) (α x : ℝ)
    {k n : ℕ} (hkn : k < n) : genFiltration α x ξ ζ k ≤ previousFiltration h n := by
  apply iSup₂_le
  intro u hu
  apply iSup_le
  intro t
  have hu' := hu.trans_lt hkn
  let eval (d : {v : Ulam // v.length < n} → KilledDriver) := d ⟨u, hu'⟩
  have heval : Measurable eval := measurable_pi_apply _
  let C (d : {v : Ulam // v.length < n} → KilledDriver) :=
    cellProcess α (previousSize α x d u hu'.le) (eval d).1.1 (eval d).2 t
  have hC : Measurable C := measurable_cellProcess_eval (measurable_previousSize α x u hu'.le)
    heval.fst heval.snd measurable_const α
  have he (w : Ω) : cell α x (ξ w) (ζ w) u t = C (previous h n w) := by
    have H : cell α x (ξ w) (ζ w) u =
        cellProcess α (initialSize α x (ξ w) (ζ w) u) (ξ w u) (ζ w u) := by cases u <;> rfl
    rw [H]
    change _ = cellProcess α (previousSize α x (previous h n w) u hu'.le) (ξ w u) (ζ w u) t
    rw [previousSize_eq]
  change MeasurableSpace.comap (fun w => cell α x (ξ w) (ζ w) u t) _ ≤ _
  simp_rw [he]
  change MeasurableSpace.comap (C ∘ previous h n) _ ≤ MeasurableSpace.comap (previous h n) _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hC.comap_le

/-- Birth sizes at depth at most `n` are measurable with respect to the preceding drivers. -/
theorem measurable_initialSize_previousFiltration (h : IsCellDriving c ξ ζ μ) (α x : ℝ)
    {n : ℕ} (u : Ulam) (hu : u.length ≤ n) :
    Measurable[previousFiltration h n, inferInstance] (fun w => initialSize α x (ξ w) (ζ w) u) := by
  simp_rw [← previousSize_eq h α x (n := n) _ u hu]
  exact (measurable_previousSize α x u hu).comp (comap_measurable (previous h n))

/-- The nonnegative generation sums are measurable on the driving probability space. -/
theorem measurable_genSum (h : IsCellDriving c ξ ζ μ) (α x q : ℝ) (n : ℕ) :
    Measurable (fun w => genSum α x (ξ w) (ζ w) q n) :=
  Measurable.tsum fun u => (N20.measurable_birthWeight q).comp (measurable_cell_eval h α x u 0)

/-- For any positive root, the initial-size version of the generation sums is a martingale with
respect to the drivers strictly before that generation. -/
private theorem martingale_generationBirthMass (h : IsCellDriving c ξ ζ μ) {q : ℝ}
    (hq : c.IsRoot q) (hneg : c.levy (Iio 0) ≠ 0) (α x : ℝ) :
    Martingale (fun n w => (generationBirthMass α x q (drivingArray h w) n).toReal)
      (previousFiltration h) μ := by
  classical
  have := (h.isDriver []).isProbabilityMeasure
  let B (n : ℕ) (w : Ω) := generationBirthMass α x q (drivingArray h w) n
  have hB (n : ℕ) : Measurable (B n) := measurable_generationBirthMass measurable_const
    (measurable_drivingArray h) α q n
  have hmean (n : ℕ) : (∫⁻ w, B n w ∂μ) = N20.birthWeight q x := by
    calc
      _ = ∫⁻ D, generationBirthMass α x q D n ∂μ.map (drivingArray h) :=
        (lintegral_map (measurable_generationBirthMass (x := fun _ => x) measurable_const measurable_id α q n)
          (measurable_drivingArray h)).symm
      _ = _ := lintegral_generationBirthMass h hq hneg α x n
  have hfin (n : ℕ) : (∫⁻ w, B n w ∂μ) ≠ ⊤ := by
    rw [hmean]; simp [N20.birthWeight, apply_ite (· = ⊤)]
  have heq (n : ℕ) : B n =ᵐ[μ] fun w => genSum α x (ξ w) (ζ w) q n := by
    filter_upwards [ae_all_iff.mpr (ae_birthWeight_cell_zero h α x q)] with w hw
    exact tsum_congr fun u => (hw u.val).symm
  refine martingale_of_setIntegral_eq_succ (f := fun n w => (B n w).toReal) ?_
    (fun n => integrable_toReal_of_lintegral_ne_top (hB n).aemeasurable (hfin n)) ?_
  · intro n
    let F (d : {u : Ulam // u.length < n} → KilledDriver) :=
      (∑' u : {u : Ulam // u.length = n}, N20.birthWeight q (previousSize α x d u u.property.le)).toReal
    have hF : Measurable F := (Measurable.tsum fun (u : {u : Ulam // u.length = n}) => (N20.measurable_birthWeight q).comp
      (measurable_previousSize α x u u.property.le)).ennreal_toReal
    have he : (fun w => (B n w).toReal) = F ∘ previous h n := by
      funext w
      simp only [F, B, Function.comp_apply, generationBirthMass, previousSize_eq]
      rfl
    change StronglyMeasurable[(previousFiltration h) n] (fun w => (B n w).toReal)
    rw [he]
    exact (hF.comp (show Measurable[(previousFiltration h) n, _] (previous h n) from fun s hs => ⟨s, hs, rfl⟩)).stronglyMeasurable
  · intro n s hs
    obtain ⟨S, hS, rfl⟩ := hs
    let a (u : {u : Ulam // u.length = n}) (w : Ω) := N20.birthWeight q (initialSize α x (ξ w) (ζ w) u)
    let b (u : {u : Ulam // u.length = n}) (w : Ω) := driverJumpPowerSum q (ξ w u) (ζ w u) ⊤
    let s := previous h n ⁻¹' S
    have hms : MeasurableSet s := measurable_previous h n hS
    have ha (u : {u : Ulam // u.length = n}) : Measurable (a u) :=
      (N20.measurable_birthWeight q).comp (measurable_initialSize_array measurable_const (measurable_drivingArray h) α u)
    have hb (u : {u : Ulam // u.length = n}) : Measurable (b u) :=
      (measurable_driverJumpPowerSum q ⊤).comp
        ((h.isDriver u).measurable_lifetime.prodMk (N4.measurable_driverPath (h.isDriver u)))
    have hsuc : B (n + 1) =ᵐ[μ] fun w => ∑' u, a u w * b u w :=
      (heq (n + 1)).trans (ae_genSum_succ h hq hneg α x n)
    have he (u : {u : Ulam // u.length = n}) :
        (∫⁻ w in s, a u w * b u w ∂μ) = ∫⁻ w in s, a u w ∂μ := by
      let f (d : {v : Ulam // v.length < n} → KilledDriver) :=
        S.indicator (fun d => N20.birthWeight q (previousSize α x d u u.property.le)) d
      have hf : Measurable f := ((N20.measurable_birthWeight q).comp
        (measurable_previousSize α x u u.property.le)).indicator hS
      have hd : Disjoint {v : Ulam | v.length < n} {v : Ulam | v.length = n} :=
        Set.disjoint_left.mpr fun _ hlt he => hlt.ne he
      have hind := (iIndepFun_drivingArray h).indepFun_set _ _ hd
        (fun v => (measurable_drivingArray h).eval (a := v))
      have hg : Measurable (fun d : {v : Ulam // v.length = n} → KilledDriver =>
          driverJumpPowerSum q (d u).1.1 (d u).2 ⊤) :=
        (measurable_driverJumpPowerSum q ⊤).comp
          ((measurable_snd.prodMk measurable_fst).comp (measurable_pi_apply u))
      have hI : IndepFun (s.indicator (a u)) (b u) μ := by
        convert hind.comp hf hg using 1
        · funext w
          change s.indicator (a u) w = f (previous h n w)
          dsimp only [f]
          by_cases hw : w ∈ s
          · rw [indicator_of_mem hw, indicator_of_mem (show previous h n w ∈ S from hw)]
            exact (congrArg (N20.birthWeight q) (previousSize_eq h α x w u u.property.le)).symm
          · rw [indicator_of_notMem hw, indicator_of_notMem (show previous h n w ∉ S from hw)]
        · rfl
      rw [← lintegral_indicator hms, ← lintegral_indicator hms]
      simp_rw [indicator_mul_left]
      rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' ((ha u).indicator hms).aemeasurable
        (hb u).aemeasurable hI, lintegral_driverJumpPowerSum_top (h.isDriver u) hq hneg, mul_one]
    have hstep : ∫⁻ w in s, B n w ∂μ = ∫⁻ w in s, B (n + 1) w ∂μ := by
      calc
        _ = ∑' u, ∫⁻ w in s, a u w ∂μ := lintegral_tsum (fun u => (ha u).aemeasurable)
        _ = ∑' u, ∫⁻ w in s, a u w * b u w ∂μ := tsum_congr fun u => (he u).symm
        _ = ∫⁻ w in s, ∑' u, a u w * b u w ∂μ :=
          (lintegral_tsum (f := fun u w => a u w * b u w) (fun u => ((ha u).mul (hb u)).aemeasurable)).symm
        _ = _ := lintegral_congr_ae (ae_restrict_of_ae hsuc.symm)
    rw [integral_toReal (hB n).aemeasurable (ae_restrict_of_ae (ae_lt_top (hB n) (hfin n))),
      integral_toReal (hB (n + 1)).aemeasurable (ae_restrict_of_ae (ae_lt_top (hB (n + 1)) (hfin (n + 1)))), hstep]

/-- Nonnegative genealogical masses at a root converge almost surely to a finite limit. -/
theorem ae_genSum_tendsto (h : IsCellDriving c ξ ζ μ) {q : ℝ} (hq : c.IsRoot q)
    (hneg : c.levy (Iio 0) ≠ 0) {x : ℝ} (hx : 0 < x) (α : ℝ) :
    ∀ᵐ w ∂μ, ∃ z : ℝ≥0∞, z ≠ ⊤ ∧
      Tendsto (fun n => genSum α x (ξ w) (ζ w) q n) atTop (𝓝 z) := by
  have := (h.isDriver []).isProbabilityMeasure
  let B (n : ℕ) (w : Ω) := generationBirthMass α x q (drivingArray h w) n
  have heq (n : ℕ) : B n =ᵐ[μ] fun w => genSum α x (ξ w) (ζ w) q n := by
    filter_upwards [ae_all_iff.mpr (ae_birthWeight_cell_zero h α x q)] with w hw
    exact tsum_congr fun u => (hw u.val).symm
  have hmart := martingale_generationBirthMass h hq hneg α x
  have hB (n : ℕ) : Measurable (B n) := measurable_generationBirthMass measurable_const
    (measurable_drivingArray h) α q n
  have hmean (n : ℕ) : (∫⁻ w, B n w ∂μ) = ENNReal.ofReal (x ^ q) := by
    rw [lintegral_congr_ae (heq n), lintegral_genSum h hq hneg hx α n]
  have hfin (n : ℕ) : ∀ᵐ w ∂μ, B n w < ⊤ := ae_lt_top (hB n) (by rw [hmean]; exact ENNReal.ofReal_ne_top)
  have hnorm (n : ℕ) : eLpNorm (fun w => (B n w).toReal) 1 μ ≤ ENNReal.ofReal (x ^ q) := by
    rw [eLpNorm_one_eq_lintegral_enorm ((hB n).ennreal_toReal.stronglyMeasurable.aestronglyMeasurable), ← hmean n]
    refine lintegral_mono_ae ?_
    filter_upwards [hfin n] with w hw
    exact le_of_eq (by rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hw.ne])
  filter_upwards [hmart.submartingale.exists_ae_tendsto_of_bdd hnorm, ae_all_iff.mpr hfin, ae_all_iff.mpr heq]
    with w ⟨z, hz⟩ hf he
  refine ⟨ENNReal.ofReal z, ENNReal.ofReal_ne_top, ?_⟩
  have hc := (ENNReal.continuous_ofReal.tendsto z).comp hz
  exact hc.congr (fun n => (ENNReal.ofReal_toReal (hf n).ne).trans (he n))

end GrowthFragmentationMartingales.N26
