/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T33.EsscherHorizon

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.P52

open N13 (esscherDensity measurable_esscherDensity)

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {c d : Characteristics}
  {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} {η : Ω' → Path} {ζ' : Ω' → ℝ≥0∞}
  {w p : ℝ}

/-- The increment tilt follows from only a finite Laplace interval for the
two driving laws. -/
theorem map_increment_esscher_of_mgf
    (hξ : IsDriver c ξ ζ μ) (hη : IsDriver d η ζ' ν)
    {r : ℝ} (hr : 0 < r)
    (hstrip : ∀ q ∈ Icc 0 r, 0 ≤ q + w ∧ c.Psi (q + w) ≠ ⊤ ∧ d.Psi q ≠ ⊤ ∧
      (c.Psi (q + w)).toReal + c.killing - p = (d.Psi q).toReal + d.killing)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (μ.withDensity (fun ω => esscherDensity w p (t - s : ℝ) (ξ ω t - ξ ω s))).map
      (fun ω => ξ ω t - ξ ω s) = ν.map (fun ω => η ω t - η ω s) := by
  let X (ω : Ω) := ξ ω t - ξ ω s
  let Y (ω : Ω') := η ω t - η ω s
  let Δ := (t : ℝ) - s
  let D (ω : Ω) := esscherDensity w p Δ (X ω)
  let P := μ.withDensity D
  have hX : Measurable X := (hξ.measurable t).sub (hξ.measurable s)
  have hY : Measurable Y := (hη.measurable t).sub (hη.measurable s)
  have hD : Measurable D := (measurable_esscherDensity w p Δ).comp hX
  have hp (q : ℝ) (hq : q ∈ Icc 0 r) :
      mgf X P q = Real.exp (Δ * ((d.Psi q).toReal + d.killing)) := by
    change (∫ ω, Real.exp (q * X ω) ∂(μ.withDensity D)) = _
    rw [integral_withDensity_eq_integral_toReal_smul hD
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have he (ω : Ω) : (D ω).toReal • Real.exp (q * X ω) =
        Real.exp (-(Δ * p)) * Real.exp ((q + w) * X ω) := by
      dsimp only [D, esscherDensity, smul_eq_mul]
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    simp_rw [he, integral_const_mul]
    change Real.exp (-(Δ * p)) * mgf X μ (q + w) = _
    obtain ⟨hq0, hqfin, _, hshift⟩ := hstrip q hq
    rw [hξ.laplace s t hst (q + w) hq0 hqfin, ← Real.exp_add]
    rw [← hshift]
    congr 1
    unfold Δ
    ring
  have hEq (q : ℝ) (hq : q ∈ Icc 0 r) : mgf X P q = mgf Y ν q := by
    rw [hp q hq, hη.laplace s t hst q hq.1 (hstrip q hq).2.2.1]
  have hP : IsProbabilityMeasure P := by
    let := hη.isProbabilityMeasure
    have h := hEq 0 ⟨le_rfl, hr.le⟩
    simp only [mgf_zero', measureReal_def, measure_univ, ENNReal.toReal_one] at h
    have hfin : P univ ≠ ⊤ := by intro hh; simp [hh] at h
    exact ⟨by rw [← ENNReal.ofReal_toReal hfin, h, ENNReal.ofReal_one]⟩
  let := hη.isProbabilityMeasure
  change P.map X = ν.map Y
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 hP
  have : IsProbabilityMeasure (ν.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 hη.isProbabilityMeasure
  apply Measure.ext_of_charFun
  funext u
  rw [← complexMGF_mul_I hX.aemeasurable, ← complexMGF_mul_I hY.aemeasurable]
  apply N4.complexMGF_eq_imaginary_of_mgf hX hY hr hEq
  intro q hq
  rw [hp q hq]
  exact Real.exp_pos _

/-- On a deterministic partition, the endpoint tilt changes each independent increment
to its Esscher law. -/
private theorem map_partition_esscher_of_increment
    (hξ : IsDriver c ξ ζ μ) (hη : IsDriver d η ζ' ν)
    (hinc : ∀ s t : ℝ≥0, s ≤ t →
      (μ.withDensity (fun v => esscherDensity w p (t - s : ℝ) (ξ v t - ξ v s))).map
        (fun v => ξ v t - ξ v s) = ν.map (fun v => η v t - η v s))
    {k : ℕ} (a : Fin (k + 1) → ℝ≥0) (ha : Monotone a) (ha0 : a 0 = 0) :
    (μ.withDensity (fun v => esscherDensity w p
      (a (Fin.last k) : ℝ) (ξ v (a (Fin.last k))))).map
      (fun v (i : Fin k) => ξ v (a i.succ) - ξ v (a i.castSucc)) =
    ν.map (fun v (i : Fin k) => η v (a i.succ) - η v (a i.castSucc)) := by
  classical
  let X (i : Fin k) (v : Ω) := ξ v (a i.succ) - ξ v (a i.castSucc)
  let Y (i : Fin k) (v : Ω') := η v (a i.succ) - η v (a i.castSucc)
  let Δ (i : Fin k) := ((a i.succ : ℝ) - a i.castSucc)
  let D (i : Fin k) (v : Ω) := esscherDensity w p (Δ i) (X i v)
  let W (v : Ω) := esscherDensity w p (a (Fin.last k)) (ξ v (a (Fin.last k)))
  have hX (i : Fin k) : Measurable (X i) := (hξ.measurable _).sub (hξ.measurable _)
  have hY (i : Fin k) : Measurable (Y i) := (hη.measurable _).sub (hη.measurable _)
  have hD (i : Fin k) : Measurable (D i) := (measurable_esscherDensity _ _ _).comp (hX i)

  have hfactor (v : Ω) : W v = ∏ i, D i v := by
    have telescoping (g : Fin (k + 1) → ℝ) :
        (∑ i : Fin k, (g i.succ - g i.castSucc)) = g (Fin.last k) - g 0 := by
      let f (n : ℕ) := g ⟨min n k, Nat.lt_succ_of_le (min_le_right n k)⟩
      calc
        _ = ∑ i : Fin k, (f (i.val + 1) - f i.val) := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [f, min_eq_left (Nat.succ_le_of_lt i.isLt), min_eq_left i.isLt.le]
          rfl
        _ = g (Fin.last k) - g 0 := by
          rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1) - f i), Finset.sum_range_sub]
          simp [f, Fin.last]
    have hsumX : (∑ i, X i v) = ξ v (a (Fin.last k)) := by
      simpa only [X, ha0, hξ.zero, sub_zero] using telescoping (fun j => ξ v (a j))
    have hsumd : (∑ i, Δ i) = (a (Fin.last k) : ℝ) := by
      simpa only [Δ, ha0, NNReal.coe_zero, sub_zero] using telescoping (fun j => (a j : ℝ))
    unfold W D esscherDensity
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsumX, hsumd]
  have hi := hξ.indep k a ha
  have hj := hη.indep k a ha
  let := hη.isProbabilityMeasure
  have (i : Fin k) : IsProbabilityMeasure (ν.map (Y i)) :=
    (Measure.isProbabilityMeasure_map_iff (hY i).aemeasurable).2 hη.isProbabilityMeasure
  change (μ.withDensity W).map (fun v i => X i v) = ν.map (fun v i => Y i v)
  rw [hj.map_fun_eq_pi_map (fun i => (hY i).aemeasurable)]
  symm
  apply Measure.pi_eq
  intro B hB
  have hm : Measurable (fun v i => X i v) := Measurable.of_eval hX
  have hmB : MeasurableSet ((fun v i => X i v) ⁻¹' (univ.pi B)) :=
    hm (MeasurableSet.univ_pi hB)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hB), withDensity_apply W hmB,
    ← lintegral_indicator hmB]
  let J (i : Fin k) (v : Ω) := ((X i) ⁻¹' B i).indicator (D i) v
  have hJ (i : Fin k) : Measurable (J i) := (hD i).indicator (hX i (hB i))
  have hind : iIndepFun J μ := by
    refine hi.comp (fun i z => (B i).indicator (esscherDensity w p (Δ i)) z) ?_
    exact fun i => (measurable_esscherDensity _ _ _).indicator (hB i)
  have he (v : Ω) : (((fun v i => X i v) ⁻¹' univ.pi B).indicator W) v =
      ∏ i, J i v := by
    simp only [J, indicator, mem_preimage, mem_univ_pi, Fintype.prod_ite_zero, hfactor]
    by_cases hv : ∀ i, X i v ∈ B i <;> simp [hv]
  simp_rw [he, lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ J hind hJ]
  apply Finset.prod_congr rfl
  intro i _
  rw [show (∫⁻ v, J i v ∂μ) = (μ.withDensity (D i)).map (X i) (B i) from by
    rw [Measure.map_apply (hX i) (hB i), withDensity_apply (D i) (hX i (hB i)),
      lintegral_indicator (hX i (hB i))]]
  exact congrArg (fun m => m (B i))
    (hinc _ _ (ha (Fin.castSucc_le_succ i)))


private theorem sum_prefix_increments {k : ℕ} (a : Fin (k + 1) → ℝ≥0)
    (y : Path) (ha : y (a 0) = 0) (j : Fin (k + 1)) :
    (∑ i : Fin j.val,
      (y (a ⟨i.val + 1, by omega⟩) - y (a ⟨i.val, by omega⟩))) = y (a j) := by
  let g (i : ℕ) := y (a ⟨min i k, by omega⟩)
  have he : (∑ i : Fin j.val,
      (y (a ⟨i.val + 1, by omega⟩) - y (a ⟨i.val, by omega⟩))) =
      ∑ i : Fin j.val, (g (i.val + 1) - g i.val) := by
    apply Finset.sum_congr rfl
    intro i _
    have hi : i.val + 1 ≤ k := by omega
    simp only [g, min_eq_left hi, min_eq_left (show i.val ≤ k by omega)]
  rw [he, Fin.sum_univ_eq_sum_range (fun i => g (i + 1) - g i), Finset.sum_range_sub]
  have hj : j.val ≤ k := by omega
  simp [g, min_eq_left hj, ha]

/-- At a prescribed Lévy time, the exponential density of the mother endpoint transforms the
law of the entire history up to that time into the Esscher law. -/
theorem map_horizon_esscher_of_increment
    (hξ : IsDriver c ξ ζ μ) (hη : IsDriver d η ζ' ν)
    (hinc : ∀ s t : ℝ≥0, s ≤ t →
      (μ.withDensity (fun v => esscherDensity w p (t - s : ℝ) (ξ v t - ξ v s))).map
        (fun v => ξ v t - ξ v s) = ν.map (fun v => η v t - η v s))
    (T : ℝ≥0) :
    (μ.withDensity (fun v =>
      esscherDensity w p T (ξ v T))).map
      (fun v (s : Iic T) => ξ v s.1) =
    ν.map (fun v (s : Iic T) => η v s.1) := by
  classical
  let P := μ.withDensity fun v => esscherDensity w p T (ξ v T)
  let X (v : Ω) (s : Iic T) := ξ v s.1
  let Y (v : Ω') (s : Iic T) := η v s.1
  have hX : Measurable X := Measurable.of_eval fun s => hξ.measurable s.1
  have hY : Measurable Y := Measurable.of_eval fun s => hη.measurable s.1
  let F (A : Finset (Iic T)) := ν.map (fun v (s : A) => Y v s.1)
  have hfinite (A : Finset (Iic T)) :
      P.map (fun v (s : A) => X v s.1) = F A := by
    let lo : Iic T := ⟨0, (zero_le : (0 : ℝ≥0) ≤ T)⟩
    let hi : Iic T := ⟨T, le_rfl⟩
    let B := insert lo (insert hi A)
    let k := B.card - 1
    have hpos : 0 < B.card := Finset.card_pos.mpr ⟨lo, Finset.mem_insert_self _ _⟩
    have hcard : B.card = k + 1 := by dsimp [k]; omega
    let e : Fin (k + 1) ≃o B := B.orderIsoOfFin hcard
    let a (i : Fin (k + 1)) := (e i).val.val
    have ha : Monotone a := fun _ _ h => e.monotone h
    let il := e.symm ⟨lo, Finset.mem_insert_self _ _⟩
    let iu := e.symm ⟨hi, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    have hal : a il = 0 := congrArg (fun z : B => z.val.val) (e.apply_symm_apply _)
    have hau : a iu = T := congrArg (fun z : B => z.val.val) (e.apply_symm_apply _)
    have ha0 : a 0 = 0 := le_antisymm ((ha (Fin.zero_le il)).trans_eq hal) zero_le
    have haT : a (Fin.last k) = T :=
      le_antisymm (e (Fin.last k)).val.2 (hau.symm.trans_le (ha (Fin.le_last iu)))
    let idx (s : A) : Fin (k + 1) :=
      e.symm ⟨s.val, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem s.2)⟩
    have hidx (s : A) : a (idx s) = s.val.val :=
      congrArg (fun z : B => z.val.val) (e.apply_symm_apply _)
    let R (b : Fin k → ℝ) (s : A) : ℝ :=
      ∑ j : Fin (idx s).val, b ⟨j.val, by have := (idx s).isLt; omega⟩
    have hR : Measurable R := Measurable.of_eval fun _ => by dsimp [R]; fun_prop
    let DX (v : Ω) (i : Fin k) := ξ v (a i.succ) - ξ v (a i.castSucc)
    let DY (v : Ω') (i : Fin k) := η v (a i.succ) - η v (a i.castSucc)
    have hDX : Measurable DX := Measurable.of_eval fun i => (hξ.measurable _).sub (hξ.measurable _)
    have hDY : Measurable DY := Measurable.of_eval fun i => (hη.measurable _).sub (hη.measurable _)
    have hReconstruct (y : Path) (hzero : y 0 = 0) (s : A) :
        R (fun i => y (a i.succ) - y (a i.castSucc)) s = y s.val.val := by
      rw [← hidx s]
      exact sum_prefix_increments a y (by rw [ha0, hzero]) (idx s)
    have hRX : R ∘ DX = (fun v (s : A) => X v s.1) :=
      funext fun v => funext (hReconstruct (ξ v) (hξ.zero v))
    have hRY : R ∘ DY = (fun v (s : A) => Y v s.1) :=
      funext fun v => funext (hReconstruct (η v) (hη.zero v))
    have hpart : P.map DX = ν.map DY := by
      simpa only [haT] using map_partition_esscher_of_increment hξ hη hinc a ha ha0
    change P.map (fun v (s : A) => X v s.1) = ν.map (fun v (s : A) => Y v s.1)
    rw [← hRX, ← hRY, ← Measure.map_map hR hDX, ← Measure.map_map hR hDY, hpart]
  let := hη.isProbabilityMeasure
  have (A : Finset (Iic T)) : IsProbabilityMeasure (F A) := by
    have hm : Measurable (fun v (s : A) => Y v s.1) := Measurable.of_eval fun s => hη.measurable s.1.1
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hη.isProbabilityMeasure
  have hP : IsProjectiveLimit (P.map X) F := by
    intro A
    rw [Measure.map_map (Measurable.of_eval fun _ => by fun_prop) hX]
    exact hfinite A
  have hν : IsProjectiveLimit (ν.map Y) F := by
    intro A
    rw [Measure.map_map (Measurable.of_eval fun _ => by fun_prop) hY]
    rfl
  exact hP.unique hν

end GrowthFragmentationMartingales.P52
