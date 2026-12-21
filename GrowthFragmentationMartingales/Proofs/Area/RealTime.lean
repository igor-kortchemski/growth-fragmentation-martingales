/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Area.TerminalLimit
public import GrowthFragmentationMartingales.Proofs.Area.GenerationTail

/-! # Convergence of the population weight along all real times (Theorem 3.7, `T3`)

For nonnegative index, the population weight `M⁻(t)` converges almost surely to the
genealogical terminal mass as `t → ∞` through all real times.

1. For an exponent `q` with `Ψ(q) ≤ 0`, the killed exponential `e^{q ξ(r)} 𝟙{r < ζ}` of a
   driver is a supermartingale for the past of the killed driver. Its supremum over rational
   times satisfies the weak bound `b P(sup > b) ≤ 1`, hence has finite moments of every order
   `θ < 1`.
2. By the Lamperti representation, every value of a cell is its initial size times
   `e^{ξ(r)}` for some driver time `r` before killing. With `m < q < ω₊`, the weight of a cell
   at all times is dominated by its initial weight times the `m / q`-th power of that supremum.
   Over finitely many generations these dominators have finite total mean.
3. Each cell path is right-continuous. Dominated convergence makes the weight of the first
   generations right-continuous. The deeper generations are uniformly small on bounded
   windows (`ae_tendsto_iSup_tailMass`). The weight is lower semicontinuous from the right
   (Fatou). Together with the simultaneous convergence along rational times
   (`ae_popSum_tendsto_countable`), this gives convergence along all real times.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N26

open N4 N5 N6 N20

/-! ### Rational observation times -/

/-- A surjective enumeration of the rationals. -/
@[expose] noncomputable def ratEnum : ℕ → ℚ := Classical.choose (exists_surjective_nat ℚ)

theorem ratEnum_surjective : Function.Surjective ratEnum :=
  Classical.choose_spec (exists_surjective_nat ℚ)

/-- An enumeration of the nonnegative rational times. -/
@[expose] noncomputable def ratTime (i : ℕ) : ℝ≥0 := Real.toNNReal ((ratEnum i : ℚ) : ℝ)

theorem exists_ratTime_mem_Ioo {a b : ℝ≥0} (hab : a < b) : ∃ i, a < ratTime i ∧ ratTime i < b := by
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show (a : ℝ) < b from hab)
  obtain ⟨i, rfl⟩ := ratEnum_surjective q
  exact ⟨i, Real.lt_toNNReal_iff_coe_lt.mpr hq₁,
    (Real.toNNReal_lt_iff_lt_coe (a.coe_nonneg.trans hq₁.le)).mpr hq₂⟩

/-! ### The killed exponential of a driver -/

/-- `e^{q y(r)}` before the killing time `l`, and `0` afterwards. -/
@[expose] noncomputable def killedExp (q : ℝ) (y : Path) (l : ℝ≥0∞) (r : ℝ≥0) : ℝ≥0∞ :=
  if (r : ℝ≥0∞) < l then ENNReal.ofReal (Real.exp (q * y r)) else 0

/-- The supremum of the killed exponential over rational times. -/
@[expose] noncomputable def killedExpSup (q : ℝ) (y : Path) (l : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ i, killedExp q y l (ratTime i)

theorem measurable_killedExpSup (q : ℝ) :
    Measurable (fun p : DLoc × ℝ≥0∞ => killedExpSup q p.1.1 p.2) := by
  refine Measurable.iSup fun i => ?_
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    ((measurable_const.mul ((DLoc.measurable_eval (ratTime i)).comp measurable_fst)).exp.ennreal_ofReal)
    measurable_const

/-- By right-continuity, the supremum over rational times dominates every time before killing. -/
theorem killedExp_le_killedExpSup {q : ℝ} {y : Path} (hy : IsCadlag y) (l : ℝ≥0∞) (r : ℝ≥0) :
    killedExp q y l r ≤ killedExpSup q y l := by
  by_cases hr : (r : ℝ≥0∞) < l
  swap
  · simp [killedExp, hr]
  refine le_of_forall_lt fun b hb => ?_
  let g (s : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (q * y s))
  have hc : ContinuousWithinAt g (Ioi r) r :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousAt.comp_continuousWithinAt
      (hy.isRightContinuous r)
  have hb' : b < g r := by simpa [killedExp, hr] using hb
  have h₁ : ∀ᶠ s in 𝓝[>] r, b < g s := hc.eventually (lt_mem_nhds hb')
  have h₂ : ∀ᶠ s : ℝ≥0 in 𝓝[>] r, (s : ℝ≥0∞) < l :=
    (ENNReal.continuous_coe.continuousAt.continuousWithinAt (s := Ioi r)).eventually
      (gt_mem_nhds hr)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h₁.and h₂)
  obtain ⟨i, hi₁, hi₂⟩ := exists_ratTime_mem_Ioo hu
  have hmem := hsub ⟨hi₁, hi₂⟩
  refine lt_of_lt_of_le ?_ (le_iSup _ i)
  simpa [killedExp, hmem.2] using hmem.1

/-- The past of a killed driver up to time `a`: the stopped path and the lifetime if it is at
most `a`. -/
@[expose] noncomputable def killedPast (a : ℝ≥0) (p : DLoc × ℝ≥0∞) : DLoc × ℝ≥0∞ :=
  (driverPrefix a p.1, if p.2 ≤ a then p.2 else ⊤)

theorem measurable_killedPast (a : ℝ≥0) : Measurable (killedPast a) :=
  ((measurable_driverPrefix a).comp measurable_fst).prodMk
    (Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_snd
      measurable_const)

theorem killedPast_comp {a b : ℝ≥0} (hab : a ≤ b) :
    killedPast a ∘ killedPast b = killedPast a := by
  funext p
  obtain ⟨f, l⟩ := p
  refine Prod.ext (Subtype.ext (funext fun t => ?_)) ?_
  · change f.1 (min (min t a) b) = f.1 (min t a)
    rw [min_eq_left ((min_le_right _ _).trans hab)]
  · change (if (if l ≤ b then l else ⊤) ≤ (a : ℝ≥0∞) then (if l ≤ b then l else ⊤) else ⊤) =
      if l ≤ a then l else ⊤
    have hab' : (a : ℝ≥0∞) ≤ b := ENNReal.coe_le_coe.mpr hab
    by_cases h₁ : l ≤ a
    · simp [h₁, h₁.trans hab']
    · by_cases h₂ : l ≤ b <;> simp [h₁, h₂]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}

/-- The filtration generated by the past of a killed driver. -/
@[expose] noncomputable def killedFiltration {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ μ) : Filtration ℝ≥0 mΩ where
  seq a := MeasurableSpace.comap (fun w => killedPast a (driverPath hξ w, ζ w)) inferInstance
  mono' a b hab := by
    have he : (fun w => killedPast a (driverPath hξ w, ζ w)) =
        killedPast a ∘ fun w => killedPast b (driverPath hξ w, ζ w) := by
      funext w
      exact (congrFun (killedPast_comp hab) _).symm
    change MeasurableSpace.comap (fun w => killedPast a (driverPath hξ w, ζ w)) _ ≤ _
    rw [he, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_killedPast a).comap_le
  le' a := ((measurable_killedPast a).comp
    ((measurable_driverPath hξ).prodMk hξ.measurable_lifetime)).comap_le

private theorem indepFun_pair_right' {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [IsProbabilityMeasure μ]
    {P : Ω → A} {S : Ω → B} {L : Ω → C} (hP : Measurable P) (hS : Measurable S)
    (hL : Measurable L) (hPS : IndepFun P S μ) (hLPS : IndepFun L (fun w => (P w, S w)) μ) :
    IndepFun P (fun w => (L w, S w)) μ := by
  have hLS : IndepFun L S μ := hLPS.comp measurable_id measurable_snd
  apply (indepFun_iff_map_prod_eq_prod_map_map hP.aemeasurable (hL.prodMk hS).aemeasurable).mpr
  rw [hLS.map_prod_eq_prod_map_map hL.aemeasurable hS.aemeasurable]
  apply Measure.ext_prod₃
  intro U V W hU hV hW
  rw [Measure.prod_prod, Measure.prod_prod,
    Measure.map_apply (hP.prodMk (hL.prodMk hS)) (hU.prod (hV.prod hW))]
  have he : (fun w => (P w, L w, S w)) ⁻¹' (U ×ˢ V ×ˢ W) =
      (fun w => (L w, P w, S w)) ⁻¹' (V ×ˢ U ×ˢ W) := by
    ext w
    simp only [mem_preimage, mem_prod]
    tauto
  rw [he, ← Measure.map_apply (hL.prodMk (hP.prodMk hS)) (hV.prod (hU.prod hW)),
    hLPS.map_prod_eq_prod_map_map hL.aemeasurable (hP.prodMk hS).aemeasurable,
    hPS.map_prod_eq_prod_map_map hP.aemeasurable hS.aemeasurable,
    Measure.prod_prod, Measure.prod_prod]
  ac_rfl

private theorem lintegral_mul_indepFun' {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [IsProbabilityMeasure μ] {P : Ω → A} {S : Ω → B} (hP : Measurable P) (hS : Measurable S)
    (hind : IndepFun P S μ) {F : A → ℝ≥0∞} {G : B → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ w, F (P w) * G (S w) ∂μ) = (∫⁻ w, F (P w) ∂μ) * ∫⁻ w, G (S w) ∂μ := by
  have hFG : Measurable (fun p : A × B => F p.1 * G p.2) :=
    (hF.comp measurable_fst).mul (hG.comp measurable_snd)
  calc
    _ = ∫⁻ p, F p.1 * G p.2 ∂μ.map (fun w => (P w, S w)) := (lintegral_map hFG (hP.prodMk hS)).symm
    _ = _ := by
      rw [hind.map_prod_eq_prod_map_map hP.aemeasurable hS.aemeasurable,
        lintegral_prod_mul hF.aemeasurable hG.aemeasurable, lintegral_map hF hP, lintegral_map hG hS]

/-- The killed exponential at a nonpositive exponent `Ψ(q) ≤ 0` is a supermartingale for the
past of the killed driver. -/
theorem setLIntegral_killedExp_le {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} (hξ : IsDriver c ξ ζ μ)
    {q : ℝ} (hq : 0 ≤ q) (hψt : c.Psi q ≠ ⊤) (hψ : (c.Psi q).toReal ≤ 0)
    {a b : ℝ≥0} (hab : a ≤ b) {A : Set Ω} (hA : MeasurableSet[killedFiltration hξ a] A) :
    ∫⁻ w in A, killedExp q (ξ w) (ζ w) b ∂μ ≤ ∫⁻ w in A, killedExp q (ξ w) (ζ w) a ∂μ := by
  let := hξ.isProbabilityMeasure
  have hAm : MeasurableSet A := (killedFiltration hξ).le a _ hA
  obtain ⟨B, hB, hBA⟩ := hA
  let P (w : Ω) := driverPrefix a (driverPath hξ w)
  let S (w : Ω) := DLoc.shift a (driverPath hξ w)
  let L (w : Ω) := ζ w
  have hP : Measurable P := (measurable_driverPrefix a).comp (measurable_driverPath hξ)
  have hS : Measurable S :=
    DLoc.measurable_shift.comp (measurable_const.prodMk (measurable_driverPath hξ))
  have hL : Measurable L := hξ.measurable_lifetime
  have hLPS : IndepFun L (fun w => (P w, S w)) μ := by
    have hm : Measurable (fun f : DLoc => (driverPrefix a f, DLoc.shift a f)) :=
      (measurable_driverPrefix a).prodMk
        (DLoc.measurable_shift.comp (measurable_const.prodMk measurable_id))
    have hind : IndepFun L (driverPath hξ) μ := by
      apply indep_of_indep_of_le hξ.indepFun_lifetime le_rfl
      change MeasurableSpace.comap (driverPath hξ)
        (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤
          MeasurableSpace.comap ξ inferInstance
      rw [MeasurableSpace.comap_iSup, iSup_le_iff]
      intro t
      rw [MeasurableSpace.comap_comp]
      change MeasurableSpace.comap ((fun f : Path => f t) ∘ ξ) inferInstance ≤
        MeasurableSpace.comap ξ inferInstance
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (show Measurable (fun f : Path => f t) from
        measurable_pi_apply t).comap_le
    exact hind.comp measurable_id hm
  have hPS : IndepFun P S μ := by
    apply indep_of_indep_of_le (indepFun_process_shift hξ a)
    · let V (w : Ω) (s : Iic a) := ξ w s.1
      change MeasurableSpace.comap P (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤
        MeasurableSpace.comap V inferInstance
      rw [MeasurableSpace.comap_iSup, iSup_le_iff]
      intro t
      rw [MeasurableSpace.comap_comp]
      let r : Iic a := ⟨min t a, min_le_right _ _⟩
      change MeasurableSpace.comap ((fun f : Iic a → ℝ => f r) ∘ V) inferInstance ≤
        MeasurableSpace.comap V inferInstance
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply r).comap_le
    change MeasurableSpace.comap S (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤
      MeasurableSpace.comap (fun (w : Ω) (u : ℝ≥0) => ξ w (a + u) - ξ w a) inferInstance
    rw [MeasurableSpace.comap_iSup, iSup_le_iff]
    intro t
    rw [MeasurableSpace.comap_comp]
    let V (w : Ω) (u : ℝ≥0) := ξ w (a + u) - ξ w a
    change MeasurableSpace.comap ((fun f : Path => f t) ∘ V) inferInstance ≤
      MeasurableSpace.comap V inferInstance
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (show Measurable (fun f : Path => f t) from
      measurable_pi_apply t).comap_le
  have hind := indepFun_pair_right' hP hS hL hPS hLPS
  have hLS : IndepFun L S μ := hLPS.comp measurable_id measurable_snd
  let K (f : DLoc) : ℝ≥0∞ := B.indicator 1 (f, ⊤) * ENNReal.ofReal (Real.exp (q * f.1 a))
  have hK : Measurable K :=
    ((measurable_const.indicator hB).comp (measurable_id.prodMk measurable_const)).mul
      (measurable_const.mul (DLoc.measurable_eval a)).exp.ennreal_ofReal
  let G (s : DLoc) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (q * s.1 (b - a)))
  have hG : Measurable G := (measurable_const.mul (DLoc.measurable_eval (b - a))).exp.ennreal_ofReal
  let H (t : ℝ≥0) (l : ℝ≥0∞) : ℝ≥0∞ := (Ioi (t : ℝ≥0∞)).indicator 1 l
  have hH (t : ℝ≥0) : Measurable (H t) := measurable_const.indicator measurableSet_Ioi
  have hPa (w : Ω) : (P w).1 a = ξ w a := by
    change ξ w (min a a) = _
    rw [min_self]
  have hpast (w : Ω) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ w) (hta : a ≤ t) :
      killedPast a (driverPath hξ w, ζ w) = (P w, ⊤) := by
    have : ¬ ζ w ≤ a := fun h => absurd (ht.trans_le h) (not_lt.mpr (ENNReal.coe_le_coe.mpr hta))
    simp [killedPast, this, P]
  have hAw (w : Ω) : w ∈ A ↔ killedPast a (driverPath hξ w, ζ w) ∈ B := by
    rw [← hBA]; rfl
  have hb (w : Ω) : A.indicator (fun w => killedExp q (ξ w) (ζ w) b) w =
      K (P w) * (G (S w) * H b (L w)) := by
    by_cases hz : (b : ℝ≥0∞) < ζ w
    · have hk := hpast w hz hab
      have hGS : G (S w) = ENNReal.ofReal (Real.exp (q * (ξ w b - ξ w a))) := by
        change ENNReal.ofReal (Real.exp (q * (ξ w (a + (b - a)) - ξ w a))) = _
        rw [add_tsub_cancel_of_le hab]
      have hsplit : ENNReal.ofReal (Real.exp (q * ξ w b)) =
          ENNReal.ofReal (Real.exp (q * ξ w a)) * ENNReal.ofReal (Real.exp (q * (ξ w b - ξ w a))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        ring
      have hHb : H b (L w) = 1 := by simp [H, L, hz]
      by_cases hw : w ∈ A
      · have hw' : (P w, (⊤ : ℝ≥0∞)) ∈ B := hk ▸ (hAw w).mp hw
        rw [indicator_of_mem hw, hHb, mul_one, hGS]
        simp only [K, indicator_of_mem hw', Pi.one_apply, one_mul, hPa, killedExp, hz, ite_true]
        exact hsplit
      · have hw' : (P w, (⊤ : ℝ≥0∞)) ∉ B := fun h => hw ((hAw w).mpr (hk ▸ h))
        rw [indicator_of_notMem hw]
        simp [K, indicator_of_notMem hw']
    · have hHb : H b (L w) = 0 := by simp [H, L, hz]
      rw [hHb, mul_zero, mul_zero]
      by_cases hw : w ∈ A
      · rw [indicator_of_mem hw]
        simp [killedExp, hz]
      · rw [indicator_of_notMem hw]
  have ha (w : Ω) : A.indicator (fun w => killedExp q (ξ w) (ζ w) a) w = K (P w) * H a (L w) := by
    by_cases hz : (a : ℝ≥0∞) < ζ w
    · have hk := hpast w hz le_rfl
      have hHa : H a (L w) = 1 := by simp [H, L, hz]
      by_cases hw : w ∈ A
      · have hw' : (P w, (⊤ : ℝ≥0∞)) ∈ B := hk ▸ (hAw w).mp hw
        rw [indicator_of_mem hw, hHa, mul_one]
        simp only [K, indicator_of_mem hw', Pi.one_apply, one_mul, hPa, killedExp, hz, ite_true]
      · have hw' : (P w, (⊤ : ℝ≥0∞)) ∉ B := fun h => hw ((hAw w).mpr (hk ▸ h))
        rw [indicator_of_notMem hw]
        simp [K, indicator_of_notMem hw']
    · have hHa : H a (L w) = 0 := by simp [H, L, hz]
      rw [hHa, mul_zero]
      by_cases hw : w ∈ A
      · rw [indicator_of_mem hw]
        simp [killedExp, hz]
      · rw [indicator_of_notMem hw]
  have hHint (t : ℝ≥0) : ∫⁻ w, H t (L w) ∂μ = ENNReal.ofReal (Real.exp (-(c.killing * t))) := by
    rw [← hξ.lifetime_gt t]
    have he : (fun w => H t (L w)) = {w | (t : ℝ≥0∞) < ζ w}.indicator 1 := by
      funext w
      by_cases h : (t : ℝ≥0∞) < ζ w <;> simp [H, L, h]
    rw [he, lintegral_indicator_one (measurableSet_lt measurable_const hξ.measurable_lifetime)]
  have hGint : ∫⁻ w, G (S w) ∂μ =
      ENNReal.ofReal (Real.exp (((b - a : ℝ≥0) : ℝ) * ((c.Psi q).toReal + c.killing))) :=
    lintegral_driver_exp (isDriver_shift hξ a) hq hψt (b - a)
  rw [← lintegral_indicator hAm, ← lintegral_indicator hAm]
  simp_rw [hb, ha]
  rw [lintegral_mul_indepFun' hP (hL.prodMk hS) hind hK
      (show Measurable (fun p : ℝ≥0∞ × DLoc => G p.2 * H b p.1) from
        (hG.comp measurable_snd).mul ((hH b).comp measurable_fst)),
    lintegral_mul_indepFun' hP hL (hind.comp measurable_id measurable_fst) hK (hH a)]
  refine mul_le_mul' le_rfl ?_
  change ∫⁻ w, G (S w) * H b (L w) ∂μ ≤ _
  rw [lintegral_mul_indepFun' hS hL hLS.symm hG (hH b), hGint, hHint b, hHint a,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, NNReal.coe_sub hab]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hab' : (a : ℝ) ≤ b := hab
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab') hψ]

/-- Maximal inequality for the killed exponential over rational times. -/
theorem mul_measure_lt_killedExpSup_le {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} (hξ : IsDriver c ξ ζ μ)
    {q : ℝ} (hq : 0 ≤ q) (hψt : c.Psi q ≠ ⊤) (hψ : (c.Psi q).toReal ≤ 0) (b : ℝ≥0∞) :
    b * μ {w | b < killedExpSup q (ξ w) (ζ w)} ≤ 1 := by
  let := hξ.isProbabilityMeasure
  let X (t : ℝ≥0) (w : Ω) := killedExp q (ξ w) (ζ w) t
  have hm (t : ℝ≥0) : Measurable[killedFiltration hξ t, inferInstance] (X t) := by
    let Φ (p : DLoc × ℝ≥0∞) : ℝ≥0∞ :=
      if p.2 = ⊤ then ENNReal.ofReal (Real.exp (q * p.1.1 t)) else 0
    have hΦ : Measurable Φ := Measurable.ite (measurable_snd (measurableSet_singleton ⊤))
      ((measurable_const.mul ((DLoc.measurable_eval t).comp measurable_fst)).exp.ennreal_ofReal)
      measurable_const
    have he : X t = Φ ∘ fun w => killedPast t (driverPath hξ w, ζ w) := by
      funext w
      by_cases hz : (t : ℝ≥0∞) < ζ w
      · have h1 : ¬ ζ w ≤ t := not_le.mpr hz
        simp only [X, killedExp, hz, ite_true, Function.comp_apply, Φ, killedPast, h1, ite_false]
        change _ = ENNReal.ofReal (Real.exp (q * ξ w (min t t)))
        rw [min_self]
      · have h1 : ζ w ≤ t := not_lt.mp hz
        simp [X, killedExp, hz, Φ, killedPast, h1, (lt_of_le_of_lt h1 ENNReal.coe_lt_top).ne]
    rw [he]
    exact hΦ.comp (comap_measurable _)
  have hU := mul_measure_iUnion_le_of_supermartingale (killedFiltration hξ) X hm
    (fun hst _ hA => setLIntegral_killedExp_le hξ hq hψt hψ hst hA) b 0 ratTime (fun _ => zero_le)
  have h0 : ∫⁻ w, X 0 w ∂μ ≤ 1 := by
    calc
      _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun w => by
        simp only [X, killedExp, ENNReal.coe_zero, hξ.zero, mul_zero,
          Real.exp_zero, ENNReal.ofReal_one]
        split_ifs <;> simp
      _ = 1 := by simp
  refine le_trans (mul_le_mul' le_rfl (measure_mono fun w hw => ?_)) (hU.trans h0)
  obtain ⟨i, hi⟩ := lt_iSup_iff.mp (show b < killedExpSup q (ξ w) (ζ w) from hw)
  exact mem_iUnion.mpr ⟨i, hi.le⟩

/-! ### Moments below one from the weak maximal bound -/

/-- The bound on the `θ`-th moment of a variable satisfying the weak bound `b P(X > b) ≤ 1`. -/
@[expose] noncomputable def weakConst (θ : ℝ) : ℝ≥0∞ := 1 + 2 ^ θ * (1 - 2 ^ θ / 2)⁻¹

theorem weakConst_ne_top {θ : ℝ} (hθ1 : θ < 1) : weakConst θ ≠ ⊤ := by
  have hr : (2 : ℝ≥0∞) ^ θ < 2 := by
    simpa using ENNReal.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num)
      ENNReal.ofNat_ne_top hθ1
  have hr' : (2 : ℝ≥0∞) ^ θ / 2 < 1 :=
    (ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).mpr (by simpa using hr)
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top hr.ne_top ?_⟩
  exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr').ne'

theorem lintegral_rpow_le_weakConst [IsProbabilityMeasure μ] {X : Ω → ℝ≥0∞} (hX : Measurable X)
    (hw : ∀ b, b * μ {w | b < X w} ≤ 1) {θ : ℝ} (hθ0 : 0 < θ) :
    ∫⁻ w, X w ^ θ ∂μ ≤ weakConst θ := by
  set r : ℝ≥0∞ := 2 ^ θ with hr_def
  have hr1 : 1 ≤ r := ENNReal.one_le_rpow (by norm_num) hθ0
  let E (k : ℕ) : Set Ω := {w | (2 : ℝ≥0∞) ^ k < X w}
  have hE (k : ℕ) : MeasurableSet (E k) := measurableSet_lt measurable_const hX
  have hpow (k : ℕ) : ((2 : ℝ≥0∞) ^ (k + 1)) ^ θ = r ^ (k + 1) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm, ENNReal.rpow_mul, ENNReal.rpow_natCast]
  have hpt (w : Ω) : X w ^ θ ≤ 1 + ∑' k : ℕ, r ^ (k + 1) * (E k).indicator 1 w := by
    by_cases h1 : X w ≤ 1
    · exact (ENNReal.rpow_le_one h1 hθ0.le).trans le_self_add
    by_cases htop : X w = ⊤
    · have hall : ∀ k, (1 : ℝ≥0∞) ≤ r ^ (k + 1) * (E k).indicator 1 w := fun k => by
        have hk : w ∈ E k := by
          change (2 : ℝ≥0∞) ^ k < X w
          rw [htop]
          exact ENNReal.pow_lt_top (by norm_num)
        rw [indicator_of_mem hk, Pi.one_apply, mul_one]
        exact one_le_pow₀ hr1
      have htsum : ∑' k : ℕ, r ^ (k + 1) * (E k).indicator 1 w = ⊤ :=
        top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm.le.trans
          (ENNReal.tsum_le_tsum hall))
      rw [htsum, add_top]
      exact le_top
    have hex : ∃ n : ℕ, X w ≤ 2 ^ (n + 1) := by
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt htop
      refine ⟨n, hn.le.trans ?_⟩
      have : (n : ℝ≥0∞) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
      exact this.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
    classical
    obtain ⟨k, hk, hmin⟩ : ∃ k, X w ≤ 2 ^ (k + 1) ∧ ∀ j < k, ¬ X w ≤ 2 ^ (j + 1) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
    have hk' : w ∈ E k := by
      change (2 : ℝ≥0∞) ^ k < X w
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · rw [h0, pow_zero]
        exact not_le.mp h1
      · have hm := hmin (k - 1) (by omega)
        rw [Nat.sub_add_cancel hpos] at hm
        exact not_le.mp hm
    calc
      X w ^ θ ≤ ((2 : ℝ≥0∞) ^ (k + 1)) ^ θ := ENNReal.rpow_le_rpow hk hθ0.le
      _ = r ^ (k + 1) * (E k).indicator 1 w := by
        rw [hpow, indicator_of_mem hk', Pi.one_apply, mul_one]
      _ ≤ ∑' k : ℕ, r ^ (k + 1) * (E k).indicator 1 w :=
        ENNReal.le_tsum (f := fun k => r ^ (k + 1) * (E k).indicator 1 w) k
      _ ≤ _ := le_add_self
  have hweak (k : ℕ) : μ (E k) ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ := by
    rw [ENNReal.le_inv_iff_mul_le, mul_comm]
    exact hw _
  calc
    _ ≤ ∫⁻ w, 1 + ∑' k : ℕ, r ^ (k + 1) * (E k).indicator 1 w ∂μ := lintegral_mono hpt
    _ = 1 + ∑' k : ℕ, r ^ (k + 1) * μ (E k) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_tsum (f := fun k a => r ^ (k + 1) * (E k).indicator 1 a) fun k =>
          ((measurable_const.indicator (hE k)).const_mul _).aemeasurable]
      congr 1
      refine tsum_congr fun k => ?_
      rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hθ0.le ENNReal.ofNat_ne_top)),
        lintegral_indicator_one (hE k)]
    _ ≤ 1 + ∑' k : ℕ, r ^ (k + 1) * ((2 : ℝ≥0∞) ^ k)⁻¹ := by
      gcongr with k
      exact hweak k
    _ = weakConst θ := by
      have he (k : ℕ) : r ^ (k + 1) * ((2 : ℝ≥0∞) ^ k)⁻¹ = r * (r / 2) ^ k := by
        rw [pow_succ, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
        ring
      simp_rw [he]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, weakConst]

/-- The moments of order below one of the supremum of the killed exponential. -/
theorem lintegral_killedExpSup_rpow_le {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} (hξ : IsDriver c ξ ζ μ)
    {q : ℝ} (hq : 0 ≤ q) (hψt : c.Psi q ≠ ⊤) (hψ : (c.Psi q).toReal ≤ 0) {θ : ℝ} (hθ0 : 0 < θ) :
    ∫⁻ w, killedExpSup q (ξ w) (ζ w) ^ θ ∂μ ≤ weakConst θ := by
  let := hξ.isProbabilityMeasure
  exact lintegral_rpow_le_weakConst ((measurable_killedExpSup q).comp
    ((measurable_driverPath hξ).prodMk hξ.measurable_lifetime))
    (mul_measure_lt_killedExpSup_le hξ hq hψt hψ) hθ0

/-! ### Cell paths: domination by the killed exponential and right-continuity -/

theorem cellProcess_nonneg {α x : ℝ} (hx : 0 ≤ x) (y : Path) (l : ℝ≥0∞) (t : ℝ≥0) :
    0 ≤ cellProcess α x y l t := by
  unfold cellProcess
  split_ifs <;> positivity

theorem exists_cellProcess_eq {α x : ℝ} {y : Path} {l : ℝ≥0∞} (hy : IsCadlag y) {t : ℝ≥0}
    (ht : 0 < cellProcess α x y l t) :
    0 < x ∧ ∃ r : ℝ≥0, (r : ℝ≥0∞) < l ∧ cellProcess α x y l t = x * Real.exp (y r) := by
  have hx : 0 < x := by
    by_contra hx
    simp [cellProcess, hx] at ht
  refine ⟨hx, ?_⟩
  have hu := (cellProcess_pos_iff hy hx t).mp ht
  refine ⟨PlanarMapsGrowthFragmentations.LampertiPath.inverseClock (-α) y (clockScale α x * t),
    ?_, ?_⟩
  · refine (clock_lt_lampertiTotal_iff (α := α) hy _).mp ?_
    rw [PlanarMapsGrowthFragmentations.LampertiPath.clock_inverseClock hy
      (inverseClock_lt_lifetime hy hu)]
    exact hu
  · rw [cellProcess_eq_inverse hy hx, ite_eq_left hu]

theorem birthWeight_cellProcess_le {α x m q : ℝ} {y : Path} {l : ℝ≥0∞} (hy : IsCadlag y)
    (hm : 0 < m) (hmq : m ≤ q) (t : ℝ≥0) :
    N20.birthWeight m (cellProcess α x y l t) ≤
      N20.birthWeight m x * killedExpSup q y l ^ (m / q) := by
  rcases le_or_gt (cellProcess α x y l t) 0 with h | h
  · simp [N20.birthWeight, not_lt.mpr h]
  obtain ⟨hx, r, hr, he⟩ := exists_cellProcess_eq hy h
  have hq : 0 < q := hm.trans_le hmq
  have hk : ENNReal.ofReal (Real.exp (q * y r)) ≤ killedExpSup q y l := by
    have := killedExp_le_killedExpSup (q := q) hy l r
    simpa [killedExp, hr] using this
  have hxy : 0 < x * Real.exp (y r) := by positivity
  have heq : ENNReal.ofReal ((x * Real.exp (y r)) ^ m) =
      ENNReal.ofReal (x ^ m) * ENNReal.ofReal (Real.exp (q * y r)) ^ (m / q) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (by positivity),
      Real.mul_rpow hx.le (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul]
    congr 3
    field_simp
  rw [he, N20.birthWeight, ite_eq_left hxy, heq, N20.birthWeight, ite_eq_left hx]
  gcongr

theorem cell_eq_cellProcess' (α x : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (u : Ulam) :
    cell α x y l u = cellProcess α (initialSize α x y l u) (y u) (l u) := by
  cases u <;> rfl

theorem birthWeight_cellAt_le {α x m q : ℝ} {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    (hy : ∀ v, IsCadlag (y v)) (hm : 0 < m) (hmq : m ≤ q) (u : Ulam) (s : ℝ≥0) :
    N20.birthWeight m (cellAt α x y l u s) ≤
      N20.birthWeight m (initialSize α x y l u) * killedExpSup q (y u) (l u) ^ (m / q) := by
  unfold cellAt
  split_ifs
  · rw [cell_eq_cellProcess']
    exact birthWeight_cellProcess_le (hy u) hm hmq _
  · simp [N20.birthWeight]

theorem cellAt_nonneg {α x : ℝ} (hx : 0 ≤ x) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (u : Ulam)
    (s : ℝ≥0) : 0 ≤ cellAt α x y l u s := by
  unfold cellAt
  split_ifs
  · rw [cell_eq_cellProcess']
    exact cellProcess_nonneg (initialSize_nonneg hx y l u) _ _ _
  · exact le_rfl

theorem tendsto_cellProcess_nhdsGT {α x : ℝ} {y : Path} {l : ℝ≥0∞} (hy : IsCadlag y) (t : ℝ≥0) :
    Tendsto (cellProcess α x y l) (𝓝[>] t) (𝓝 (cellProcess α x y l t)) := by
  rcases le_or_gt x 0 with hx | hx
  · have h0 : cellProcess α x y l = fun _ => 0 :=
      funext fun s => by simp [cellProcess, not_lt.mpr hx]
    rw [h0]
    exact tendsto_const_nhds
  by_cases ht : 0 < cellProcess α x y l t
  · have hu := (cellProcess_pos_iff hy hx t).mp ht
    obtain ⟨v, hv₁, hv₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hu
    have hcs := clockScale_pos (α := α) hx
    let t' : ℝ≥0 := v / clockScale α x
    have hct : clockScale α x * t' = v := mul_div_cancel₀ v hcs.ne'
    have htt' : t < t' := by
      rw [lt_div_iff₀ hcs, mul_comm]
      exact_mod_cast hv₁
    have ht' : 0 < cellProcess α x y l t' := by
      rw [cellProcess_pos_iff hy hx, hct]
      exact hv₂
    have hg := ((isCadlag_cellProcess_stop hy hx ht').isRightContinuous t).tendsto
    rw [min_eq_left htt'.le] at hg
    refine hg.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT htt'] with s hs
    rw [min_eq_left hs.2.le]
  · have hz : ∀ s, t ≤ s → cellProcess α x y l s = 0 := by
      intro s hs
      have hn : ¬ 0 < cellProcess α x y l s := by
        rw [cellProcess_pos_iff hy hx]
        intro h
        exact ht ((cellProcess_pos_iff hy hx t).mpr (lt_of_le_of_lt
          (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left hs zero_le)) h))
      exact le_antisymm (not_lt.mp hn) (cellProcess_nonneg hx.le y l s)
    rw [hz t le_rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hz s (le_of_lt hs)).symm

theorem tendsto_cellAt_nhdsGT {α x : ℝ} {y : Ulam → Path} {l : Ulam → ℝ≥0∞}
    (hy : ∀ v, IsCadlag (y v)) (u : Ulam) (t : ℝ≥0) :
    Tendsto (cellAt α x y l u) (𝓝[>] t) (𝓝 (cellAt α x y l u t)) := by
  by_cases hb : birthTime α x y l u ≤ t
  · have hbt : birthTime α x y l u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hb
    have hb' : (birthTime α x y l u).toNNReal ≤ t := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hbt]
      exact hb
    have he : ∀ s : ℝ≥0, t ≤ s → cellAt α x y l u s = cellProcess α (initialSize α x y l u)
        (y u) (l u) (s - (birthTime α x y l u).toNNReal) := fun s hs => by
      rw [cellAt, ite_eq_left (hb.trans (ENNReal.coe_le_coe.mpr hs)), cell_eq_cellProcess']
    rw [he t le_rfl]
    have hsub : Tendsto (fun s : ℝ≥0 => s - (birthTime α x y l u).toNNReal) (𝓝[>] t)
        (𝓝[>] (t - (birthTime α x y l u).toNNReal)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(((continuous_id.sub continuous_const).tendsto t).mono_left
        nhdsWithin_le_nhds), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact tsub_lt_tsub_right_of_le hb' hs
    refine ((tendsto_cellProcess_nhdsGT (hy u) _).comp hsub).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (he s (le_of_lt hs)).symm
  · have hlt : (t : ℝ≥0∞) < birthTime α x y l u := not_le.mp hb
    have hz : ∀ s : ℝ≥0, (s : ℝ≥0∞) < birthTime α x y l u → cellAt α x y l u s = 0 :=
      fun s hs => by rw [cellAt, ite_eq_right (not_le.mpr hs)]
    rw [hz t hlt]
    refine tendsto_const_nhds.congr' ?_
    have hev : ∀ᶠ s : ℝ≥0 in 𝓝[>] t, (s : ℝ≥0∞) < birthTime α x y l u :=
      (ENNReal.continuous_coe.continuousAt.continuousWithinAt (s := Ioi t)).eventually
        (gt_mem_nhds hlt)
    filter_upwards [hev] with s hs
    exact (hz s hs).symm

theorem tendsto_birthWeight_cellAt_nhdsGT {α x m : ℝ} (hx : 0 ≤ x) {y : Ulam → Path}
    {l : Ulam → ℝ≥0∞} (hy : ∀ v, IsCadlag (y v)) (hm : 0 < m) (u : Ulam) (t : ℝ≥0) :
    Tendsto (fun s => N20.birthWeight m (cellAt α x y l u s)) (𝓝[>] t)
      (𝓝 (N20.birthWeight m (cellAt α x y l u t))) := by
  have he (s : ℝ≥0) : N20.birthWeight m (cellAt α x y l u s) =
      ENNReal.ofReal (cellAt α x y l u s ^ m) := by
    rcases (cellAt_nonneg hx y l u s).lt_or_eq with h | h
    · rw [N20.birthWeight, ite_eq_left h]
    · rw [N20.birthWeight, ite_eq_right (not_lt.mpr h.symm.le), ← h, Real.zero_rpow hm.ne',
        ENNReal.ofReal_zero]
  simp_rw [he]
  exact (ENNReal.continuous_ofReal.tendsto _).comp
    (((Real.continuous_rpow_const hm.le).tendsto _).comp (tendsto_cellAt_nhdsGT hy u t))

/-! ### A summable dominator over finitely many generations -/

/-- Dominated convergence for series of nonnegative terms along a countably generated filter. -/
theorem tendsto_tsum_of_dominated {ι β : Type*} [Countable β] {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → β → ℝ≥0∞} {f B : β → ℝ≥0∞} (hB : ∑' b, B b ≠ ⊤)
    (hle : ∀ i b, F i b ≤ B b) (hlim : ∀ b, Tendsto (fun i => F i b) l (𝓝 (f b))) :
    Tendsto (fun i => ∑' b, F i b) l (𝓝 (∑' b, f b)) := by
  let : MeasurableSpace β := ⊤
  have : MeasurableSingletonClass β := ⟨fun _ => trivial⟩
  simp_rw [← lintegral_count]
  exact tendsto_lintegral_filter_of_dominated_convergence B
    (Eventually.of_forall fun _ => measurable_from_top)
    (Eventually.of_forall fun i => ae_of_all _ (hle i)) (by rwa [lintegral_count])
    (ae_of_all _ hlim)

theorem tsum_length_lt_eq (n : ℕ) (a : Ulam → ℝ≥0∞) :
    (∑' u : Ulam, if u.length < n then a u else 0) =
      ∑ g ∈ Finset.range n, ∑' u : {u : Ulam // u.length = g}, a u := by
  rw [← (Equiv.sigmaFiberEquiv List.length).tsum_eq, ENNReal.tsum_sigma',
    tsum_eq_sum (s := Finset.range n)]
  · refine Finset.sum_congr rfl fun g hg => tsum_congr fun u => ?_
    simp only [Equiv.sigmaFiberEquiv_apply, u.2, Finset.mem_range.mp hg, ite_true]
  · intro g hg
    simp only [Finset.mem_range, not_lt] at hg
    exact ENNReal.tsum_eq_zero.mpr fun u => by
      simp [Equiv.sigmaFiberEquiv_apply, u.2, not_lt.mpr hg]

/-- The dominating weight of a cell: its initial weight times the killed exponential supremum of
its driver, raised to the power `m / q`. -/
@[expose] noncomputable def cellDominator (α x m q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (u : Ulam) : ℝ≥0∞ :=
  N20.birthWeight m (initialSize α x y l u) * killedExpSup q (y u) (l u) ^ (m / q)

variable {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

theorem lintegral_cellDominator_le (h : IsCellDriving c ξ ζ μ) {α x m q : ℝ} (hq : 0 ≤ q)
    (hψt : c.Psi q ≠ ⊤) (hψ : (c.Psi q).toReal ≤ 0) (hmq : 0 < m / q) (u : Ulam) :
    ∫⁻ w, cellDominator α x m q (ξ w) (ζ w) u ∂μ ≤
      (∫⁻ w, N20.birthWeight m (initialSize α x (ξ w) (ζ w) u) ∂μ) * weakConst (m / q) := by
  have := (h.isDriver []).isProbabilityMeasure
  have hz := measurable_initialSize_previousFiltration h α x (n := u.length) u le_rfl
  obtain ⟨Gf, hGf, hGfe⟩ := hz.exists_eq_measurable_comp
  let S : Set Ulam := {v | v.length < u.length}
  let T : Set Ulam := {v | u.length ≤ v.length}
  have hd : Disjoint S T := Set.disjoint_left.mpr fun v hv hv' =>
    (show v.length < u.length from hv).not_ge (show u.length ≤ v.length from hv')
  have hI := (iIndepFun_drivingArray h).indepFun_set S T hd
    (fun v => (measurable_drivingArray h).eval (a := v))
  let J (d : T → KilledDriver) : KilledDriver := d ⟨u, le_refl u.length⟩
  have hJ : Measurable J := measurable_pi_apply _
  let F₁ (z : ℝ) : ℝ≥0∞ := N20.birthWeight m z
  let F₂ (d : KilledDriver) : ℝ≥0∞ := killedExpSup q d.1.1 d.2 ^ (m / q)
  have hF₂ : Measurable F₂ := (measurable_killedExpSup q).pow_const _
  have hind : IndepFun (fun w => F₁ (Gf (previous h u.length w)))
      (fun w => F₂ (drivingArray h w u)) μ :=
    hI.comp ((N20.measurable_birthWeight m).comp hGf) (hF₂.comp hJ)
  have he (w : Ω) : initialSize α x (ξ w) (ζ w) u = Gf (previous h u.length w) :=
    congrFun hGfe w
  unfold cellDominator
  change ∫⁻ w, F₁ (initialSize α x (ξ w) (ζ w) u) * F₂ (drivingArray h w u) ∂μ ≤
    (∫⁻ w, F₁ (initialSize α x (ξ w) (ζ w) u) ∂μ) * _
  simp_rw [he]
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (show Measurable fun w => F₁ (Gf (previous h u.length w)) from
      (N20.measurable_birthWeight m).comp (hGf.comp (measurable_previous h _))).aemeasurable
    (show Measurable fun w => F₂ (drivingArray h w u) from
      hF₂.comp ((measurable_pi_apply u).comp (measurable_drivingArray h))).aemeasurable hind]
  refine mul_le_mul' le_rfl ?_
  exact lintegral_killedExpSup_rpow_le (h.isDriver u) hq hψt hψ hmq

theorem ae_tsum_cellDominator_ne_top (h : IsCellDriving c ξ ζ μ) {α x m p q : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x) (hq : 0 ≤ q)
    (hψt : c.Psi q ≠ ⊤) (hψ : (c.Psi q).toReal ≤ 0) (hθ0 : 0 < m / q) (hθ1 : m / q < 1)
    (n : ℕ) :
    ∀ᵐ w ∂μ, (∑' u : Ulam, if u.length < n then cellDominator α x m q (ξ w) (ζ w) u else 0) ≠ ⊤ := by
  have := (h.isDriver []).isProbabilityMeasure
  have hroot : c.IsRoot m := ⟨hm.1.le, hm.2.2.1⟩
  have hmeas (u : Ulam) : Measurable fun w => cellDominator α x m q (ξ w) (ζ w) u :=
    ((N20.measurable_birthWeight m).comp (measurable_initialSize h α x u)).mul
      (((measurable_killedExpSup q).comp
        ((measurable_pi_apply u).comp (measurable_drivingArray h))).pow_const _)
  have hmeas' (u : Ulam) :
      Measurable fun w => if u.length < n then cellDominator α x m q (ξ w) (ζ w) u else 0 := by
    by_cases hu : u.length < n
    · simp only [hu, ite_true]
      exact hmeas u
    · simp only [hu, ite_false]
      exact measurable_const
  have hbw (u : Ulam) : Measurable fun w => N20.birthWeight m (initialSize α x (ξ w) (ζ w) u) :=
    (N20.measurable_birthWeight m).comp (measurable_initialSize h α x u)
  have hgen (g : ℕ) : ∑' u : {u : Ulam // u.length = g},
      ∫⁻ w, N20.birthWeight m (initialSize α x (ξ w) (ζ w) u) ∂μ = ENNReal.ofReal (x ^ m) := by
    rw [← lintegral_tsum fun u : {u : Ulam // u.length = g} => (hbw u.val).aemeasurable,
      ← N19.lintegral_genSum h hroot ha.1 hx α g]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr (ae_birthWeight_cell_zero h α x m)] with w hw
    exact tsum_congr fun u => (hw u.val).symm
  have hint : ∫⁻ w, (∑' u : Ulam, if u.length < n then cellDominator α x m q (ξ w) (ζ w) u
      else 0) ∂μ ≤ weakConst (m / q) * ∑ g ∈ Finset.range n, ENNReal.ofReal (x ^ m) := by
    rw [lintegral_tsum fun u => (hmeas' u).aemeasurable]
    calc
      _ ≤ ∑' u : Ulam, weakConst (m / q) * (if u.length < n then
            ∫⁻ w, N20.birthWeight m (initialSize α x (ξ w) (ζ w) u) ∂μ else 0) := by
        refine ENNReal.tsum_le_tsum fun u => ?_
        by_cases hu : u.length < n
        · simp only [hu, ite_true]
          rw [mul_comm]
          exact lintegral_cellDominator_le h hq hψt hψ hθ0 u
        · simp [hu]
      _ = _ := by
        rw [ENNReal.tsum_mul_left, tsum_length_lt_eq]
        simp_rw [hgen]
  refine (ae_lt_top' (Measurable.aemeasurable (Measurable.tsum hmeas'))
    (ne_top_of_le_ne_top ?_ hint)).mono fun w hw => hw.ne
  exact ENNReal.mul_ne_top (weakConst_ne_top hθ1)
    (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)

/-! ### Convergence along all real times -/

theorem le_and_le_of_edist_toReal_lt {a b ε : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (h : edist a.toReal b.toReal < ε) : a ≤ b + ε ∧ b ≤ a + ε := by
  rw [edist_dist, Real.dist_eq] at h
  have hd := h.le
  constructor
  · calc
      a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha).symm
      _ ≤ ENNReal.ofReal (b.toReal + |a.toReal - b.toReal|) :=
        ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (a.toReal - b.toReal)])
      _ = b + ENNReal.ofReal |a.toReal - b.toReal| := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _), ENNReal.ofReal_toReal hb]
      _ ≤ b + ε := add_le_add le_rfl hd
  · calc
      b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb).symm
      _ ≤ ENNReal.ofReal (a.toReal + |a.toReal - b.toReal|) :=
        ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (a.toReal - b.toReal)])
      _ = a + ENNReal.ofReal |a.toReal - b.toReal| := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _), ENNReal.ofReal_toReal ha]
      _ ≤ a + ε := add_le_add le_rfl hd

/-- For nonnegative index, the population weight converges almost surely to the genealogical
terminal mass along all real times. -/
theorem ae_popSum_tendsto_genLimit (h : IsCellDriving c ξ ζ μ) {α x m p : ℝ}
    (ha : c.IsAdmissible p) (hm : c.IsLowerRoot m p) (hx : 0 < x) (hα : 0 ≤ α)
    {A : Ω → Measure (ℕ → ℕ)} (hA : ∀ᵐ w ∂μ, IsAreaMeasure α x (ξ w) (ζ w) m (A w)) :
    ∀ᵐ w ∂μ, Tendsto (fun t : ℝ≥0 => popSum α x (ξ w) (ζ w) m t) atTop
      (𝓝 (genLimit α x (ξ w) (ζ w) m)) := by
  have := (h.isDriver []).isProbabilityMeasure
  have hroot : c.IsRoot m := ⟨hm.1.le, hm.2.2.1⟩
  obtain ⟨q, ⟨hq1, hq2⟩, hκ⟩ := exists_subcritical_power ha.2 hm.2.1
  have hmq : m < q := (le_max_right 0 m).trans_lt hq1
  have hq0 : 0 ≤ q := ((le_max_left 0 m).trans_lt hq1).le
  have hψneg : c.Psi q < 0 := by
    have he : c.Psi q ≤ c.kappa q := by
      unfold Characteristics.kappa
      exact le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)
    exact he.trans_lt hκ
  have hψt : c.Psi q ≠ ⊤ := ne_top_of_lt hψneg
  have hψ : (c.Psi q).toReal ≤ 0 := EReal.toReal_nonpos hψneg.le
  have hqpos : 0 < q := hm.1.trans hmq
  have hθ0 : 0 < m / q := div_pos hm.1 hqpos
  have hθ1 : m / q < 1 := (div_lt_one hqpos).mpr hmq
  have h1 := ae_popSum_tendsto_countable h ha hm hx hα hA ratTime
  have h2 : ∀ᵐ w ∂μ, ∀ N : ℕ, Tendsto (fun n => ⨆ i, tailMass α x m (ξ w) (ζ w)
      (min (ratTime i) N) n) atTop (𝓝 0) :=
    ae_all_iff.mpr fun N => ae_tendsto_iSup_tailMass h ha hm hx hα hA
      (fun i => min (ratTime i) N) N (fun i => min_le_right _ _)
  have h3 : ∀ᵐ w ∂μ, ∀ n : ℕ,
      (∑' u : Ulam, if u.length < n then cellDominator α x m q (ξ w) (ζ w) u else 0) ≠ ⊤ :=
    ae_all_iff.mpr fun n => ae_tsum_cellDominator_ne_top h ha hm hx hq0 hψt hψ hθ0 hθ1 n
  have h4 : ∀ᵐ w ∂μ, ∀ i, popSum α x (ξ w) (ζ w) m (ratTime i) ≠ ⊤ :=
    ae_all_iff.mpr fun i => (ae_lt_top (measurable_popSum h α x m _)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_popSum_le h hroot ha.1 hx _))).mono
        fun w hw => hw.ne
  have h5 := ae_genMartingale_tendsto_genLimit h (α := α) hroot ha.1 hx
  filter_upwards [h1, h2, h3, h4, h5] with w hconv htail hdom hfin hZ
  have hy : ∀ v, IsCadlag (ξ w v) := fun v => (h.isDriver v).cadlag w
  set Z := genLimit α x (ξ w) (ζ w) m with hZdef
  have hZt : Z ≠ ⊤ := hZ.1
  have hrat : ∀ ε : ℝ≥0∞, 0 < ε → ∃ T : ℝ≥0, ∀ i, T ≤ ratTime i →
      popSum α x (ξ w) (ζ w) m (ratTime i) ≤ Z + ε ∧ Z ≤ popSum α x (ξ w) (ζ w) m (ratTime i) + ε := by
    intro ε hε
    obtain ⟨T, hT⟩ := hconv ε hε
    exact ⟨T, fun i hi => le_and_le_of_edist_toReal_lt (hfin i) hZt (hT i hi)⟩
  refine (ENNReal.tendsto_nhds hZt).mpr fun ε hε => ?_
  set δ := ε / 2 with hδdef
  have hδ : 0 < δ := ENNReal.half_pos hε.ne'
  obtain ⟨T, hT⟩ := hrat δ hδ
  filter_upwards [eventually_ge_atTop T] with t ht
  let f (u : Ulam) (s : ℝ≥0) : ℝ≥0∞ := N20.birthWeight m (cellAt α x (ξ w) (ζ w) u s)
  have hf (u : Ulam) : Tendsto (f u) (𝓝[>] t) (𝓝 (f u t)) :=
    tendsto_birthWeight_cellAt_nhdsGT hx.le hy hm.1 u t
  -- Upper bound: lower semicontinuity from the right.
  have hup : popSum α x (ξ w) (ζ w) m t ≤ Z + δ := by
    change ∑' u, f u t ≤ Z + δ
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    by_contra hlt
    rw [not_le] at hlt
    have hF := tendsto_finsetSum F fun u _ => hf u
    obtain ⟨u', hu', hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hF.eventually (lt_mem_nhds hlt))
    obtain ⟨i, hi₁, hi₂⟩ := exists_ratTime_mem_Ioo hu'
    have hgt : Z + δ < ∑ u ∈ F, f u (ratTime i) := hsub ⟨hi₁, hi₂⟩
    have hle : ∑ u ∈ F, f u (ratTime i) ≤ popSum α x (ξ w) (ζ w) m (ratTime i) :=
      ENNReal.sum_le_tsum F
    exact (not_le.mpr (hgt.trans_le hle)) (hT i (ht.trans hi₁.le)).1
  -- Lower bound: the first generations are right-continuous, the deep ones uniformly small.
  have hlow : Z ≤ popSum α x (ξ w) (ζ w) m t + ε := by
    obtain ⟨N, hN⟩ := exists_nat_gt t
    obtain ⟨n, hn⟩ := ((htail N).eventually (gt_mem_nhds hδ)).exists
    let L (s : ℝ≥0) := liveCutMass α x m (ξ w) (ζ w) s n
    have hL : Tendsto L (𝓝[>] t) (𝓝 (L t)) := by
      refine tendsto_tsum_of_dominated (hdom n) (fun s u => ?_) fun u => ?_
      · by_cases hu : u.length < n
        · simp only [hu, ite_true]
          exact birthWeight_cellAt_le hy hm.1 hmq.le u s
        · simp [hu]
      · by_cases hu : u.length < n
        · simp only [hu, ite_true]
          exact hf u
        · simp only [hu, ite_false]
          exact tendsto_const_nhds
    by_contra hlt
    rw [not_le] at hlt
    have hLt : L t + ε < Z := lt_of_le_of_lt (add_le_add (liveCutMass_le_popSum α x m _ _ t n)
      le_rfl) hlt
    have hev := (hL.add tendsto_const_nhds).eventually (gt_mem_nhds hLt)
    have hev' : ∀ᶠ s : ℝ≥0 in 𝓝[>] t, s < N :=
      (continuous_id.continuousAt.continuousWithinAt (s := Ioi t)).eventually
        (gt_mem_nhds (show t < (N : ℝ≥0) from hN))
    obtain ⟨u', hu', hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hev.and hev')
    obtain ⟨i, hi₁, hi₂⟩ := exists_ratTime_mem_Ioo hu'
    obtain ⟨hlt', hiN⟩ := hsub ⟨hi₁, hi₂⟩
    have htl : tailMass α x m (ξ w) (ζ w) (ratTime i) n ≤ δ := by
      refine le_trans ?_ hn.le
      refine le_iSup_of_le i ?_
      rw [min_eq_left hiN.le]
    have hsplit := tailMass_add_liveCutMass α x m (ξ w) (ζ w) (ratTime i) n
    have hZle := (hT i (ht.trans hi₁.le)).2
    rw [← hsplit] at hZle
    have : Z ≤ L (ratTime i) + ε := by
      calc
        Z ≤ tailMass α x m (ξ w) (ζ w) (ratTime i) n + L (ratTime i) + δ := hZle
        _ ≤ δ + L (ratTime i) + δ := by gcongr
        _ = L (ratTime i) + ε := by
          rw [add_comm δ, add_assoc, ENNReal.add_halves]
    exact (not_le.mpr hlt') this
  exact ⟨tsub_le_iff_right.mpr hlow, hup.trans (add_le_add le_rfl ENNReal.half_le_self)⟩

end GrowthFragmentationMartingales.N26
