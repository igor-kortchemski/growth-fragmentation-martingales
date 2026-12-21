/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.GenerationLifetimeMoments
public import GrowthFragmentationMartingales.Proofs.L32.DriverSplit
public import GrowthFragmentationMartingales.Proofs.S42.PopulationKillingRate

@[expose] public section

open MeasureTheory Set ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)
open BGW.Probability (lebNN lebNN_Ioc)
open PlanarMapsGrowthFragmentations.TailAtomless (futurePath)

namespace GrowthFragmentationMartingales.N28

open N5 N6 N19 N26

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}

/-- The exponential functional in driver time equals the Lamperti lifetime
before the initial mass scaling. -/
theorem lampertiTotal_eq_exponentialIntegral (α : ℝ) (y : Path) (l : ℝ≥0∞) :
    lampertiTotal α y l = killedExponentialIntegral (-α) y l := by
  let F (s : ℝ) := if (s.toNNReal : ℝ≥0∞) < l then ENNReal.ofReal (Real.exp (-α * y s.toNNReal)) else 0
  have he : ((↑) : ℝ≥0 → ℝ) '' Ioi (0 : ℝ≥0) = Ioi (0 : ℝ) := by
    ext s
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact NNReal.coe_pos.mpr hr
    · intro hs
      exact ⟨s.toNNReal, Real.toNNReal_pos.mpr hs, Real.coe_toNNReal _ hs.le⟩
  have h₁ : lampertiTotal α y l = ∫⁻ s in Ioi (0 : ℝ), F s := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro s _
    simp [F, indicator_apply]
  have h₂ : killedExponentialIntegral (-α) y l = ∫⁻ s in Ioi (0 : ℝ≥0), F s ∂lebNN := by
    simp [killedExponentialIntegral, F]
  rw [h₁, h₂]
  have hi := setLIntegral_subtype (μ := volume) (s := Ici (0 : ℝ)) measurableSet_Ici
    (Ioi (0 : ℝ≥0)) F
  change (∫⁻ s in Ioi (0 : ℝ≥0), F s ∂lebNN) = ∫⁻ s in ((↑) : ℝ≥0 → ℝ) '' Ioi 0, F s at hi
  rw [he] at hi
  exact hi.symm

private theorem map_past_and_restart_on_survival (h : IsDriver c ξ ζ μ) (a : ℝ≥0) :
    let E := {w | (a : ℝ≥0∞) < ζ w}
    let P (w : Ω) (s : Iic a) := ξ w s
    let H (w : Ω) := (futurePath (ξ w) a, ζ w - (a : ℝ≥0∞))
    (μ.restrict E).map (fun w => (P w, H w)) =
      ((μ.restrict E).map P).prod (μ.map (fun w => (ξ w, ζ w))) := by
  dsimp only
  let _ := h.isProbabilityMeasure
  let E := {w | (a : ℝ≥0∞) < ζ w}
  let P (w : Ω) (s : Iic a) := ξ w s
  let H (w : Ω) := (futurePath (ξ w) a, ζ w - (a : ℝ≥0∞))
  let R (w : Ω) := (ξ w, ζ w)
  have hP : Measurable P := Measurable.of_eval fun s => h.measurable s
  have hH : Measurable H := (Measurable.of_eval fun s =>
    (h.measurable (a + s)).sub (h.measurable a)).prodMk
      (h.measurable_lifetime.sub measurable_const)
  have hE : MeasurableSet E := measurableSet_lt measurable_const h.measurable_lifetime
  apply Measure.ext_prod
  intro B C hB hC
  change (μ.restrict E).map (fun w => (P w, H w)) (B ×ˢ C) = _
  rw [Measure.map_apply (hP.prodMk hH) (hB.prod hC), Measure.prod_prod,
    Measure.map_apply hP hB, Measure.restrict_apply (hP hB)]
  have he : (μ.restrict E) ((fun w => (P w, H w)) ⁻¹' (B ×ˢ C)) =
      ((μ.restrict (P ⁻¹' B ∩ E)).map H) C := by
    rw [Measure.map_apply hH hC, Measure.restrict_apply (hH hC),
      Measure.restrict_apply ((hP.prodMk hH) (hB.prod hC))]
    congr 1
    ext w
    simp only [mem_inter_iff, mem_preimage, mem_prod]
    tauto
  rw [he, map_driverRestart_restrict h a hB, Measure.smul_apply, smul_eq_mul]

/-- At deterministic driver times the killed exponential times any
nonnegative measurable future test factors into the two means. -/
theorem lintegral_liveRestart_mul (h : IsDriver c ξ ζ μ) (a : ℝ≥0) (q : ℝ)
    {G : Path × ℝ≥0∞ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ w, killedExp q (ξ w) (ζ w) a *
      G (futurePath (ξ w) a, ζ w - (a : ℝ≥0∞)) ∂μ) =
      (∫⁻ w, killedExp q (ξ w) (ζ w) a ∂μ) * ∫⁻ w, G (ξ w, ζ w) ∂μ := by
  let _ := h.isProbabilityMeasure
  let E := {w | (a : ℝ≥0∞) < ζ w}
  let P (w : Ω) (s : Iic a) := ξ w s
  let H (w : Ω) := (futurePath (ξ w) a, ζ w - (a : ℝ≥0∞))
  let R (w : Ω) := (ξ w, ζ w)
  let F (p : Iic a → ℝ) := ENNReal.ofReal (Real.exp (q * p ⟨a, le_rfl⟩))
  have hF : Measurable F := (measurable_const.mul (measurable_pi_apply _)).exp.ennreal_ofReal
  have hP : Measurable P := Measurable.of_eval fun s => h.measurable s
  have hH : Measurable H := (Measurable.of_eval fun s =>
    (h.measurable (a + s)).sub (h.measurable a)).prodMk
      (h.measurable_lifetime.sub measurable_const)
  have hR : Measurable R := (Measurable.of_eval h.measurable).prodMk h.measurable_lifetime
  have hE : MeasurableSet E := measurableSet_lt measurable_const h.measurable_lifetime
  have hFG : Measurable (fun p : (Iic a → ℝ) × (Path × ℝ≥0∞) => F p.1 * G p.2) :=
    (hF.comp measurable_fst).mul (hG.comp measurable_snd)
  calc
    _ = ∫⁻ w in E, F (P w) * G (H w) ∂μ := by
      rw [← lintegral_indicator hE]
      apply lintegral_congr
      intro w
      by_cases hw : w ∈ E
      · rw [indicator_of_mem hw, killedExp, ite_eq_left (show (a : ℝ≥0∞) < ζ w from hw)]
      · rw [indicator_of_notMem hw, killedExp, ite_eq_right
          (show ¬(a : ℝ≥0∞) < ζ w from hw), zero_mul]
    _ = (∫⁻ w in E, F (P w) ∂μ) * ∫⁻ w, G (R w) ∂μ := by
      let _ : IsProbabilityMeasure (μ.map (fun w => (ξ w, ζ w))) :=
        (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
      rw [← lintegral_map hFG (hP.prodMk hH), map_past_and_restart_on_survival h a,
        lintegral_prod_mul hF.aemeasurable hG.aemeasurable, lintegral_map hF hP, lintegral_map hG hR]
    _ = _ := by
      rw [← lintegral_indicator hE]
      congr 1
      apply lintegral_congr
      intro w
      by_cases hw : w ∈ E
      · rw [indicator_of_mem hw, killedExp, ite_eq_left (show (a : ℝ≥0∞) < ζ w from hw)]
      · rw [indicator_of_notMem hw, killedExp, ite_eq_right (show ¬(a : ℝ≥0∞) < ζ w from hw)]

/-- A strictly negative killed exponent at `q = p * β` gives the moment
of order `p` of the lifetime clock. A larger finite nonpositive exponent
controls the unit-band suprema when `p ≤ 1`. -/
theorem lintegral_lampertiTotal_rpow_lt_top (h : IsDriver c ξ ζ μ)
    {β p q r : ℝ} (hβ : 0 < β) (hp : 0 < p) (hqp : p * β = q)
    (hqfin : c.Psi q ≠ ⊤) (hqneg : (c.Psi q).toReal < 0)
    (hrq : q < r) (hrfin : c.Psi r ≠ ⊤) (hrneg : (c.Psi r).toReal ≤ 0) :
    (∫⁻ w, lampertiTotal (-β) (ξ w) (ζ w) ^ p ∂μ) < ⊤ := by
  have hq : 0 < q := hqp ▸ mul_pos hp hβ
  have hr : 0 < r := hq.trans hrq
  simp_rw [lampertiTotal_eq_exponentialIntegral, neg_neg]
  by_cases hp₁ : 1 < p
  · exact lintegral_killedExponentialIntegral_rpow_lt_top h hβ.le hp₁
      (hqp.symm ▸ hqfin) (hqp.symm ▸ hqneg)
  let _ := h.isProbabilityMeasure
  let _ : SigmaFinite lebNN := BGW.StableTrees.sigmaFinite_lebNN
  let θ := q / r
  have hθ : 0 < θ := div_pos hq hr
  have hθ₁ : θ < 1 := (div_lt_one hr).mpr hrq
  let G (d : Path × ℝ≥0∞) := killedExpSup r d.1 d.2 ^ θ
  have hG : Measurable G := by
    have hh : Measurable (fun d : Path × ℝ≥0∞ => killedExpSup r d.1 d.2) := by
      apply Measurable.iSup
      intro i
      exact ((measurable_const.mul ((measurable_pi_apply (ratTime i)).comp measurable_fst)).exp.ennreal_ofReal).ite
        (measurableSet_lt measurable_const measurable_snd) measurable_const
    exact hh.pow_const _
  let M (n : ℕ) (w : Ω) := killedExp q (ξ w) (ζ w) n *
    G (futurePath (ξ w) n, ζ w - (n : ℝ≥0∞))
  have hM (n : ℕ) : Measurable (M n) := by
    apply Measurable.mul
    · exact ((measurable_const.mul (h.measurable n)).exp.ennreal_ofReal).ite
        (measurableSet_lt measurable_const h.measurable_lifetime) measurable_const
    · exact hG.comp ((Measurable.of_eval fun s => (h.measurable ((n : ℝ≥0) + s)).sub
        (h.measurable n)).prodMk (h.measurable_lifetime.sub measurable_const))
  have hMfin : (∫⁻ w, ∑' n, M n w ∂μ) < ⊤ := by
    rw [lintegral_tsum (fun n => (hM n).aemeasurable)]
    have he (n : ℕ) : (∫⁻ w, M n w ∂μ) =
        ENNReal.ofReal (Real.exp ((n : ℝ) * (c.Psi q).toReal)) * (∫⁻ w, G (ξ w, ζ w) ∂μ) := by
      have hh := lintegral_liveRestart_mul h (n : ℝ≥0) q hG
      change (∫⁻ w, M n w ∂μ) = _ at hh
      unfold killedExp at hh
      rw [lintegral_killed_exp h hq.le hqfin] at hh
      exact_mod_cast hh
    simp_rw [he, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    apply lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ?_ ?_)
    · exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt
        (ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr hqneg))).ne'
    · exact ne_top_of_le_ne_top (weakConst_ne_top hθ₁)
        (lintegral_killedExpSup_rpow_le h hr.le hrfin hrneg hθ)
  refine lt_of_le_of_lt (lintegral_mono fun w => ?_) hMfin
  let J (s : ℝ≥0) := killedExp β (ξ w) (ζ w) s
  let I (n : ℕ) := Ioc (n : ℝ≥0) ((n : ℝ≥0) + 1)
  have hunion : Ioi (0 : ℝ≥0) = ⋃ n, I n := by
    ext s
    constructor
    · intro hs
      let n := Nat.ceil s - 1
      have hn : n + 1 = Nat.ceil s := Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.ceil_pos.mpr hs))
      refine mem_iUnion.mpr ⟨n, ?_⟩
      change (n : ℝ≥0) < s ∧ s ≤ (n : ℝ≥0) + 1
      exact ⟨Nat.lt_ceil.mp (by omega), by exact_mod_cast hn ▸ Nat.le_ceil s⟩
    · intro hs
      obtain ⟨n, hn⟩ := mem_iUnion.mp hs
      exact bot_le.trans_lt hn.1
  let b (n : ℕ) := ∫⁻ s in I n, J s ∂lebNN
  have hband (n : ℕ) : b n ^ p ≤ M n w := by
    let a : ℝ≥0 := n
    by_cases hw : (a : ℝ≥0∞) < ζ w
    · let f := futurePath (ξ w) a
      let l := ζ w - (a : ℝ≥0∞)
      let E := ENNReal.ofReal (Real.exp (β * ξ w a))
      let R := killedExpSup r f l
      have hf : IsCadlag f := (DLoc.shift a (N4.driverPath h w)).2
      have hbound : b n ≤ E * R ^ (β / r) := by
        calc
          _ ≤ ∫⁻ _ in I n, E * R ^ (β / r) ∂lebNN := by
            refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
            by_cases hsl : (s : ℝ≥0∞) < ζ w
            · let u := s - a
              have ha : a + u = s := add_tsub_cancel_of_le hs.1.le
              have hul : (u : ℝ≥0∞) < l := by
                change (u : ℝ≥0∞) < ζ w - (a : ℝ≥0∞)
                rw [(ENNReal.addLECancellable_iff_ne_top.mpr ENNReal.coe_ne_top).lt_tsub_iff_left,
                  ← ENNReal.coe_add, ha]
                exact hsl
              have hsub := killedExp_le_killedExpSup (q := r) hf l u
              rw [killedExp, ite_eq_left hul] at hsub
              have hη : ENNReal.ofReal (Real.exp (β * f u)) ≤ R ^ (β / r) := by
                have hh := ENNReal.rpow_le_rpow hsub (div_nonneg hβ.le hr.le)
                rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul] at hh
                rwa [show r * f u * (β / r) = β * f u by field_simp [hr.ne']] at hh
              change killedExp β (ξ w) (ζ w) s ≤ E * R ^ (β / r)
              rw [killedExp, ite_eq_left hsl]
              have he : ξ w s = ξ w a + f u := by unfold f futurePath; rw [ha]; ring
              rw [he, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
              exact mul_le_mul_right hη _
            · simp [J, killedExp, hsl]
          _ = _ := by
            rw [lintegral_const, Measure.restrict_apply_univ, lebNN_Ioc, add_tsub_cancel_left,
              ENNReal.coe_one, mul_one]
      calc
        _ ≤ (E * R ^ (β / r)) ^ p := ENNReal.rpow_le_rpow hbound hp.le
        _ = _ := by
          change _ = killedExp q (ξ w) (ζ w) a * R ^ θ
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
            show β / r * p = θ by unfold θ; rw [div_mul_eq_mul_div, mul_comm β p, hqp],
            killedExp, ite_eq_left hw]
          unfold E
          rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
            show β * ξ w a * p = q * ξ w a by rw [mul_comm _ p, ← mul_assoc, hqp]]
    · have hzero : b n = 0 := by
        refine (setLIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)).trans lintegral_zero
        have hsl : ¬ (s : ℝ≥0∞) < ζ w := fun hh => hw
          ((ENNReal.coe_le_coe.mpr (show a ≤ s from hs.1.le)).trans_lt hh)
        simp [J, killedExp, hsl]
      rw [hzero, ENNReal.zero_rpow_of_pos hp]
      exact zero_le
  have hsum : killedExponentialIntegral β (ξ w) (ζ w) ≤ ∑' n, b n := by
    unfold killedExponentialIntegral
    change (∫⁻ s in Ioi (0 : ℝ≥0), J s ∂lebNN) ≤ _
    rw [hunion]
    exact lintegral_iUnion_le I J
  have hfinite (n : ℕ) : (∑ i ∈ Finset.range n, b i) ^ p ≤ ∑ i ∈ Finset.range n, b i ^ p := by
    induction n with
    | zero => simp [ENNReal.zero_rpow_of_pos hp]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hp.le (le_of_not_gt hp₁)).trans (add_le_add ih le_rfl)
  calc
    _ ≤ (∑' n, b n) ^ p := ENNReal.rpow_le_rpow hsum hp.le
    _ ≤ ∑' n, b n ^ p := by
      rw [ENNReal.tsum_eq_iSup_nat (f := b), iSup_rpow_pos _ hp]
      exact iSup_le fun n => (hfinite n).trans (ENNReal.sum_le_tsum _)
    _ ≤ _ := ENNReal.tsum_le_tsum hband

section Population

variable {Y : Ω → Ulam → Path} {Z : Ω → Ulam → ℝ≥0∞}

/-- Extinction times are measurable on every driving realization. -/
theorem measurable_extinctionTime (h : IsCellDriving c Y Z μ) (α x : ℝ) :
    Measurable (fun w => extinctionTime α x (Y w) (Z w)) := by
  apply measurable_of_Ioi
  intro t
  by_cases ht : t = ⊤
  · simp [ht]
  · have he : (fun w => extinctionTime α x (Y w) (Z w)) ⁻¹' Ioi t =
        ⋃ u : Ulam, {w | 0 < cellAt α x (Y w) (Z w) u t.toNNReal} := by
      ext w
      simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_ofPred_eq]
      conv_lhs => rw [← ENNReal.coe_toNNReal ht, lt_extinctionTime_iff (fun u => (h.isDriver u).cadlag w)]
    rw [he]
    exact MeasurableSet.iUnion fun u => measurableSet_lt measurable_const
      (measurable_cellAt h α x u t.toNNReal)

/-- At strictly subcritical power `q` below the upper root, the sum of
generation-wise lifetime suprema has a finite moment of order `q / (-α)`. -/
theorem lintegral_tsum_generationLifetime_moment_lt_top (h : IsCellDriving c Y Z μ)
    {α q ω x : ℝ} (hc : c.IsAdmissible ω) (hα : α < 0) (hq : 0 < q)
    (hqω : q < ω) (hk : c.kappa q < 0) (hx : 0 ≤ x) :
    (∫⁻ w, (∑' n, generationLifetime α x (Y w) (Z w) n) ^ (q / (-α)) ∂μ) < ⊤ := by
  let β := -α
  let p := q / β
  let C := (∫⁻ w, lampertiTotal α (Y w []) (Z w []) ^ p ∂μ)
  have hβ : 0 < β := neg_pos.mpr hα
  have hp : 0 < p := div_pos hq hβ
  have hpβ : p * β = q := div_mul_cancel₀ _ hβ.ne'
  obtain ⟨hψq, _, _, _⟩ := subcritical_facts hk.le hc.1
  obtain ⟨hψω, _, _, _⟩ := subcritical_facts hc.2.2.2.1.le hc.1
  have htoReal {a : EReal} (ha : a < 0) (hb : a ≠ ⊥) : a ≠ ⊤ ∧ a.toReal < 0 := by
    have hh := ne_top_of_lt (ha.trans_le le_top)
    refine ⟨hh, ?_⟩
    rw [← EReal.coe_toReal hh hb] at ha
    exact_mod_cast ha
  have hq' := htoReal hψq (N2Shift.psi_ne_bot c q)
  have hω' := htoReal hψω (N2Shift.psi_ne_bot c ω)
  have hC : C ≠ ⊤ := by
    change (∫⁻ w, lampertiTotal α (Y w []) (Z w []) ^ p ∂μ) ≠ ⊤
    rw [show α = -β by simp [β]]
    exact (lintegral_lampertiTotal_rpow_lt_top (h.isDriver []) hβ hp hpβ hq'.1 hq'.2
      hqω hω'.1 hω'.2.le).ne
  have hB : N20.birthWeight q x ≠ ⊤ := by unfold N20.birthWeight; split_ifs <;> simp
  have hm (n : ℕ) : Measurable (fun w => generationLifetime α x (Y w) (Z w) n) := by
    apply Measurable.iSup
    intro u
    have hW : Measurable (fun w => initialSize α x (Y w) (Z w) u.1) :=
      (measurable_initialSize_previousFiltration h α x u.1 le_rfl).mono
        ((previousFiltration h).le _) le_rfl
    exact ((hW.pow_const _).ennreal_ofReal).mul ((measurable_dloc_lampertiTotal α).comp
      ((h.isDriver u.1).measurable_lifetime.prodMk (N4.measurable_driverPath (h.isDriver u.1))))
  apply lintegral_tsum_rpow_lt_top_of_geometric hm hp (ENNReal.mul_ne_top hB hC)
    (ENNReal.ofReal_lt_one.mpr (subMean_lt_one hk hc.1))
  intro n
  exact (lintegral_generationLifetime_rpow_le h hα hp hpβ hk.le hc.1 hx n).trans_eq (mul_right_comm _ _ _)

/-- The preliminary extinction moment at a strictly subcritical power. -/
theorem lintegral_extinctionTime_moment_lt_top (h : IsCellDriving c Y Z μ)
    {α q ω x : ℝ} (hc : c.IsAdmissible ω) (hα : α < 0) (hq : 0 < q)
    (hqω : q < ω) (hk : c.kappa q < 0) (hx : 0 ≤ x) :
    (∫⁻ w, extinctionTime α x (Y w) (Z w) ^ (q / (-α)) ∂μ) < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono fun w => ?_)
    (lintegral_tsum_generationLifetime_moment_lt_top h hc hα hq hqω hk hx)
  exact ENNReal.rpow_le_rpow (extinctionTime_le_tsum_generationLifetime
    (fun u => (h.isDriver u).cadlag w)) (div_nonneg hq.le (neg_nonneg.mpr hα.le))

end Population

end GrowthFragmentationMartingales.N28
