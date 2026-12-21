/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.KillingRate

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N28

open N6 N20 N26

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {c : Characteristics}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- Strict subcriticality gives geometric decay of the genealogical power. -/
theorem subMean_lt_one {q : ℝ} (hk : c.kappa q < 0) (hn : c.levy (Iio 0) ≠ 0) :
    subMean c q < 1 := by
  obtain ⟨hψ, hkt, -, -⟩ := subcritical_facts hk.le hn
  have hpfin : c.Psi q ≠ ⊤ := ne_top_of_lt (hψ.trans_le le_top)
  have hψr : (c.Psi q).toReal < 0 := by
    rw [← EReal.coe_toReal hpfin (N2Shift.psi_ne_bot c q)] at hψ
    exact_mod_cast hψ
  have hkr : (c.kappa q).toReal < 0 := by
    rw [← EReal.coe_toReal hkt (N2Shift.kappa_ne_bot c q)] at hk
    exact_mod_cast hk
  exact sub_lt_self _ (div_pos_of_neg_of_neg hkr hψr)

private theorem tsum_generationTest (α x q : ℝ) (Y : Ulam → Path) (Z : Ulam → ℝ≥0∞)
    (t : ℝ≥0) : (∑' n, generationTest α x Y Z n (birthWeight q) t) = popSum α x Y Z q t := by
  let e := Equiv.sigmaFiberEquiv (@List.length ℕ)
  unfold generationTest popSum
  rw [← ENNReal.tsum_sigma]
  exact e.tsum_eq (fun u => birthWeight q (cellAt α x Y Z u t))

private theorem measurable_generationTest_joint (h : IsCellDriving c ξ ζ μ) (α x q : ℝ) (n : ℕ) :
    Measurable (fun p : Ω × ℝ => generationTest α x (ξ p.1) (ζ p.1) n
      (birthWeight q) p.2.toNNReal) := by
  apply Measurable.tsum
  intro u
  exact (measurable_birthWeight q).comp (measurable_cellAt_param (x := fun _ => x)
    (y := fun (p : Ω × ℝ) v => N4.driverPath (h.isDriver v) p.1)
    (l := fun p v => ζ p.1 v) measurable_const
    (fun v => (N4.measurable_driverPath (h.isDriver v)).comp measurable_fst)
    (fun v => (h.isDriver v).measurable_lifetime.comp measurable_fst) α u
    (measurable_real_toNNReal.comp measurable_snd))

private theorem tsum_population_balance (L B O : ℕ → ℝ≥0∞) (K : ℝ≥0∞)
    (hbal : ∀ n, L n + B (n + 1) + K * O n = B n)
    (hB : (∑' n, B (n + 1)) ≠ ⊤) :
    (∑' n, L n) + K * (∑' n, O n) = B 0 := by
  let LS := ∑' n, L n
  let BS := ∑' n, B (n + 1)
  let OS := ∑' n, O n
  have he : (∑' n, (L n + B (n + 1) + K * O n)) = (∑' n, B n) := tsum_congr hbal
  have hBsum : (∑' n, B n) = B 0 + BS := tsum_eq_zero_add' ENNReal.summable
  have hmain : LS + BS + K * OS = B 0 + BS := by
    calc
      _ = ∑' n, (L n + B (n + 1) + K * O n) := by
        unfold LS BS OS
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
      _ = _ := he.trans hBsum
  exact (ENNReal.add_left_inj hB).mp ((add_right_comm LS _ BS).trans hmain)

set_option maxHeartbeats 800000 in
/-- The expected stopped occupation and the expected living mass account
for the initial power at each strictly subcritical exponent. -/
theorem lintegral_popSum_add_killing (h : IsCellDriving c ξ ζ μ) {α x q : ℝ}
    (hq : 0 ≤ q) (hk : c.kappa q < 0) (hn : c.levy (Iio 0) ≠ 0) (t : ℝ≥0) :
    (∫⁻ w, popSum α x (ξ w) (ζ w) q t ∂μ) +
      ENNReal.ofReal (-(c.kappa q).toReal) *
        (∫⁻ w, (∫⁻ s in Icc (0 : ℝ) (t : ℝ),
          popSum α x (ξ w) (ζ w) (q + α) s.toNNReal) ∂μ) = birthWeight q x := by
  let B (n : ℕ) := ∫⁻ w, bornBirthMass α x q (ξ w) (ζ w) t n ∂μ
  let L (n : ℕ) := ∫⁻ w, generationTest α x (ξ w) (ζ w) n (birthWeight q) t ∂μ
  let O (n : ℕ) := ∫⁻ w, generationOccupation α x (ξ w) (ζ w) n (q + α) t ∂μ
  let K := ENNReal.ofReal (-(c.kappa q).toReal)
  have hbal (n : ℕ) : L n + B (n + 1) + K * O n = B n :=
    lintegral_generation_killing h hq hk.le hn n t
  have hB (n : ℕ) : B n ≤ birthWeight q x * ENNReal.ofReal (subMean c q) ^ n := by
    refine le_trans (lintegral_mono (g := fun w => genSum α x (ξ w) (ζ w) q n) fun w => ?_) ?_
    · have he := unborn_add_born_eq_genSum α x q (ξ w) (ζ w) t n
      change bornBirthMass α x q (ξ w) (ζ w) t n ≤ genSum α x (ξ w) (ζ w) q n
      rw [← he]
      exact le_add_self
    · rw [lintegral_congr_ae (N19.ae_genSum_eq_genBirthSum h α x q n)]
      exact (lintegral_genBirthSum_sub (α := α) h hq hk.le hn x n).le
  have hBfin : (∑' n, B n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hB)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hr : ENNReal.ofReal (subMean c q) < 1 := ENNReal.ofReal_lt_one.mpr (subMean_lt_one hk hn)
    exact ENNReal.mul_ne_top (by unfold birthWeight; split_ifs <;> simp)
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr).ne')
  have htail : (∑' n, B (n + 1)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hBfin
    exact ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h => Nat.succ.inj h) _
  have hB0 : B 0 = birthWeight q x := by
    have hzero (w : Ω) : bornBirthMass α x q (ξ w) (ζ w) t 0 = genSum α x (ξ w) (ζ w) q 0 := by
      unfold bornBirthMass genSum
      apply tsum_congr
      intro u
      have he : u.1 = [] := List.length_eq_zero_iff.mp u.2
      simp only [he, birthTime, zero_le, ite_true, birthWeight]
    simp_rw [B, hzero]
    rw [lintegral_congr_ae (N19.ae_genSum_eq_genBirthSum h α x q 0)]
    simpa only [pow_zero, mul_one] using lintegral_genBirthSum_sub (α := α) h hq hk.le hn x 0
  have hL : (∑' n, L n) = ∫⁻ w, popSum α x (ξ w) (ζ w) q t ∂μ := by
    have hm (n : ℕ) : Measurable (fun w => generationTest α x (ξ w) (ζ w) n (birthWeight q) t) := by
      have hm' : Measurable (fun w => generationTest α x (ξ w) (ζ w) n
          (birthWeight q) (Real.toNNReal (t : ℝ))) :=
        (measurable_generationTest_joint h α x q n).comp
          (measurable_id.prodMk (measurable_const (a := (t : ℝ))))
      rwa [Real.toNNReal_coe] at hm'
    rw [← lintegral_tsum (fun n => (hm n).aemeasurable)]
    exact lintegral_congr fun w => tsum_generationTest α x q (ξ w) (ζ w) t
  have hO : (∑' n, O n) = ∫⁻ w, (∫⁻ s in Icc (0 : ℝ) (t : ℝ),
      popSum α x (ξ w) (ζ w) (q + α) s.toNNReal) ∂μ := by
    have hm (n : ℕ) : Measurable (fun w => generationOccupation α x (ξ w) (ζ w) n (q + α) t) :=
      (measurable_generationTest_joint h α x (q + α) n).lintegral_prod_right'
    rw [← lintegral_tsum (fun n => (hm n).aemeasurable)]
    apply lintegral_congr
    intro w
    unfold generationOccupation
    have hw (n : ℕ) : Measurable (fun s : ℝ => generationTest α x (ξ w) (ζ w) n
        (birthWeight (q + α)) s.toNNReal) :=
      (measurable_generationTest_joint h α x (q + α) n).comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_tsum (fun n => (hw n).aemeasurable)]
    exact lintegral_congr fun s => tsum_generationTest α x (q + α) (ξ w) (ζ w) s.toNNReal
  have he := tsum_population_balance L B O K hbal htail
  rw [hL, hO, hB0] at he
  exact he

/-- The expected power lost on a physical time interval equals the
occupation of living cells at the shifted power times the killing rate. -/
theorem lintegral_popSum_killing_interval (h : IsCellDriving c ξ ζ μ) {α x q : ℝ}
    (hq : 0 ≤ q) (hk : c.kappa q < 0) (hn : c.levy (Iio 0) ≠ 0) {s t : ℝ≥0} (hst : s ≤ t) :
    (∫⁻ w, popSum α x (ξ w) (ζ w) q t ∂μ) +
      ENNReal.ofReal (-(c.kappa q).toReal) *
        (∫⁻ w, (∫⁻ v in Ioc (s : ℝ) (t : ℝ),
          popSum α x (ξ w) (ζ w) (q + α) v.toNNReal) ∂μ) =
      ∫⁻ w, popSum α x (ξ w) (ζ w) q s ∂μ := by
  let K := ENNReal.ofReal (-(c.kappa q).toReal)
  let U (r : ℝ≥0) := ∫⁻ w, popSum α x (ξ w) (ζ w) q r ∂μ
  let F (w : Ω) (r : ℝ) := popSum α x (ξ w) (ζ w) (q + α) r.toNNReal
  let A (r : ℝ≥0) := ∫⁻ w, (∫⁻ v in Icc (0 : ℝ) (r : ℝ), F w v) ∂μ
  let J := ∫⁻ w, (∫⁻ v in Ioc (s : ℝ) (t : ℝ), F w v) ∂μ
  have hs := lintegral_popSum_add_killing (α := α) (x := x) h hq hk hn s
  change U s + K * A s = birthWeight q x at hs
  have ht := lintegral_popSum_add_killing (α := α) (x := x) h hq hk hn t
  change U t + K * A t = birthWeight q x at ht
  have hfin : K * A s ≠ ⊤ := ne_top_of_le_ne_top (by unfold birthWeight; split_ifs <;> simp)
    (hs ▸ le_add_self)
  have hF : Measurable (fun p : Ω × ℝ => F p.1 p.2) := by
    have he (w : Ω) (r : ℝ) : F w r =
        ∑' n, generationTest α x (ξ w) (ζ w) n (birthWeight (q + α)) r.toNNReal :=
      (tsum_generationTest α x (q + α) (ξ w) (ζ w) r.toNNReal).symm
    simp_rw [he]
    exact Measurable.tsum (measurable_generationTest_joint h α x (q + α))
  have hA : A t = A s + J := by
    have hsplit : Icc (0 : ℝ) (t : ℝ) = Icc 0 (s : ℝ) ∪ Ioc (s : ℝ) (t : ℝ) := by
      ext r
      simp only [mem_Icc, mem_union, mem_Ioc]
      constructor
      · intro hh
        rcases le_or_gt r (s : ℝ) with h | h
        · exact Or.inl ⟨hh.1, h⟩
        · exact Or.inr ⟨h, hh.2⟩
      · rintro (hh | hh)
        · exact ⟨hh.1, hh.2.trans (NNReal.coe_le_coe.mpr hst)⟩
        · exact ⟨s.coe_nonneg.trans hh.1.le, hh.2⟩
    have hd : Disjoint (Icc (0 : ℝ) (s : ℝ)) (Ioc (s : ℝ) (t : ℝ)) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.1.not_ge h₁.2
    have hm : Measurable (fun w => ∫⁻ v in Icc (0 : ℝ) (s : ℝ), F w v) :=
      hF.lintegral_prod_right'
    unfold A J
    simp_rw [hsplit, lintegral_union measurableSet_Ioc hd]
    exact lintegral_add_left hm _
  change U t + K * J = U s
  apply (ENNReal.add_left_inj hfin).mp
  rw [add_right_comm, add_assoc, ← mul_add, ← hA, ht, hs]

end GrowthFragmentationMartingales.N28
