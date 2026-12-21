/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.HeightDensity
public import GrowthFragmentationMartingales.Proofs.T68R.FrozenMass
public import GrowthFragmentationMartingales.Proofs.T68.DiscreteTail

public section

open Asymptotics Filter MeasureTheory Set PlanarMapsGrowthFragmentations
open PlanarMapsGrowthFragmentations.PeelingD2 GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open T68

/-- At large half-perimeters the upper harmonic weight has an exact
leading constant, independent of the height and the map. -/
theorem exists_tendsto_fUp_div_power {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) :
    ∃ B : ℝ, 0 < B ∧ Tendsto (fun k : ℕ => fUp q γ k / (k : ℝ) ^ (θ + 3 / 2))
      atTop (𝓝 B) := by
  obtain ⟨B, hB, h⟩ := largest_hittingWeight_equivalent hq
  have h' : (fUp q γ) ~[atTop] (fun k : ℕ => B * (k : ℝ) ^ (θ + 3 / 2)) :=
    h.congr_left (Eventually.of_forall fun k => perimeterHittingWeight_largest q γ k)
  refine ⟨B, hB, ?_⟩
  have H := h'.div (IsEquivalent.refl (u := fun k : ℕ => (k : ℝ) ^ (θ + 3 / 2)))
  apply (H.congr_right ?_).tendsto_const
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  exact mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hk' _).ne'

/-- The nonasymptotic part of the harmonic-weight error can be charged
to the lower harmonic weight. -/
theorem exists_fUp_power_error {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      (∀ k ≥ N, |fUp q γ k - B * (k : ℝ) ^ (θ + 3 / 2)| ≤ ε * (k : ℝ) ^ (θ + 3 / 2)) ∧
      ∀ k : ℕ, 0 < k → |fUp q γ k - B * (k : ℝ) ^ (θ + 3 / 2)| ≤
        ε * (k : ℝ) ^ (θ + 3 / 2) + C * fDown q γ k := by
  obtain ⟨B, hB, hlim⟩ := exists_tendsto_fUp_div_power hq
  obtain ⟨L, _, hL, _, hw⟩ := exists_fDown_power_bounds hq
  refine ⟨B, hB, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim ε hε)
  let p := θ + 3 / 2
  have H (k : ℕ) (hk : N + 1 ≤ k) :
      |fUp q γ k - B * (k : ℝ) ^ p| ≤ ε * (k : ℝ) ^ p := by
    have hc : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hpow := Real.rpow_pos_of_pos hc p
    have he : |fUp q γ k / (k : ℝ) ^ p - B| ≤ ε := by
      simpa only [Real.dist_eq, p] using (hN k (by omega)).le
    apply (div_le_iff₀ hpow).mp
    calc
      _ = |(fUp q γ k - B * (k : ℝ) ^ p) / (k : ℝ) ^ p| := by rw [abs_div, abs_of_pos hpow]
      _ ≤ _ := by rwa [sub_div, mul_div_cancel_right₀ _ hpow.ne']
  let C := (2 + B / L) * (N + 1 : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨N + 1, C, hC, H, fun k hk => ?_⟩
  by_cases hn : N + 1 ≤ k
  · exact (H k hn).trans (le_add_of_nonneg_right (mul_nonneg hC ((hw k hk).1.trans' (by positivity))))
  · have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    have hsmall : (k : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast (show k ≤ N + 1 by omega)
    have hpow : (k : ℝ) ^ p = (k : ℝ) * (k : ℝ) ^ (θ + 1 / 2) := by
      rw [show p = 1 + (θ + 1 / 2) by dsimp [p]; ring, Real.rpow_add hk', Real.rpow_one]
    have hdown := (hw k hk).1
    have hdown0 : 0 ≤ fDown q γ k := (by positivity : 0 ≤ L * (k : ℝ) ^ (θ + 1 / 2)).trans hdown
    have hup : fUp q γ k = 2 * (k : ℝ) * fDown q γ k := by
      rw [fUp, fDown, P61.hUp_eq_two_mul_hDown, mul_div_assoc]
    have hcomp : B * (k : ℝ) ^ p ≤ B / L * (k : ℝ) * fDown q γ k := by
      rw [hpow]
      have hp := mul_le_mul_of_nonneg_left hdown (show 0 ≤ B / L * (k : ℝ) by positivity)
      convert hp using 1
      field_simp
    calc
      _ ≤ fUp q γ k + B * (k : ℝ) ^ p := by
        have hU : 0 ≤ fUp q γ k := by rw [hup]; positivity
        have hD : 0 ≤ B * (k : ℝ) ^ p := by positivity
        simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg hU, abs_of_nonneg hD] using
          (abs_sub_le (fUp q γ k) 0 (B * (k : ℝ) ^ p))
      _ ≤ (2 + B / L) * (k : ℝ) * fDown q γ k := by rw [hup]; linarith
      _ ≤ C * fDown q γ k := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsmall (by positivity)) hdown0
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- The empirical power readout approximates the normalized harmonic
mass, with an explicit finite-perimeter error. -/
theorem exists_normalized_frontier_weight_error {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ ℓ ≥ N, 0 < ℓ → ∀ {I : Type} [Fintype I] (k : I → ℕ), (∀ i, 0 < k i) →
        let p := θ + 3 / 2
        let S := ∑ i, ((k i : ℝ) / ℓ) ^ p
        |(∑ i, fUp q γ (k i)) / fUp q γ ℓ - S| ≤
          (2 * ε * (ℓ : ℝ) ^ p * S + C * ∑ i, fDown q γ (k i)) / fUp q γ ℓ := by
  obtain ⟨B, hB, h⟩ := exists_fUp_power_error hq
  refine ⟨B, hB, fun ε hε => ?_⟩
  obtain ⟨N, C, hC, h₁, h₂⟩ := h ε hε
  refine ⟨N, C, hC, fun ℓ hN hℓ I _ k hk => ?_⟩
  let p := θ + 3 / 2
  let S := ∑ i, ((k i : ℝ) / ℓ) ^ p
  let W := ∑ i, fUp q γ (k i)
  let V := ∑ i, fDown q γ (k i)
  have hd : 0 < fUp q γ ℓ := fUp_positive hq hℓ
  have hl : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hlp : 0 < (ℓ : ℝ) ^ p := Real.rpow_pos_of_pos hl _
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have he : (ℓ : ℝ) ^ p * S = ∑ i, (k i : ℝ) ^ p := by
    dsimp [S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.div_rpow (by positivity) hl.le, mul_div_cancel₀ _ hlp.ne']
  have herr : |W - B * ((ℓ : ℝ) ^ p * S)| ≤ ε * ((ℓ : ℝ) ^ p * S) + C * V := by
    rw [he]
    simp only [W, V, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => h₂ _ (hk i))
  have hinit : |B * ((ℓ : ℝ) ^ p * S) - fUp q γ ℓ * S| ≤ ε * ((ℓ : ℝ) ^ p * S) := by
    rw [← mul_assoc, ← sub_mul, abs_mul, abs_of_nonneg hs, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_right (h₁ ℓ hN) hs).trans_eq (mul_assoc ..)
  change |W / fUp q γ ℓ - S| ≤ (2 * ε * (ℓ : ℝ) ^ p * S + C * V) / fUp q γ ℓ
  rw [← show (W - fUp q γ ℓ * S) / fUp q γ ℓ = W / fUp q γ ℓ - S by
      rw [sub_div, mul_comm (fUp q γ ℓ) S, mul_div_cancel_right₀ _ hd.ne'],
    abs_div, abs_of_pos hd]
  apply (div_le_div_iff_of_pos_right hd).mpr
  calc
    _ ≤ |W - B * ((ℓ : ℝ) ^ p * S)| + |B * ((ℓ : ℝ) ^ p * S) - fUp q γ ℓ * S| := by
      simpa only [sub_add_sub_cancel] using
        (abs_add_le (W - B * ((ℓ : ℝ) ^ p * S)) (B * ((ℓ : ℝ) ^ p * S) - fUp q γ ℓ * S))
    _ ≤ _ := (add_le_add herr hinit).trans_eq (by ring)


/-- The area and cycle martingales control the calibration error at each
peeling step, with a factor `1 / ℓ` on the area contribution. -/
theorem exists_frontier_normalized_error_le {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {ℓ : ℕ}, N ≤ ℓ → 0 < ℓ →
      ∀ (A : EdgePeelingAlgorithm) (n : ℕ) (m : BMap) [Finite m.Dart],
        |upperFrontierMass q γ A n m / fUp q γ ℓ -
          ∑ i : Fin (A.explore m n).holes.length,
            ((((A.explore m n).holes[i].length / 2 : ℕ) : ℝ) / ℓ) ^ (θ + 3 / 2)| ≤
          ε * (upperFrontierMass q γ A n m / fUp q γ ℓ) +
            (C / ℓ) * (A.areaMart q γ n m / fDown q γ ℓ) := by
  obtain ⟨L, hL, hbound⟩ := exists_fUp_lower_power_bound hq
  obtain ⟨_, _, h⟩ := exists_normalized_frontier_weight_error hq
  obtain ⟨N, C, hC, herr⟩ := h (ε * L / 2) (half_pos (mul_pos hε hL))
  refine ⟨N, C / 2, by positivity, fun {ℓ} hN hℓ A n m _ => ?_⟩
  let e := A.explore m n
  let I := Fin e.holes.length
  let k (i : I) := e.holes[i].length / 2
  let p := θ + 3 / 2
  let S := ∑ i : I, ((k i : ℝ) / ℓ) ^ p
  let W := upperFrontierMass q γ A n m
  let V := ∑ i : I, fDown q γ (k i)
  let F := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  have hk (i : I) : 0 < k i := hole_halfPerimeter_pos F (List.getElem_mem i.isLt)
  have hW : W = ∑ i : I, fUp q γ (k i) := by
    unfold W upperFrontierMass
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
    rfl
  have hV : V ≤ A.areaMart q γ n m := by
    unfold EdgePeelingAlgorithm.areaMart
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hl : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hlp : 0 < (ℓ : ℝ) ^ p := Real.rpow_pos_of_pos hl _
  have hD := P63.fDown_pos hq hℓ
  have hU := fUp_positive hq hℓ
  have hUD : fUp q γ ℓ = 2 * (ℓ : ℝ) * fDown q γ ℓ := by
    rw [fUp, fDown, P61.hUp_eq_two_mul_hDown, mul_div_assoc]
  have hs : L * ((ℓ : ℝ) ^ p * S) ≤ W := by
    unfold S
    rw [hW, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Real.div_rpow (by positivity) hl.le, mul_div_cancel₀ _ hlp.ne']
    exact hbound _ (hk i)
  have H := herr ℓ hN hℓ k hk
  rw [← hW] at H
  refine H.trans ?_
  calc
    _ = (ε * (L * ((ℓ : ℝ) ^ p * S))) / fUp q γ ℓ + C * V / fUp q γ ℓ := by ring
    _ ≤ (ε * W) / fUp q γ ℓ + C * A.areaMart q γ n m / fUp q γ ℓ :=
      add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hε.le) hU.le)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV hC) hU.le)
    _ = _ := by
      change _ = ε * (W / fUp q γ ℓ) + _
      rw [hUD]
      field_simp

/-- At the first settled history the power norm of the ranked ball is
exactly the sum of the normalized half-perimeter powers. -/
theorem rankedBall_power_eq_frontier {m : BMap} [Finite m.Dart] {r n : ℕ}
    (hn : FirstSettled m r n) {p : ℝ} (hp : 1 ≤ p) (ℓ : ℕ) :
    (∑' j : ℕ, (rankFamily p (fun D : dualBallCycles m.toRootedMap r =>
      (D.val.ncard : ℝ) / 2 / ℓ)) j ^ p) =
      ∑ i : Fin (layerAlgorithm.explore m n).holes.length,
        ((((layerAlgorithm.explore m n).holes[i].length / 2 : ℕ) : ℝ) / ℓ) ^ p := by
  rw [rank_dualBall_eq_firstSettled (finite_hasFiniteApproximants m) hn p ℓ]
  rw [(rankFamily_spec_and_sum hp _ (fun _ => by positivity) Summable.of_finite).2, tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  let F := frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m n)
  have he := cutRootedMap_even_perimeter F (List.getElem_mem i.isLt)
  have he' : Even (layerAlgorithm.explore m n).holes[i.val].length := by
    simpa only [cutRootedMap_perimeter] using he
  obtain ⟨a, ha⟩ := he'
  change (((layerAlgorithm.explore m n).holes[i.val].length : ℝ) / 2 / ℓ) ^ p =
    (((((layerAlgorithm.explore m n).holes[i.val].length / 2 : ℕ) : ℝ)) / ℓ) ^ p
  rw [ha, show (a + a) / 2 = a by omega, Nat.cast_add]
  ring_nf

/-- The error of replacing the density by the ranked power is bounded
at every radius by the two normalized exploration martingales. -/
theorem exists_heightLikelihood_power_error_le {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {ℓ : ℕ}, N ≤ ℓ → 0 < ℓ →
      ∀ (m : BMap) [Finite m.Dart], ∀ r, ∃ n,
        |(heightLikelihood q γ ℓ r m).toReal -
          ∑' j : ℕ, (rankFamily (θ + 3 / 2) (fun D : dualBallCycles m.toRootedMap r =>
            (D.val.ncard : ℝ) / 2 / ℓ)) j ^ (θ + 3 / 2)| ≤
          ε * (upperFrontierMass q γ layerAlgorithm n m / fUp q γ ℓ) +
            (C / ℓ) * (layerAlgorithm.areaMart q γ n m / fDown q γ ℓ) := by
  obtain ⟨N, C, hC, H⟩ := exists_frontier_normalized_error_le hq hε
  refine ⟨N, C, hC, fun {ℓ} hN hℓ m _ r => ?_⟩
  obtain ⟨n, hn⟩ := exists_firstSettled m (finite_hasFiniteApproximants m) r
  refine ⟨n, ?_⟩
  have hp : 1 ≤ θ + 3 / 2 := by linarith [hq.2.2.2.1]
  rw [rankedBall_power_eq_frontier hn hp ℓ, heightLikelihood_of_firstSettled hn,
    ENNReal.toReal_ofReal]
  · exact H hN hℓ layerAlgorithm n m
  · have hU := fUp_positive hq hℓ
    apply div_nonneg _ hU.le
    change 0 ≤ layerAlgorithm.cycleMart q γ n m
    exact P64.cycleMart_nonneg layerAlgorithm hq n m


/-- The density calibration error vanishes in ordinary outer probability
uniformly over all integer heights. -/
theorem tendsto_measure_heightLikelihood_power_error_zero
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun ℓ : ℕ => boltzmannLaw q ℓ {m | ∃ r : ℕ,
      η < |(heightLikelihood q γ ℓ r m).toReal -
        ∑' j : ℕ, (rankFamily (θ + 3 / 2) (fun D : dualBallCycles m.toRootedMap r =>
          (D.val.ncard : ℝ) / 2 / ℓ)) j ^ (θ + 3 / 2)|}) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h => (not_lt_of_ge bot_le h).elim, fun e he => ?_⟩
  have Hlim : Tendsto (fun K : ℕ => ENNReal.ofReal (2 / (K : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  obtain ⟨K, hK, hKe⟩ := ((eventually_gt_atTop (0 : ℕ)).and (Hlim.eventually_lt_const he)).exists
  have hK' : 0 < (K : ℝ) := by exact_mod_cast hK
  let ε := η / (2 * K)
  have hε : 0 < ε := div_pos hη (by positivity)
  obtain ⟨N, C, hC, herr⟩ := exists_heightLikelihood_power_error_le hq hε
  obtain ⟨M, hM⟩ := exists_nat_gt (C / ε)
  filter_upwards [eventually_ge_atTop (max N (max 1 M))] with ℓ hl
  have hN : N ≤ ℓ := (le_max_left _ _).trans hl
  have hℓ : 0 < ℓ := zero_lt_one.trans_le ((le_max_left _ _).trans ((le_max_right _ _).trans hl))
  have hl' : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hMℓ : M ≤ ℓ := (le_max_right _ _).trans ((le_max_right _ _).trans hl)
  have hMℓ' : (M : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hMℓ
  have hCℓ : C / (ℓ : ℝ) ≤ ε :=
    (div_le_iff₀ hl').mpr (by
      exact ((div_lt_iff₀ hε).mp (hM.trans_le hMℓ')).le.trans_eq (mul_comm ..))
  have hU := fUp_positive hq hℓ
  have hD := P63.fDown_pos hq hℓ
  let A := layerAlgorithm
  let μ := boltzmannLaw q ℓ
  let E := {m | ∃ n, (K : ℝ) * fUp q γ ℓ ≤ upperFrontierMass q γ A n m}
  let F := {m | ∃ n, (K : ℝ) * fDown q γ ℓ ≤ A.areaMart q γ n m}
  have hEt : μ E ≤ ENNReal.ofReal (1 / (K : ℝ)) := by
    have H := measure_upperFrontier_sup_le hq A hℓ (mul_pos hK' hU)
    simpa only [E, μ, show fUp q γ ℓ / ((K : ℝ) * fUp q γ ℓ) = 1 / K by field_simp] using H
  have hFt : μ F ≤ ENNReal.ofReal (1 / (K : ℝ)) := by
    let b := ((K : ℝ) * fDown q γ ℓ).toNNReal
    have hb : (b : ℝ) = (K : ℝ) * fDown q γ ℓ := Real.coe_toNNReal _ (mul_nonneg hK'.le hD.le)
    have hbp : 0 < b := NNReal.coe_pos.mp (hb ▸ mul_pos hK' hD)
    have H := measure_areaMart_sup_le hq hℓ A b
    change (b : ℝ≥0∞) * μ {m | ∃ n, (b : ℝ) ≤ A.areaMart q γ n m} ≤ _ at H
    rw [hb] at H
    have hdiv : μ F ≤ ENNReal.ofReal (fDown q γ ℓ) / (b : ℝ≥0∞) := by
      apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.mpr hbp.ne'))
        (Or.inl ENNReal.coe_ne_top)).mpr
      rw [mul_comm]
      exact H
    rw [ENNReal.coe_nnreal_eq b, hb, ← ENNReal.ofReal_div_of_pos (mul_pos hK' hD)] at hdiv
    simpa only [show fDown q γ ℓ / ((K : ℝ) * fDown q γ ℓ) = 1 / K by field_simp] using hdiv
  have H : μ {m | ∃ r : ℕ,
      η < |(heightLikelihood q γ ℓ r m).toReal -
        ∑' j : ℕ, (rankFamily (θ + 3 / 2) (fun D : dualBallCycles m.toRootedMap r =>
          (D.val.ncard : ℝ) / 2 / ℓ)) j ^ (θ + 3 / 2)|} ≤ μ (E ∪ F) := by
    apply measure_mono_ae
    filter_upwards [P64.ae_finiteDart_boltzmannLaw q ℓ] with m hm
    rintro ⟨r, hr⟩
    let : Finite m.Dart := hm
    obtain ⟨n, hn⟩ := herr hN hℓ m r
    by_contra hb
    have hne : ¬ (K : ℝ) * fUp q γ ℓ ≤ upperFrontierMass q γ A n m :=
      fun h => hb (Or.inl ⟨n, h⟩)
    have hnf : ¬ (K : ℝ) * fDown q γ ℓ ≤ A.areaMart q γ n m :=
      fun h => hb (Or.inr ⟨n, h⟩)
    have hu := (div_lt_iff₀ hU).mpr (lt_of_not_ge hne)
    have hf := (div_lt_iff₀ hD).mpr (lt_of_not_ge hnf)
    have hw : ε * (K : ℝ) + (C / ℓ) * (K : ℝ) ≤ η := by
      calc
        _ ≤ ε * (K : ℝ) + ε * (K : ℝ) := add_le_add le_rfl (mul_le_mul_of_nonneg_right hCℓ hK'.le)
        _ = η := by dsimp [ε]; field_simp; ring
    exact hr.not_ge (hn.trans ((add_le_add (mul_le_mul_of_nonneg_left hu.le hε.le)
      (mul_le_mul_of_nonneg_left hf.le (div_nonneg hC hl'.le))).trans hw))
  refine (H.trans ((measure_union_le _ _).trans (add_le_add hEt hFt))).trans_lt ?_
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 1 / (K : ℝ)) (by positivity : 0 ≤ 1 / (K : ℝ)),
    ← add_div, one_add_one_eq_two]
  exact hKe

end GrowthFragmentationMartingales.T68R
