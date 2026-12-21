/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.LayerIntegral
public import GrowthFragmentationMartingales.Proofs.T68.OrdinaryClockErrors
public import Mathlib.MeasureTheory.Function.Floor

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

private theorem layerTurnDuration_le_perimeter {m : BMap} [Finite m.Dart] (r : ℕ) :
    let pick := @EdgePeelingAlgorithm.pickLargest m.Dart
    let k := layerWatchStart m pick r
    layerTurnDuration m pick r k ≤ 2 * layerAlgorithm.perimLargest m k := by
  dsimp only
  let pick := @EdgePeelingAlgorithm.pickLargest m.Dart
  let k := layerWatchStart m pick r
  let A := layerAlgorithm
  change layerTurnDuration m pick r k ≤ 2 * A.perimLargest m k
  rcases hs : A.distSeq m pick k with ⟨n,_ | c⟩
  · change layerAlgorithm.distSeq m pick k = (n,none) at hs
    have hn : watchedRemaining m pick r (k+0) = 0 := by simp [watchedRemaining,hs]
    rw [layerTurnDuration_eq hn (by simp)]
    exact Nat.zero_le _
  · have hk := distSeq_mem_at_start A m pick (fun _ _ => List.mem_of_find?_eq_some) k hs
    have H := (layerWatchStart_spec (finite_hasFiniteApproximants m) pick
      (fun _ _ => List.mem_of_find?_eq_some) r).1 c (congrArg Prod.snd hs)
    obtain ⟨t,ht,hz,hpos,_⟩ := exists_turn_completion_le_length (finite_hasFiniteApproximants m)
      pick (fun _ _ => List.mem_of_find?_eq_some) (congrArg Prod.snd hs) H
    rw [layerTurnDuration_eq hz hpos]
    have F := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
    obtain ⟨b,hb⟩ := (cutRootedMap_perimeter F hk) ▸ cutRootedMap_even_perimeter F hk
    have hP : A.perimLargest m k = c.length / 2 := by
      unfold EdgePeelingAlgorithm.perimLargest EdgePeelingAlgorithm.distHalfPerim
      change ((A.distSeq m pick k).2.map List.length).getD 0 / 2 = _
      rw [hs]
      rfl
    omega

private theorem intervalIntegrable_floor_reciprocal (P : ℕ → ℕ) (ℓ a t : ℝ) (hℓ : 0 ≤ ℓ) :
    IntervalIntegrable (fun s : ℝ => 1 / ((P ⌊a*s⌋₊ : ℝ) / ℓ)) volume 0 t := by
  rw [intervalIntegrable_iff]
  have hm : Measurable (fun s : ℝ => 1 / ((P ⌊a*s⌋₊ : ℝ) / ℓ)) :=
    (measurable_of_countable (fun k : ℕ => 1 / ((P k : ℝ) / ℓ))).comp
      (measurable_const.mul measurable_id).nat_floor
  refine (integrableOn_const (C := ℓ) (hs := by simp [Real.volume_uIoc])).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs,one_div_div,abs_of_nonneg (by positivity)]
  by_cases h : P ⌊a*s⌋₊ = 0
  · simp [h,hℓ]
  · have H : (1 : ℝ) ≤ P ⌊a*s⌋₊ := by exact_mod_cast Nat.pos_of_ne_zero h
    exact (div_le_div_of_nonneg_left hℓ zero_lt_one H).trans_eq (div_one _)

/-- The actual ordinary height divided by its scale minus the calibrated
reciprocal sum, written as an integral on the peeling time mesh. -/
@[expose] noncomputable def ordinaryClockError (q : ℕ → NNReal) (γ : ℝ)
    (ℓ : ℕ) (d t : ℝ) (m : BMap) : ℝ :=
  let a := (ℓ : ℝ)*d
  let P (i : ℕ) := (layerAlgorithm.perimLargest m i : ℝ)
  let r := layerWatchHeight m EdgePeelingAlgorithm.pickLargest ⌊a*t⌋₊
  (r : ℝ) / d - (aq q γ / 2) * (∫ s in (0:ℝ)..t, 1 / (P ⌊a*s⌋₊ / ℓ))

/-- The uniform statistical turn bounds apply to the actual reciprocal
clock whenever the peeling path stays in a macroscopic size band. -/
theorem ordinaryClockError_le_of_budget {q : ℕ → NNReal} {γ : ℝ} (hcoeff : 0 < aq q γ / 2)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {d floor cap η t : ℝ} (hd : 0 < d)
    (hf : 0 < floor) (hη : 0 ≤ η) (ht : 0 ≤ t)
    (m : BMap) [Finite m.Dart] :
    let k := ⌊(ℓ : ℝ)*d*t⌋₊
    let pick := @EdgePeelingAlgorithm.pickLargest m.Dart
    let r := layerWatchHeight m pick k
    (∀ i ≤ k, floor ≤ (layerAlgorithm.perimLargest m i : ℝ) / ℓ ∧
        (layerAlgorithm.perimLargest m i : ℝ) / ℓ ≤ cap) →
    |ordinaryClockError q γ ℓ d t m| ≤
      (aq q γ / 2 / d) * (∑ j ∈ Finset.range r, (ordinaryTurnError q γ floor ℓ j m).toReal) +
        (aq q γ / 2) * (η / floor * t +
          2*cap / (d*floor) * ((∑ j ∈ Finset.range r, (ordinaryTurnWindowFailure floor η ℓ j m).toReal) + 1)) := by
  dsimp only
  intro hband
  let a := (ℓ : ℝ)*d
  let k := ⌊a*t⌋₊
  let pick := @EdgePeelingAlgorithm.pickLargest m.Dart
  let r := layerWatchHeight m pick k
  let M := layerWatchStart m pick
  let P (i : ℕ) := (layerAlgorithm.perimLargest m i : ℝ)
  let L (i : ℕ) := (layerTurnDuration m pick i (M i) : ℝ)
  let good (j : ℕ) := ∀ i ≤ layerTurnDuration m pick j (M j),
    |P (M j+i) / P (M j) - 1| ≤ η
  let coeff := aq q γ / 2
  have hℓ' : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  change ∀ i ≤ k, floor ≤ P i / ℓ ∧ P i / ℓ ≤ cap at hband
  have hk : (layerAlgorithm.distSeq m pick k).2 ≠ none := by
    intro hn
    have H := hf.trans_le (hband k le_rfl).1
    unfold P EdgePeelingAlgorithm.perimLargest EdgePeelingAlgorithm.distHalfPerim at H
    change 0 < ((Option.map List.length (layerAlgorithm.distSeq m pick k).2).getD 0 / 2 : ℕ) / (ℓ : ℝ) at H
    simp [hn] at H
  have hM : M r ≤ k := (layerWatchHeight_live (finite_hasFiniteApproximants m) pick
    (fun _ _ => List.mem_of_find?_eq_some) hk).1
  have hMj (j : ℕ) (hj : j ≤ r) : M j ≤ k :=
    ((layerWatchStart_monotone m pick) hj).trans hM
  have hfloor (j : ℕ) (hj : j ≤ r) : floor * ℓ ≤ P (M j) :=
    (le_div_iff₀ hℓ').mp (hband _ (hMj j hj)).1
  have hcap' (j : ℕ) (hj : j ≤ r) : P (M j) ≤ cap * ℓ :=
    (div_le_iff₀ hℓ').mp (hband _ (hMj j hj)).2
  have hwin (j : ℕ) (_ : j < r) (hg : good j) (i : ℕ) (hi : M j ≤ i) (hi' : i ≤ M (j+1)) :
      |P i / P (M j) - 1| ≤ η := by
    change i ≤ M j + layerTurnDuration m pick j (M j) at hi'
    have h := hg (i-M j) (by omega)
    rw [show M j + (i-M j) = i by omega] at h
    exact h
  have H := layerWatch_reciprocal_error_le (finite_hasFiniteApproximants m) pick
    (fun _ _ => List.mem_of_find?_eq_some) hℓ' hd hcoeff hf hη ht good
    (fun i hi => (hband i hi).1) hwin
    (intervalIntegrable_floor_reciprocal (layerAlgorithm.perimLargest m) _ _ _ hℓ'.le)
  have he (j : ℕ) (hj : j ∈ Finset.range r) :
      |L j / P (M j) - 1 / coeff| = (ordinaryTurnError q γ floor ℓ j m).toReal := by
    have hj' := (Finset.mem_range.mp hj).le
    have hEq : 1 / coeff = 2 / aq q γ := by dsimp [coeff]; ring
    change _ = (if floor * ℓ ≤ P (M j) then edist (L j / P (M j)) (2 / aq q γ) else 0).toReal
    rw [ite_eq_left (hfloor j hj'),edist_dist,Real.dist_eq,ENNReal.toReal_ofReal (abs_nonneg _),hEq]
  have hw (j : ℕ) (hj : j ∈ Finset.range r) :
      (ordinaryTurnWindowFailure floor η ℓ j m).toReal = if ¬ good j then 1 else 0 := by
    have hj' := (Finset.mem_range.mp hj).le
    have heq : (∃ i ≤ layerTurnDuration m pick j (M j), η < |P (M j+i) / P (M j) - 1|) ↔ ¬ good j := by
      simp only [good,not_forall,not_le,exists_prop]
    change (if floor * ℓ ≤ P (M j) ∧ (∃ i ≤ layerTurnDuration m pick j (M j),
      η < |P (M j+i) / P (M j) - 1|) then (1 : ℝ≥0∞) else 0).toReal = _
    by_cases h : good j <;> simp [h,heq,hfloor j hj']
  have hlen (j : ℕ) (hj : j ≤ r) : L j / (a * floor) ≤ 2*cap / (d*floor) := by
    have hn := layerTurnDuration_le_perimeter (m := m) j
    change layerTurnDuration m pick j (M j) ≤ 2 * layerAlgorithm.perimLargest m (M j) at hn
    have hh : L j ≤ 2 * P (M j) := by
      dsimp only [L,P]
      exact_mod_cast hn
    have H := hh.trans (mul_le_mul_of_nonneg_left (hcap' j hj) (by norm_num : (0 : ℝ) ≤ 2))
    have ha : 0 < a * floor := by positivity
    refine (div_le_div_of_nonneg_right H ha.le).trans_eq ?_
    dsimp only [a]
    field_simp
  have hs : (∑ j ∈ (Finset.range r).filter (fun j => ¬ good j), L j / (a * floor)) ≤
      (2*cap / (d*floor)) * (∑ j ∈ Finset.range r, (ordinaryTurnWindowFailure floor η ℓ j m).toReal) := by
    rw [Finset.sum_congr rfl hw,Finset.mul_sum]
    simp only [mul_ite,mul_one,mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum (fun j hj => ?_)
    exact hlen j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1).le
  change |_| ≤ (coeff / d) * (∑ j ∈ Finset.range r, (ordinaryTurnError q γ floor ℓ j m).toReal) +
    coeff * (η / floor * t + 2*cap / (d*floor) *
      ((∑ j ∈ Finset.range r, (ordinaryTurnWindowFailure floor η ℓ j m).toReal) + 1))
  change |ordinaryClockError q γ ℓ d t m| ≤
    (coeff/d) * (∑ j ∈ Finset.range r, |L j / P (M j) - 1 / coeff|) +
      coeff * (η/floor*t + (∑ j ∈ (Finset.range r).filter (fun j => ¬ good j),
        L j / (a * floor)) + L r / (a * floor)) at H
  refine H.trans ?_
  rw [Finset.sum_congr rfl he]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hcoeff.le)
  rw [add_assoc,mul_add,mul_one]
  exact add_le_add le_rfl (add_le_add hs (hlen r le_rfl))

private theorem sum_toReal_le_of_average_lt {N n : ℕ} (hN : 0 < N) (f : ℕ → ℝ≥0∞)
    (hf : ∀ j, f j ≠ ⊤) {e : ℝ} (he : 0 ≤ e)
    (h : ¬ ENNReal.ofReal e ≤ (∑ j ∈ Finset.range n, f j) / (N : ℝ≥0∞)) :
    (∑ j ∈ Finset.range n, (f j).toReal) ≤ e * N := by
  have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_of_lt (lt_of_not_ge h))
  rw [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_ofReal he,
    ENNReal.toReal_sum (fun j _ => hf j)] at H
  exact (div_le_iff₀ (by exact_mod_cast hN)).mp H

/-- On every fixed macroscopic band the ordinary reciprocal-clock error
vanishes uniformly over the peeling-time horizon, in probability. -/
theorem tendsto_ordinary_reciprocalClock_on_band
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {floor cap T C : ℝ} (hf : 0 < floor) (hc : 0 < cap) (hT : 0 ≤ T) (hC : 0 < C)
    (d : ℕ → ℝ) (hd : Tendsto d atTop atTop) (N : ℕ → ℕ)
    (hN : ∀ᶠ ℓ in atTop, 0 < N ℓ ∧ (N ℓ : ℝ) ≤ C * d ℓ)
    (hbudget : ∀ᶠ ℓ : ℕ in atTop, (⌊(ℓ : ℝ)*d ℓ*T⌋₊ : ℝ) ≤
      (floor * ℓ) * ((1 / aq q γ) * N ℓ))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun ℓ => boltzmannLaw q ℓ {m |
      (∀ i ≤ ⌊(ℓ : ℝ)*d ℓ*T⌋₊, floor ≤ (layerAlgorithm.perimLargest m i : ℝ) / ℓ ∧
        (layerAlgorithm.perimLargest m i : ℝ) / ℓ ≤ cap) ∧
      ∃ t ∈ Icc (0:ℝ) T, ε ≤ |ordinaryClockError q γ ℓ (d ℓ) t m|})
      atTop (𝓝 0) := by
  let coeff := aq q γ / 2
  have haq : 0 < aq q γ := by unfold aq; positivity
  have hpos : 0 < coeff := by dsimp [coeff]; positivity
  let K := 2*cap / floor
  have hK : 0 < K := by dsimp [K]; positivity
  let e := (ε/2) / (coeff * (C + K*C + T/floor) + 1)
  have heDen : 0 < coeff * (C + K*C + T/floor) + 1 := by positivity
  have he : 0 < e := div_pos (half_pos hε) heDen
  have heSum : e * (coeff * (C + K*C + T/floor) + 1) = ε/2 :=
    div_mul_cancel₀ _ heDen.ne'
  let H (ℓ : ℕ) := ⌊(ℓ : ℝ)*d ℓ*T⌋₊
  let O (ℓ : ℕ) := {u | 0 < N ℓ ∧
    layerWatchStart u EdgePeelingAlgorithm.pickLargest (N ℓ) ≤ H ℓ ∧
      ∀ r < N ℓ, floor * ℓ ≤ layerAlgorithm.perimLargest u
        (layerWatchStart u EdgePeelingAlgorithm.pickLargest r)}
  let E (ℓ : ℕ) := {u | ∃ n ≤ N ℓ, ENNReal.ofReal e ≤
    (∑ r ∈ Finset.range n, ordinaryTurnError q γ floor ℓ r u) / (N ℓ : ℝ≥0∞)}
  let W (ℓ : ℕ) := {u | ∃ n ≤ N ℓ, ENNReal.ofReal e ≤
    (∑ r ∈ Finset.range n, ordinaryTurnWindowFailure floor e ℓ r u) / (N ℓ : ℝ≥0∞)}
  have hO : Tendsto (fun ℓ => boltzmannLaw q ℓ (O ℓ)) atTop (𝓝 0) :=
    tendsto_ordinary_mesh_budget_overrun hq hθ hf (one_div_pos.mpr haq)
      (by rw [mul_one_div]) N H hbudget
  have hE : Tendsto (fun ℓ => boltzmannLaw q ℓ (E ℓ)) atTop (𝓝 0) :=
    tendsto_uniform_prefix_ordinary_mesh_turn_error hq hθ hf N
      (ENNReal.ofReal_pos.mpr he) ENNReal.ofReal_ne_top
  have hW : Tendsto (fun ℓ => boltzmannLaw q ℓ (W ℓ)) atTop (𝓝 0) :=
    tendsto_uniform_prefix_ordinary_mesh_window_failures hq hθ hf he N
      (ENNReal.ofReal_pos.mpr he) ENNReal.ofReal_ne_top
  have Hlim := hO.add (hE.add hW)
  simp only [add_zero] at Hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  have hlarge := hd.eventually_ge_atTop (2*(coeff*K)/ε + 1)
  filter_upwards [hlarge,hN,eventually_gt_atTop (0 : ℕ)] with ℓ hl hN hℓ
  have hdpos : 0 < d ℓ := by linarith [show 0 ≤ 2*(coeff*K)/ε by positivity]
  have hres : coeff*K / d ℓ ≤ ε/2 := by
    apply (div_le_iff₀ hdpos).mpr
    have H := (div_le_iff₀ hε).mp (show 2*(coeff*K)/ε ≤ d ℓ by linarith)
    nlinarith
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_union_le (E ℓ) (W ℓ))))
  filter_upwards [P64.ae_finiteDart_perimeter_boltzmannLaw q ℓ] with m hm ⟨hb,t,ht,hebad⟩
  let : Finite m.Dart := hm.1
  by_contra! h
  have hnO : m ∉ O ℓ := fun ho => h (Or.inl ho)
  have hnE : m ∉ E ℓ := fun he => h (Or.inr (Or.inl he))
  have hnW : m ∉ W ℓ := fun hw => h (Or.inr (Or.inr hw))
  let k := ⌊(ℓ : ℝ)*d ℓ*t⌋₊
  let P (i : ℕ) : ℝ := layerAlgorithm.perimLargest m i
  let pick := @EdgePeelingAlgorithm.pickLargest m.Dart
  let M := layerWatchStart m pick
  let r := layerWatchHeight m pick k
  have hℓ' : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hkH : k ≤ H ℓ := Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have hband (i : ℕ) (hi : i ≤ k) : floor ≤ P i / ℓ ∧ P i / ℓ ≤ cap := hb i (hi.trans hkH)
  have hKlive : (layerAlgorithm.distSeq m pick k).2 ≠ none := by
    intro hn
    have HH := hf.trans_le (hband k le_rfl).1
    unfold P EdgePeelingAlgorithm.perimLargest EdgePeelingAlgorithm.distHalfPerim at HH
    change 0 < ((((layerAlgorithm.distSeq m pick k).2.map List.length).getD 0 / 2 : ℕ) : ℝ) / ℓ at HH
    simp [hn] at HH
  have hM : M r ≤ k := (layerWatchHeight_live (finite_hasFiniteApproximants m) pick
    (fun _ _ => List.mem_of_find?_eq_some) hKlive).1
  have hnr : r ≤ N ℓ := by
    by_contra! hgt
    have hMN := ((layerWatchStart_monotone m pick) hgt.le).trans hM
    refine hnO ⟨hN.1,hMN.trans hkH,fun j hj => ?_⟩
    exact (le_div_iff₀ hℓ').mp (hband _ (((layerWatchStart_monotone m pick) hj.le).trans hMN)).1
  have hlen (i : ℕ) : ordinaryTurnError q γ floor ℓ i m ≠ ⊤ := by
    dsimp only [ordinaryTurnError]
    split <;> simp [edist_ne_top]
  have hwin (i : ℕ) : ordinaryTurnWindowFailure floor e ℓ i m ≠ ⊤ := by
    dsimp only [ordinaryTurnWindowFailure]
    split <;> simp
  have H1 := sum_toReal_le_of_average_lt hN.1 _ hlen he.le (fun h => hnE ⟨r,hnr,h⟩)
  have H2 := sum_toReal_le_of_average_lt hN.1 _ hwin he.le (fun h => hnW ⟨r,hnr,h⟩)
  have HH := ordinaryClockError_le_of_budget hpos hℓ hdpos hf he.le ht.1 m hband
  rw [show 2*cap/(d ℓ*floor) = K/d ℓ by dsimp [K]; rw [div_div,mul_comm (d ℓ) floor]] at HH
  change |ordinaryClockError q γ ℓ (d ℓ) t m| ≤
      (coeff / d ℓ) * (∑ j ∈ Finset.range r, (ordinaryTurnError q γ floor ℓ j m).toReal) +
        coeff * (e / floor * t + (K / d ℓ) *
          ((∑ j ∈ Finset.range r, (ordinaryTurnWindowFailure floor e ℓ j m).toReal) + 1)) at HH
  have hratio : (N ℓ : ℝ) / d ℓ ≤ C := (div_le_iff₀ hdpos).mpr hN.2
  have h1 : (coeff / d ℓ) * (∑ j ∈ Finset.range r, (ordinaryTurnError q γ floor ℓ j m).toReal) ≤
      e * coeff * C := calc
    _ ≤ (coeff / d ℓ) * (e * N ℓ) := mul_le_mul_of_nonneg_left H1 (by positivity)
    _ = e * coeff * ((N ℓ : ℝ)/d ℓ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio (by positivity)
  have h2 : (K / d ℓ) * ((∑ j ∈ Finset.range r, (ordinaryTurnWindowFailure floor e ℓ j m).toReal) + 1) ≤
      e*K*C + K/d ℓ := calc
    _ ≤ (K / d ℓ) * (e * N ℓ + 1) := mul_le_mul_of_nonneg_left (add_le_add H2 le_rfl) (by positivity)
    _ = e*K*((N ℓ : ℝ)/d ℓ) + K/d ℓ := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hratio (by positivity)) le_rfl
  have h3 : e / floor * t ≤ e / floor * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h3 h2) hpos.le
  have h5 : coeff * (K / d ℓ) ≤ ε/2 := by rwa [← mul_div_assoc]
  have htot := HH.trans (add_le_add h1 h4)
  have heq : e*coeff*C + coeff * (e/floor*T + (e*K*C + K/d ℓ)) =
      e * (coeff * (C + K*C + T/floor) + 1) + coeff*(K/d ℓ) - e := by ring
  rw [heq,heSum] at htot
  linarith

/-- A deterministic layer budget proportional to the height scaling
suffices for the ordinary compact-live clock estimate. -/
theorem tendsto_ordinary_reciprocalClock_on_band_of_scale
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {floor cap T : ℝ} (hf : 0 < floor) (hc : 0 < cap) (hT : 0 ≤ T)
    (d : ℕ → ℝ) (hd : Tendsto d atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun ℓ => boltzmannLaw q ℓ {m |
      (∀ i ≤ ⌊(ℓ : ℝ)*d ℓ*T⌋₊, floor ≤ (layerAlgorithm.perimLargest m i : ℝ) / ℓ ∧
        (layerAlgorithm.perimLargest m i : ℝ) / ℓ ≤ cap) ∧
      ∃ t ∈ Icc (0:ℝ) T, ε ≤ |ordinaryClockError q γ ℓ (d ℓ) t m|})
      atTop (𝓝 0) := by
  have haq : 0 < aq q γ := by unfold aq; positivity
  let C := (aq q γ * T) / floor + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let N (ℓ : ℕ) := ⌈C * d ℓ⌉₊
  have hd1 := hd.eventually_ge_atTop (1 : ℝ)
  refine tendsto_ordinary_reciprocalClock_on_band hq hθ hf hc hT (show 0 < C+1 by positivity)
    d hd N ?_ ?_ hε
  · filter_upwards [hd1] with ℓ hl
    have hCd : 0 < C * d ℓ := mul_pos hC (zero_lt_one.trans_le hl)
    have hle : C * d ℓ ≤ (N ℓ : ℝ) := Nat.le_ceil _
    have hlt : (N ℓ : ℝ) < C * d ℓ + 1 := Nat.ceil_lt_add_one hCd.le
    refine ⟨by exact_mod_cast hCd.trans_le hle, ?_⟩
    nlinarith
  · filter_upwards [hd1] with ℓ hl
    have hdl : 0 < d ℓ := zero_lt_one.trans_le hl
    refine (Nat.floor_le (by positivity)).trans ?_
    have hle : C * d ℓ ≤ (N ℓ : ℝ) := Nat.le_ceil _
    have HH : T * d ℓ ≤ floor * ((1 / aq q γ) * N ℓ) := by
      have hA : T * d ℓ ≤ floor * ((1 / aq q γ) * (C * d ℓ)) := by
        dsimp only [C]
        field_simp
        nlinarith
      exact hA.trans (by gcongr)
    calc
      (ℓ : ℝ) * d ℓ * T = ℓ * (T * d ℓ) := by ring
      _ ≤ ℓ * (floor * ((1 / aq q γ) * N ℓ)) := mul_le_mul_of_nonneg_left HH (by positivity)
      _ = _ := by ring

end GrowthFragmentationMartingales.T68
