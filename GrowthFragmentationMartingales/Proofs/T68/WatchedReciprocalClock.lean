/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.LayerIntegral
public import GrowthFragmentationMartingales.Proofs.T68.MeshDefect
public import Mathlib.MeasureTheory.Function.Floor

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68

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

/-- The layer height minus its calibrated reciprocal-perimeter integral
for the actual watch, measured on the peeling time mesh. -/
@[expose] noncomputable def watchClockError (q : ℕ → NNReal) (γ : ℝ)
    (ℓ : ℕ) (d t : ℝ) (u : BMap) (pick : List (List u.Dart) → Option (List u.Dart)) : ℝ :=
  let a := (ℓ : ℝ)*d
  let P (i : ℕ) := (layerAlgorithm.distHalfPerim u pick i : ℝ)
  let r := layerWatchHeight u pick ⌊a*t⌋₊
  (r : ℝ) / d - (aq q γ / 2) * (∫ s in (0:ℝ)..t, 1 / (P ⌊a*s⌋₊ / ℓ))

private theorem watchMeshDefect_components {q : ℕ → NNReal} {γ floor η : ℝ} {ℓ j : ℕ}
    (m : BMap) (pick : List (List m.Dart) → Option (List m.Dart))
    (hf : floor * ℓ ≤ layerAlgorithm.distHalfPerim m pick (layerWatchStart m pick j)) :
    let k := layerWatchStart m pick j
    let P (i : ℕ) : ℝ := layerAlgorithm.distHalfPerim m pick i
    let n := layerTurnDuration m pick j k
    let g := ∀ i ≤ n, |P (k+i) / P k - 1| ≤ η
    |(n : ℝ) / P k - 2 / aq q γ| ≤ (watchMeshDefect q γ floor η ℓ j m pick).toReal ∧
    (¬ g → 1 ≤ (watchMeshDefect q γ floor η ℓ j m pick).toReal) := by
  dsimp only [watchMeshDefect]
  rw [ite_eq_left hf]
  rw [ENNReal.toReal_max]
  · refine ⟨?_,fun h => ?_⟩
    · rw [edist_dist,Real.dist_eq,ENNReal.toReal_ofReal (abs_nonneg _)]
      exact le_max_left _ _
    · have h' := not_forall.mp h
      obtain ⟨i,hi⟩ := h'
      have hi' := not_imp.mp hi
      rw [ite_eq_left ⟨i,hi'.1,lt_of_not_ge hi'.2⟩,ENNReal.toReal_one]
      exact le_max_right _ _
  · exact edist_ne_top _ _
  · split <;> simp

private theorem watchMeshDefect_ne_top {q : ℕ → NNReal} {γ floor η : ℝ} {ℓ j : ℕ}
    (m : BMap) (pick : List (List m.Dart) → Option (List m.Dart)) :
    watchMeshDefect q γ floor η ℓ j m pick ≠ ⊤ := by
  dsimp only [watchMeshDefect]
  split
  · exact ne_top_of_lt (max_lt (edist_lt_top _ _) (by split <;> simp))
  · simp

private theorem sum_watchMeshDefect_toReal_le {N n : ℕ} (hN : 0 < N) (f : ℕ → ℝ≥0∞)
    (hf : ∀ j, f j ≠ ⊤) {e : ℝ} (he : 0 ≤ e)
    (h : ¬ ENNReal.ofReal e ≤ (∑ j ∈ Finset.range n, f j) / (N : ℝ≥0∞)) :
    (∑ j ∈ Finset.range n, (f j).toReal) ≤ e * N := by
  have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_of_lt (lt_of_not_ge h))
  rw [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_ofReal he,
    ENNReal.toReal_sum (fun j _ => hf j)] at H
  exact (div_le_iff₀ (by exact_mod_cast hN)).mp H

/-- On a compact positive perimeter band, one bound on all partial
sums of mesh defects suffices to control the watched clock error. -/
theorem watchClockError_le_of_budget {q : ℕ → NNReal} {γ : ℝ} {ℓ N : ℕ} (hℓ : 0 < ℓ) (hN : 0 < N)
    {d floor cap η t e : ℝ} (hd : 0 < d) (hf : 0 < floor) (hη : 0 ≤ η) (ht : 0 ≤ t)
    (he : 0 ≤ e) (heu : e ≤ 1 / aq q γ)
    (m : BMap) (hm : HasFiniteApproximants m)
    (pick : List (List m.Dart) → Option (List m.Dart)) (hpick : ∀ l c, pick l = some c → c ∈ l)
    (hbudget : (⌊(ℓ : ℝ)*d*t⌋₊ : ℝ) < (floor*ℓ) * (N / aq q γ)) :
    (∀ i ≤ ⌊(ℓ : ℝ)*d*t⌋₊, floor ≤ (layerAlgorithm.distHalfPerim m pick i : ℝ) / ℓ ∧
        (layerAlgorithm.distHalfPerim m pick i : ℝ) / ℓ ≤ cap) →
    (∀ n ≤ N, ¬ ENNReal.ofReal e ≤
      (∑ j ∈ Finset.range n, watchMeshDefect q γ floor η ℓ j m pick) / (N : ℝ≥0∞)) →
    |watchClockError q γ ℓ d t m pick| ≤ (aq q γ / 2) *
      (e*N / d + η/floor*t + 3*cap / (d*floor) * (e*N + 1)) := by
  intro hband hdefect
  let a := (ℓ : ℝ)*d
  let k := ⌊a*t⌋₊
  let r := layerWatchHeight m pick k
  let M := layerWatchStart m pick
  let P (i : ℕ) : ℝ := layerAlgorithm.distHalfPerim m pick i
  let L (i : ℕ) : ℝ := layerTurnDuration m pick i (M i)
  let E (i : ℕ) := (watchMeshDefect q γ floor η ℓ i m pick).toReal
  let good (j : ℕ) := ∀ i ≤ layerTurnDuration m pick j (M j),
    |P (M j+i) / P (M j) - 1| ≤ η
  let coeff := aq q γ / 2
  have haq : 0 < aq q γ := by unfold aq; positivity
  have hc : 0 < coeff := by dsimp [coeff]; positivity
  have hℓ' : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  change ∀ i ≤ k, floor ≤ P i / ℓ ∧ P i / ℓ ≤ cap at hband
  have hk : (layerAlgorithm.distSeq m pick k).2 ≠ none := by
    intro hn
    have H := hf.trans_le (hband k le_rfl).1
    unfold P EdgePeelingAlgorithm.distHalfPerim at H
    change 0 < ((Option.map List.length (layerAlgorithm.distSeq m pick k).2).getD 0 / 2 : ℕ) / (ℓ : ℝ) at H
    simp [hn] at H
  have hM : M r ≤ k := (layerWatchHeight_live hm pick hpick hk).1
  have hMj (j : ℕ) (hj : j ≤ r) : M j ≤ k :=
    ((layerWatchStart_monotone m pick) hj).trans hM
  have hfloor (j : ℕ) (hj : j ≤ r) : floor * ℓ ≤ P (M j) :=
    (le_div_iff₀ hℓ').mp (hband _ (hMj j hj)).1
  have hcap (j : ℕ) (hj : j ≤ r) : P (M j) ≤ cap * ℓ :=
    (div_le_iff₀ hℓ').mp (hband _ (hMj j hj)).2
  have hdef (n : ℕ) (hn : n ≤ N) : (∑ i ∈ Finset.range n, E i) ≤ e*N :=
    sum_watchMeshDefect_toReal_le hN (fun j => watchMeshDefect q γ floor η ℓ j m pick)
      (fun j => watchMeshDefect_ne_top m pick) he (hdefect n hn)
  have hcomponents (j : ℕ) (hj : j ≤ r) :
      |L j / P (M j) - 2 / aq q γ| ≤ E j ∧ (¬ good j → 1 ≤ E j) :=
    watchMeshDefect_components m pick (hfloor j hj)
  have hr : r < N := by
    by_contra! hnr
    have hsum : (∑ j ∈ Finset.range N, L j) = (M N : ℝ) := by
      dsimp only [L,M]
      exact_mod_cast (layerWatchStart_eq_sum m pick N).symm
    have hlow :
        floor*ℓ * (N * (2 / aq q γ) - ∑ j ∈ Finset.range N, E j) ≤ ∑ j ∈ Finset.range N, L j := by
      have hN' : (N : ℝ) * (2 / aq q γ) = ∑ _j ∈ Finset.range N, 2 / aq q γ := by
        simp [nsmul_eq_mul]
      rw [hN',← Finset.sum_sub_distrib,Finset.mul_sum]
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hle := (Finset.mem_range.mp hj).le.trans hnr
      have hpos : 0 < P (M j) := (mul_pos hf hℓ').trans_le (hfloor j hle)
      have hE := (abs_le.mp (hcomponents j hle).1).1
      have hi : 0 ≤ L j / P (M j) := by unfold L; positivity
      have htmp : 2 / aq q γ - E j ≤ L j / P (M j) := by linarith
      calc
        _ ≤ floor*ℓ * (L j / P (M j)) := mul_le_mul_of_nonneg_left htmp (by positivity)
        _ ≤ P (M j) * (L j / P (M j)) := mul_le_mul_of_nonneg_right (hfloor j hle) hi
        _ = L j := by field_simp
    have hlarge : (N : ℝ) / aq q γ ≤ N * (2 / aq q γ) - ∑ j ∈ Finset.range N, E j := by
      have hh := mul_le_mul_of_nonneg_right heu (show 0 ≤ (N : ℝ) by positivity)
      linarith [hdef N le_rfl, show (1 / aq q γ) * N = (N : ℝ) / aq q γ by ring,
        show (N : ℝ) * (2 / aq q γ) = 2 * (N / aq q γ) by ring]
    have := (mul_le_mul_of_nonneg_left hlarge (by positivity : 0 ≤ floor*ℓ)).trans hlow
    rw [hsum] at this
    exact hbudget.not_ge (this.trans (by exact_mod_cast hMj N hnr))
  have hwin (j : ℕ) (_ : j < r) (hg : good j) (i : ℕ) (hi : M j ≤ i) (hi' : i ≤ M (j+1)) :
      |P i / P (M j) - 1| ≤ η := by
    change i ≤ M j + layerTurnDuration m pick j (M j) at hi'
    have h := hg (i-M j) (by omega)
    rw [show M j + (i-M j) = i by omega] at h
    exact h
  have H := layerWatch_reciprocal_error_le hm pick hpick hℓ' hd hc hf hη ht good
    (fun i hi => (hband i hi).1) hwin
    (intervalIntegrable_floor_reciprocal (layerAlgorithm.distHalfPerim m pick) _ _ _ hℓ'.le)
  have hlen (j : ℕ) (hj : j ≤ r) : L j / (a * floor) ≤ 3*cap / (d*floor) := by
    have hn := layerTurnDuration_le_twice_distHalfPerim_add_one hm pick hpick j
    change layerTurnDuration m pick j (M j) ≤ 2 * layerAlgorithm.distHalfPerim m pick (M j) + 1 at hn
    have hpos : 0 < P (M j) := (mul_pos hf hℓ').trans_le (hfloor j hj)
    have h1 : (1 : ℝ) ≤ P (M j) := by
      dsimp only [P] at hpos ⊢
      have hh : 0 < layerAlgorithm.distHalfPerim m pick (M j) := by exact_mod_cast hpos
      exact_mod_cast (Nat.one_le_of_lt hh)
    have hh : L j ≤ 3 * P (M j) := by
      have H' : L j ≤ 2 * P (M j) + 1 := by
        dsimp only [L,P]
        exact_mod_cast hn
      linarith
    have Hb := hh.trans (mul_le_mul_of_nonneg_left (hcap j hj) (by norm_num : (0 : ℝ) ≤ 3))
    refine (div_le_div_of_nonneg_right Hb (by positivity : 0 ≤ a*floor)).trans_eq ?_
    dsimp only [a]
    field_simp
  have hnon : 0 ≤ 3*cap / (d*floor) := by
    have := (hband 0 (Nat.zero_le k)).2
    have : 0 ≤ cap := (by positivity : 0 ≤ P 0 / ℓ).trans this
    positivity
  have hs : (∑ j ∈ (Finset.range r).filter (fun j => ¬ good j), L j / (a * floor)) ≤
      (3*cap / (d*floor)) * (e*N) := calc
    _ ≤ ∑ j ∈ (Finset.range r).filter (fun j => ¬ good j), (3*cap / (d*floor)) * E j := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact (hlen j hj'.le).trans (le_mul_of_one_le_right hnon
        ((hcomponents j hj'.le).2 (Finset.mem_filter.mp hj).2))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hnon
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => ?_)).trans
        (hdef r hr.le)
      exact ENNReal.toReal_nonneg
  have herr : (∑ j ∈ Finset.range r, |L j / P (M j) - 1 / coeff|) ≤ e*N := by
    rw [show 1 / coeff = 2 / aq q γ by dsimp [coeff]; ring]
    exact (Finset.sum_le_sum (fun j hj => (hcomponents j (Finset.mem_range.mp hj).le).1)).trans
      (hdef r hr.le)
  change |watchClockError q γ ℓ d t m pick| ≤
    (coeff/d) * (∑ j ∈ Finset.range r, |L j / P (M j) - 1 / coeff|) +
      coeff * (η/floor*t + (∑ j ∈ (Finset.range r).filter (fun j => ¬ good j),
        L j / (a * floor)) + L r / (a * floor)) at H
  rw [add_assoc (η/floor*t)] at H
  refine H.trans ?_
  have hD := mul_le_mul_of_nonneg_left herr (show 0 ≤ coeff / d by positivity)
  have hs' := add_le_add hs (hlen r le_rfl)
  have H' := add_le_add hD (mul_le_mul_of_nonneg_left (add_le_add_right hs' (η/floor*t)) hc.le)
  refine H'.trans_eq ?_
  ring

/-- A uniform averaged mesh-defect estimate gives a compact-band
reciprocal-clock approximation for the given watched law. -/
theorem tendsto_watchClockError_on_band
    {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω) (m : Ω → BMap)
    (pick : ∀ w, List (List (m w).Dart) → Option (List (m w).Dart))
    (hvalid : ∀ᶠ ℓ in atTop, ∀ᵐ w ∂μ ℓ,
      HasFiniteApproximants (m w) ∧ ∀ l c, pick w l = some c → c ∈ l)
    {q : ℕ → NNReal} {γ floor cap T : ℝ} (hf : 0 < floor) (hc : 0 < cap) (hT : 0 ≤ T)
    (d : ℕ → ℝ) (hd : Tendsto d atTop atTop)
    (hmesh : ∀ η : ℝ, 0 < η → ∀ N : ℕ → ℕ, ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ⊤ →
      Tendsto (fun ℓ => μ ℓ {w | ∃ n ≤ N ℓ,
        ε ≤ (∑ i ∈ Finset.range n, watchMeshDefect q γ floor η ℓ i (m w) (pick w)) /
          (N ℓ : ℝ≥0∞)}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun ℓ => μ ℓ {w |
      (∀ i ≤ ⌊(ℓ : ℝ)*d ℓ*T⌋₊,
        floor ≤ (layerAlgorithm.distHalfPerim (m w) (pick w) i : ℝ) / ℓ ∧
        (layerAlgorithm.distHalfPerim (m w) (pick w) i : ℝ) / ℓ ≤ cap) ∧
      ∃ t ∈ Icc (0:ℝ) T, ε ≤ |watchClockError q γ ℓ (d ℓ) t (m w) (pick w)|})
      atTop (𝓝 0) := by
  have haq : 0 < aq q γ := by unfold aq; positivity
  let C := (aq q γ * T) / floor + 1
  let K := 3 * cap / floor
  let b := aq q γ / 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  let N (ℓ : ℕ) := ⌈C * d ℓ⌉₊
  let D := b*((C+1)+T/floor+K*(C+1)) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  let e := min (1 / aq q γ) ((ε/2)/D)
  have he : 0 < e := lt_min (one_div_pos.mpr haq) (div_pos (half_pos hε) hD)
  have hεe : e * D ≤ ε/2 := (le_div_iff₀ hD).mp (min_le_right _ _)
  have hlim := hmesh e he N (ENNReal.ofReal e) (ENNReal.ofReal_pos.mpr he) ENNReal.ofReal_ne_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  have hdpos := hd.eventually_ge_atTop (1 + 2*(b*K)/ε)
  filter_upwards [hdpos,hvalid,eventually_gt_atTop (0 : ℕ)] with ℓ hl hvalid' hℓ
  have hd1 : 1 ≤ d ℓ := by linarith [show 0 ≤ 2*(b*K)/ε by positivity]
  have hdl : 0 < d ℓ := zero_lt_one.trans_le hd1
  have hNC : C * d ℓ ≤ (N ℓ : ℝ) := Nat.le_ceil _
  have hN : 0 < N ℓ := by exact_mod_cast (mul_pos hC hdl).trans_le hNC
  have hratio : (N ℓ : ℝ) / d ℓ ≤ C+1 := by
    have H := Nat.ceil_lt_add_one ((mul_pos hC hdl).le)
    change (N ℓ : ℝ) < C*d ℓ + 1 at H
    exact (div_le_iff₀ hdl).mpr (by linarith)
  have hres : b*K / d ℓ ≤ ε/2 := by
    apply (div_le_iff₀ hdl).mpr
    have H := (div_le_iff₀ hε).mp (show 2*(b*K)/ε ≤ d ℓ by linarith)
    nlinarith
  refine measure_mono_ae ?_
  filter_upwards [hvalid'] with w hw ⟨hband,t,ht,hbad⟩
  by_contra! hgood
  have hbudget : (⌊(ℓ : ℝ)*d ℓ*t⌋₊ : ℝ) < (floor*ℓ) * (N ℓ / aq q γ) := by
    refine (Nat.floor_le (mul_nonneg (by positivity) ht.1)).trans_lt ?_
    have hC' : T * d ℓ < floor * (C*d ℓ / aq q γ) := by
      dsimp only [C]
      field_simp
      nlinarith [mul_pos (mul_pos hf haq) hdl]
    have H := hC'.trans_le (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hNC haq.le) hf.le)
    have hℓ' : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
    calc
      (ℓ : ℝ)*d ℓ*t ≤ ℓ*(T*d ℓ) := by
        rw [mul_comm T,← mul_assoc]
        exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ < _ := by
        calc
          _ < (ℓ : ℝ) * (floor * ((N ℓ : ℝ) / aq q γ)) := mul_lt_mul_of_pos_left H hℓ'
          _ = _ := by ring
  have hband' : ∀ i ≤ ⌊(ℓ : ℝ)*d ℓ*t⌋₊,
        floor ≤ (layerAlgorithm.distHalfPerim (m w) (pick w) i : ℝ) / ℓ ∧
        (layerAlgorithm.distHalfPerim (m w) (pick w) i : ℝ) / ℓ ≤ cap :=
    fun i hi => hband i (hi.trans (Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 (by positivity))))
  have H := watchClockError_le_of_budget hℓ hN hdl hf he.le ht.1 he.le (min_le_left _ _)
    (m w) hw.1 (pick w) hw.2 hbudget hband' (fun n hn => (hgood n hn).not_ge)
  change _ ≤ b * (e * N ℓ / d ℓ + e/floor*t + 3*cap / (d ℓ*floor) * (e * N ℓ + 1)) at H
  have hE : e * (N ℓ : ℝ) / d ℓ ≤ e*(C+1) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hratio he.le
  have hW : 3*cap / (d ℓ*floor) * (e * N ℓ + 1) ≤ e*K*(C+1) + K/d ℓ := calc
    _ = e*K*((N ℓ : ℝ)/d ℓ) + K/d ℓ := by
      dsimp only [K]
      rw [div_div]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hratio (by positivity)) le_rfl
  have hT' : e/floor*t ≤ e/floor*T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
  have HH := H.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hE hT') hW) hb.le)
  have hEq : b * (e*(C+1) + e/floor*T + (e*K*(C+1) + K/d ℓ)) =
      e * D + b*K/d ℓ - e := by dsimp only [D]; ring
  rw [hEq] at HH
  linarith

/-- The pointed reciprocal clock is asymptotically correct on each
macroscopic band, uniformly over a deterministic time horizon. -/
theorem tendsto_pointed_reciprocalClock_on_band
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {floor cap T : ℝ} (hf : 0 < floor) (hc : 0 < cap) (hT : 0 ≤ T)
    (d : ℕ → ℝ) (hd : Tendsto d atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun ℓ => pointedBoltzmannLaw q ℓ {u |
      let pick := EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt
      (∀ i ≤ ⌊(ℓ : ℝ)*d ℓ*T⌋₊,
        floor ≤ (layerAlgorithm.distHalfPerim u.map pick i : ℝ) / ℓ ∧
        (layerAlgorithm.distHalfPerim u.map pick i : ℝ) / ℓ ≤ cap) ∧
      ∃ t ∈ Icc (0:ℝ) T, ε ≤ |watchClockError q γ ℓ (d ℓ) t u.map pick|})
      atTop (𝓝 0) := by
  apply tendsto_watchClockError_on_band (pointedBoltzmannLaw q) PMap.map
    (fun u => EdgePeelingAlgorithm.pickPointed u.map.toRootedMap u.pt) _ hf hc hT d hd _ hε
  · exact Eventually.of_forall fun ℓ => by
      filter_upwards [ae_pointedBoltzmann_finiteDart q ℓ] with u hu
      let : Finite u.map.Dart := hu
      exact ⟨finite_hasFiniteApproximants u.map, fun _ _ => List.mem_of_find?_eq_some⟩
  · exact fun _ hη N _ hε' hεt => tendsto_average_pointed_mesh_defect hq hθ hf hη N hε' hεt

/-- The infinite reciprocal clock is asymptotically correct on each
macroscopic band, uniformly over a deterministic time horizon. -/
theorem tendsto_infinite_reciprocalClock_on_band
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    (U : ℕ → Measure BMap) (hU : ∀ p ≥ 1, IsInfiniteBoltzmann q p (U p))
    {floor cap T : ℝ} (hf : 0 < floor) (hc : 0 < cap) (hT : 0 ≤ T)
    (d : ℕ → ℝ) (hd : Tendsto d atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun ℓ => U ℓ {u |
      let pick := EdgePeelingAlgorithm.pickInfinite u.toRootedMap
      (∀ i ≤ ⌊(ℓ : ℝ)*d ℓ*T⌋₊,
        floor ≤ (layerAlgorithm.distHalfPerim u pick i : ℝ) / ℓ ∧
        (layerAlgorithm.distHalfPerim u pick i : ℝ) / ℓ ≤ cap) ∧
      ∃ t ∈ Icc (0:ℝ) T, ε ≤ |watchClockError q γ ℓ (d ℓ) t u pick|})
      atTop (𝓝 0) := by
  apply tendsto_watchClockError_on_band U id (fun u => EdgePeelingAlgorithm.pickInfinite u.toRootedMap)
    _ hf hc hT d hd _ hε
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with ℓ hℓ
    filter_upwards [ae_infiniteLayerSupport hq hℓ (hU ℓ hℓ)] with u hu
    exact ⟨hu.1,fun _ _ => List.mem_of_find?_eq_some⟩
  · exact fun _ hη N _ hε' hεt => tendsto_average_infinite_mesh_defect hq hθ U hU hf hη N hε' hεt

end GrowthFragmentationMartingales.T68
