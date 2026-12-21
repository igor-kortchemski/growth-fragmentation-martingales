/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.ContinuationCodes
public import GrowthFragmentationMartingales.Proofs.T68R.CutoffSequence
public import PlanarMapsGrowthFragmentations.Paths.LawMapping

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open T68 T68W

/-- The restarted map uses the same integer cutoff as the ambient
map when its own cutoff fraction is divided by its relative size. -/
theorem perimeterCutoff_inherited {b : ℝ} {p ℓ : ℕ} (hp : 0 < p) (hℓ : 0 < ℓ) :
    perimeterCutoff (b / ((p : ℝ) / ℓ)) p = perimeterCutoff b ℓ := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hℓ' : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
  unfold perimeterCutoff
  congr 1
  field_simp

/-- A coupled finite row of daughter coordinates is rescaled from
the daughter's own clock and mass into the original map units. -/
theorem j1Tendsto_restart_family_parent_units
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E} (h : J1Tendsto f g) (hg : IsCadlag g)
    {p ℓ : ℕ → ℕ} {x θ : ℝ} (hx : 0 < x)
    (hsize : Tendsto (fun n => (p n : ℝ) / ℓ n) atTop (𝓝 x)) :
    J1Tendsto
      (fun n t => ((p n : ℝ) / ℓ n) • f n
        (Real.toNNReal (((ℓ n : ℝ) ^ (θ - 1)) / ((p n : ℝ) ^ (θ - 1))) * t))
      (fun t => x • g (Real.toNNReal (x ^ (1 - θ)) * t)) := by
  let scale (n : ℕ) := Real.toNNReal (((ℓ n : ℝ) ^ (θ - 1)) / ((p n : ℝ) ^ (θ - 1)))
  let s := Real.toNNReal (x ^ (1 - θ))
  have hs : 0 < s := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hx _)
  have he (n : ℕ) : scale n = Real.toNNReal (((p n : ℝ) / ℓ n) ^ (1 - θ)) := by
    have H₁ : 0 ≤ (p n : ℝ) := Nat.cast_nonneg _
    have H₂ : 0 ≤ (ℓ n : ℝ) := Nat.cast_nonneg _
    rw [Real.div_rpow H₁ H₂, show 1 - θ = -(θ - 1) by ring, Real.rpow_neg H₁, Real.rpow_neg H₂,
      inv_div_inv]
  have hsc : Tendsto scale atTop (𝓝 s) := by
    rw [show scale = (fun n => Real.toNNReal (((p n : ℝ) / ℓ n) ^ (1 - θ))) from funext he]
    exact continuous_real_toNNReal.continuousAt.tendsto.comp
      ((Real.continuousAt_rpow_const x (1 - θ) (Or.inl hx.ne')).tendsto.comp hsize)
  have hts := h.timeScale hs hsc
  have hgc := isCadlag_comp_monotone hg (continuous_const.mul continuous_id)
    (fun _ _ hst => mul_le_mul_of_nonneg_left hst s.2)
  exact hts.comp_continuous₂ hgc hsize (continuous_fst.smul continuous_snd)

/-- The selected common-layer slot is unique by address, so every
choice of that slot inherits the error bound from the good window. -/
theorem continuationSlot_mass_error {m : BMap} [Finite m.Dart]
    {t slot n cutoff : ℕ} {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    (hn : FirstSettled m (boundarySideHeight m d + 1) n)
    {a : List Bool} (ha : retainedSlotAddress layerAlgorithm m cutoff (t + 1) slot = some a)
    (i : Fin (layerAlgorithm.explore m n).holes.length)
    (hi : retainedSlotAddress layerAlgorithm m cutoff n i.val = some a)
    {s : ℝ} (hs : s ≤ (cutoff : ℝ) + 1)
    (hgap : (cutoff : ℝ) + s ≤ daughterHalfPerim m (t + 1) slot 0)
    (hwin : ¬ DaughterWindowBad m (t + 1) slot s) :
    |(((layerAlgorithm.explore m n).holes[i.val].length / 2 : ℕ) : ℝ) -
        daughterHalfPerim m (t + 1) slot 0| < s := by
  obtain ⟨j, hj, _, he⟩ := exists_continuationSlot_of_good_window hd hn ha hs hgap hwin
  obtain ⟨hi', hil⟩ := retainedSlotAddress_spec hi
  obtain ⟨hj', hjl⟩ := retainedSlotAddress_spec hj
  have heq : i = j := Fin.ext (congrArg (fun k : Fin (retainedAddresses layerAlgorithm m cutoff n).length => k.val)
    (retainedAddresses_index_unique layerAlgorithm m cutoff n ⟨i.val, hi'⟩ ⟨j.val, hj'⟩ a hil hjl))
  rwa [heq]

/-- The selected readout has the activation height of the actual
split, and each continuation perimeter inherits the partial-prefix
bound from its birth slot. -/
theorem SiblingContinuationReadout.split_height_and_mass_error
    {m : BMap} [Finite m.Dart] {t r cutoff : ℕ} {a : List Bool} {p slot : Bool → ℕ}
    (hread : SiblingContinuationReadout cutoff a m r p)
    {d : m.Dart} (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    (hslot : ∀ b, RetainedSplitSlot layerAlgorithm cutoff a b m (t + 1) (slot b)) :
    r = boundarySideHeight m d + 1 ∧
      ∀ (b : Bool) {s : ℝ}, s ≤ (cutoff : ℝ) + 1 →
        (cutoff : ℝ) + s ≤ daughterHalfPerim m (t + 1) (slot b) 0 →
        ¬ DaughterWindowBad m (t + 1) (slot b) s →
        |(p b : ℝ) - daughterHalfPerim m (t + 1) (slot b) 0| < s := by
  obtain ⟨n, j, hstop, _, hphys⟩ := hread
  obtain ⟨t', r', d', slot', J, _, hd', he, hn', _, hslot', hrows⟩ := hstop
  have ht : t = t' := Nat.succ.inj
    ((isHistoryStop_retainedSplitSlot layerAlgorithm cutoff a false).unique (hslot false) (hslot' false)).1
  subst t'
  have hD : d = d' := Option.some.inj (hd.symm.trans hd')
  subst d'
  obtain ⟨cy, hc, hdc⟩ := layerAlgorithm.mem_hole m _ _ hd
  have hr' : r' = boundarySideHeight m d := WithTop.coe_injective (he.symm.trans
    (exploredHeight_eq (layerAlgorithm_exploredPath m t _
      ((valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m t)).right_side cy hc d hdc))))
  have hr : r = r' + 1 := by
    obtain ⟨i, hi, _, hiheight⟩ := hphys false
    obtain ⟨hj, l, hl, hlheight⟩ := hrows false
    obtain ⟨hI, hI'⟩ := retainedSlotAddress_spec hi
    obtain ⟨hJ, hJ'⟩ := retainedSlotAddress_spec hj
    have H := retainedAddresses_index_unique layerAlgorithm m cutoff n ⟨i.val, hI⟩
      ⟨J false, hJ⟩ (a ++ [false]) hI' hJ'
    have hIJ : i.val = J false := congrArg Fin.val H
    have H' : (layerAlgorithm.explore m n).holes[i.val] = l := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem i.isLt, hIJ, hl]
    have hpos := hole_halfPerimeter_pos
      (frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m n))
      (List.getElem_mem i.isLt)
    have hne : (layerAlgorithm.explore m n).holes[i.val] ≠ [] := by
      intro hx
      rw [hx] at hpos
      simp only [List.length_nil, Nat.zero_div] at hpos
      exact Nat.lt_irrefl 0 hpos
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    exact WithTop.coe_injective ((hiheight x hx).symm.trans (hlheight x (H' ▸ hx)))
  refine ⟨hr.trans (congrArg (· + 1) hr'), fun b s hs hgap hwin => ?_⟩
  obtain ⟨i, hi, hip, _⟩ := hphys b
  rw [← hip]
  exact continuationSlot_mass_error hd (hr' ▸ hn') (hslot b).2 i hi hs hgap hwin

/-- The good-window bounds at matched births transfer convergence of
their birth perimeters to convergence of the selected continuation
perimeters. The window tolerances are measured in ambient units. -/
theorem tendsto_sibling_continuation_ratio_of_good_windows
    {m : ℕ → BMap} (hm : ∀ n, Finite (m n).Dart)
    {ell K t r : ℕ → ℕ} (hℓ : ∀ n, 0 < ell n) {a : List Bool}
    {d : ∀ n, (m n).Dart} {slot p : ℕ → Bool → ℕ}
    (hd : ∀ n, layerAlgorithm.next (m n) (layerAlgorithm.explore (m n) (t n)) = some (d n))
    (hslot : ∀ n b, RetainedSplitSlot layerAlgorithm (K n) a b (m n) (t n + 1) (slot n b))
    (hread : ∀ᶠ n in atTop, SiblingContinuationReadout (K n) a (m n) (r n) (p n))
    {s : ℕ → ℝ} (hs : Tendsto (fun n => s n / ell n) atTop (𝓝 0))
    (hgood : ∀ᶠ n in atTop, s n ≤ (K n : ℝ) + 1 ∧ ∀ b,
      (K n : ℝ) + s n ≤ daughterHalfPerim (m n) (t n + 1) (slot n b) 0 ∧
        ¬ DaughterWindowBad (m n) (t n + 1) (slot n b) (s n))
    {x : Bool → ℝ}
    (hbirth : ∀ b, Tendsto (fun n => (daughterHalfPerim (m n) (t n + 1) (slot n b) 0 : ℝ) / ell n)
      atTop (𝓝 (x b))) :
    (∀ᶠ n in atTop, r n = boundarySideHeight (m n) (d n) + 1) ∧
      ∀ b, Tendsto (fun n => (p n b : ℝ) / ell n) atTop (𝓝 (x b)) := by
  have H := hread.mono fun n hn => by
    let : Finite (m n).Dart := hm n
    exact hn.split_height_and_mass_error (hd n) (hslot n)
  refine ⟨H.mono fun _ hn => hn.1, fun b => ?_⟩
  let birth (n : ℕ) := (daughterHalfPerim (m n) (t n + 1) (slot n b) 0 : ℝ) / ell n
  let z (n : ℕ) := (p n b : ℝ) / ell n
  have he : Tendsto (fun n => z n - birth n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [H, hgood, hs.eventually_lt_const hε] with n hn hg hsmall
    have H' := hn.2 b hg.1 (hg.2 b).1 (hg.2 b).2
    change dist ((p n b : ℝ) / ell n -
      (daughterHalfPerim (m n) (t n + 1) (slot n b) 0 : ℝ) / ell n) 0 < ε
    rw [Real.dist_eq, sub_zero, ← sub_div, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (ell n : ℝ) from Nat.cast_nonneg _)]
    exact ((div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr (hℓ n))).mpr H').trans hsmall
  have HH := he.add (hbirth b)
  rw [zero_add] at HH
  exact HH.congr fun n => sub_add_cancel (z n) (birth n)

/-- Fixed good-window tolerances can be sent to zero after taking
an eventual bound. This formulation allows the matched split and its
slots to be available only eventually on the coupled sequence. -/
theorem tendsto_sibling_continuation_ratio_of_eventually_good_windows
    {m : ℕ → BMap} (hm : ∀ n, Finite (m n).Dart)
    {ell K t r : ℕ → ℕ} (hℓ : ∀ n, 0 < ell n) {a : List Bool}
    {d : ∀ n, (m n).Dart} {slot p : ℕ → Bool → ℕ}
    (hmatch : ∀ᶠ n in atTop,
      layerAlgorithm.next (m n) (layerAlgorithm.explore (m n) (t n)) = some (d n) ∧
      (∀ b, RetainedSplitSlot layerAlgorithm (K n) a b (m n) (t n + 1) (slot n b)) ∧
      SiblingContinuationReadout (K n) a (m n) (r n) (p n))
    (hgood : ∀ ε > (0 : ℝ), ∃ δ ∈ Ioo (0 : ℝ) ε, ∀ᶠ n in atTop,
      δ * ell n ≤ (K n : ℝ) + 1 ∧ ∀ b,
      (K n : ℝ) + δ * ell n ≤ daughterHalfPerim (m n) (t n + 1) (slot n b) 0 ∧
        ¬ DaughterWindowBad (m n) (t n + 1) (slot n b) (δ * ell n))
    {x : Bool → ℝ}
    (hbirth : ∀ b, Tendsto (fun n => (daughterHalfPerim (m n) (t n + 1) (slot n b) 0 : ℝ) / ell n)
      atTop (𝓝 (x b))) :
    (∀ᶠ n in atTop, r n = boundarySideHeight (m n) (d n) + 1) ∧
      ∀ b, Tendsto (fun n => (p n b : ℝ) / ell n) atTop (𝓝 (x b)) := by
  have H := hmatch.mono fun n hn => by
    let : Finite (m n).Dart := hm n
    exact hn.2.2.split_height_and_mass_error hn.1 hn.2.1
  refine ⟨H.mono fun _ hn => hn.1, fun b => ?_⟩
  let birth (n : ℕ) := (daughterHalfPerim (m n) (t n + 1) (slot n b) 0 : ℝ) / ell n
  let z (n : ℕ) := (p n b : ℝ) / ell n
  have he : Tendsto (fun n => z n - birth n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hlim⟩ := hgood ε hε
    filter_upwards [H, hlim] with n hn hg
    have H' := hn.2 b hg.1 (hg.2 b).1 (hg.2 b).2
    have hp : (0 : ℝ) < ell n := Nat.cast_pos.mpr (hℓ n)
    change dist ((p n b : ℝ) / ell n -
      (daughterHalfPerim (m n) (t n + 1) (slot n b) 0 : ℝ) / ell n) 0 < ε
    rw [Real.dist_eq, sub_zero, ← sub_div, abs_div, abs_of_nonneg hp.le, div_lt_iff₀ hp]
    exact H'.trans (mul_lt_mul_of_pos_right hδ.2 hp)
  have HH := he.add (hbirth b)
  rw [zero_add] at HH
  exact HH.congr fun n => sub_add_cancel (z n) (birth n)

/-- The selected perimeter diverges and both peeling thresholds in its
own units approach the inherited cutoff fraction. This holds for
every sequence of continuation perimeters with the indicated size limit. -/
theorem tendsto_inherited_cutoff_at_continuation_perimeters
    {ell p K : ℕ → ℕ} (hℓ : Tendsto ell atTop atTop)
    {b x : ℝ} (hx : 0 < x)
    (hp : Tendsto (fun n => (p n : ℝ) / ell n) atTop (𝓝 x))
    (hK : Tendsto (fun n => (K n : ℝ) / ell n) atTop (𝓝 b)) :
    Tendsto p atTop atTop ∧
      Tendsto (fun n => (K n : ℝ) / p n) atTop (𝓝 (b / x)) ∧
      Tendsto (fun n => ((K n : ℝ) + 1) / p n) atTop (𝓝 (b / x)) := by
  have hdiv : Tendsto p atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    have H := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hℓ).const_mul_atTop (half_pos hx)
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [H.eventually_ge_atTop M, hp.eventually_const_lt (half_lt_self hx),
      hℓ.eventually_gt_atTop 0] with n hM hpn hn
    exact hM.trans ((lt_div_iff₀ (Nat.cast_pos.mpr hn)).mp hpn).le
  have hvalue : Tendsto (fun n => (K n : ℝ) / p n) atTop (𝓝 (b / x)) := by
    apply (hK.div hp hx.ne').congr'
    filter_upwards [hℓ.eventually_gt_atTop 0, hdiv.eventually_gt_atTop 0] with n hn hpn
    have hne : (ell n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hne' : (p n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpn.ne'
    change ((K n : ℝ) / ell n) / ((p n : ℝ) / ell n) = (K n : ℝ) / p n
    field_simp
  have hinv := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hdiv
  refine ⟨hdiv, hvalue, ?_⟩
  simpa only [add_div, add_zero, Function.comp_def] using hvalue.add hinv

end GrowthFragmentationMartingales.T68R
