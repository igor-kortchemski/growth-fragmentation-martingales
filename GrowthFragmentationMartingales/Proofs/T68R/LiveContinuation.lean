/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.MatchedRestartHistories

public section

open Set MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Classical NNReal ENNReal

namespace GrowthFragmentationMartingales.T68R

open T68 T68W

private theorem leftFace_pow {m : BMap} (d : m.Dart) (n : ℕ) :
    m.leftFace ((m.face ^ n) d) = m.leftFace d :=
  Quotient.sound (Equiv.Perm.sameCycle_pow_right.mpr (.refl _ _)).symm

private theorem daughter_countP_lt {m : BMap} (hm : HasFiniteApproximants m)
    {n : ℕ} {d : m.Dart} (hd : layerAlgorithm.next m (layerAlgorithm.explore m n) = some d)
    {c b : List m.Dart} (hdc : d ∈ c)
    (hb : b ∈ peelHole (layerAlgorithm.explore m n).faces d (after d c)) :
    let low : m.Dart → Bool := fun a => decide (boundarySideHeight m a = boundarySideHeight m d)
    b.countP low < c.countP low := by
  dsimp only
  let low : m.Dart → Bool := fun a => decide (boundarySideHeight m a = boundarySideHeight m d)
  let e := layerAlgorithm.explore m n
  let l := after d c
  have hp := List.Perm.countP_eq low
    (show (d :: l).Perm c by rw [cons_after hdc]; exact List.rotate_perm _ _)
  have hc' : c.countP low = l.countP low + 1 := by
    simpa [low, List.countP_cons] using hp.symm
  change b.countP low < c.countP low
  suffices h : b.countP low ≤ l.countP low by omega
  change b ∈ peelHole e.faces d l at hb
  unfold peelHole at hb
  split at hb
  · have H := (List.mem_filter.mp hb).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at H
    rcases H with rfl | rfl
    · exact (List.takeWhile_sublist _).countP_le
    · exact ((List.drop_sublist _ _).trans (List.dropWhile_sublist _)).countP_le
  · rename_i hnew
    rw [List.mem_singleton] at hb
    let a := (List.range (Function.minimalPeriod m.face d - 1)).map
      (fun i => m.edge ((m.face ^ (Function.minimalPeriod m.face d - 1 - i)) d))
    change b = a ++ l at hb
    have hz : a.countP low = 0 := by
      apply List.countP_eq_zero.mpr
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      have hh := faceHeight_discovery (explore_reachable layerAlgorithm m n) hnew
        (layerAlgorithm_next_min_height_of_approximants m hm n hd)
      change ¬ decide (faceHeight m.toRootedMap
        (m.leftFace (m.edge (m.edge ((m.face ^ _) d)))) = boundarySideHeight m d) = true
      rw [m.edge_edge,leftFace_pow,hh]
      simp [boundarySideHeight]
    rw [hb,List.countP_append,hz,zero_add]

/-- Count elapsed own peels plus the remaining sides of a live prefix. -/
private theorem daughterPeels_add_lowSides_le_initial {m : BMap} (hm : HasFiniteApproximants m)
    {t slot k : ℕ} {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    (hprev : ∀ i < k, ∃ c a, daughterAt layerAlgorithm m (t+1) slot i = some c ∧ a ∈ c ∧
      exploredHeight (layerAlgorithm.explore m (t+1+i)) (m.edge a) ≤ (boundarySideHeight m d : WithTop ℕ))
    {b c : List m.Dart} (hb : daughterAt layerAlgorithm m (t+1) slot 0 = some b)
    (hc : daughterAt layerAlgorithm m (t+1) slot k = some c) :
    daughterPeels m (t+1) slot k + c.countP (fun a => decide (boundarySideHeight m a = boundarySideHeight m d)) ≤
      b.countP (fun a => decide (boundarySideHeight m a = boundarySideHeight m d)) := by
  let A := layerAlgorithm
  let r := boundarySideHeight m d
  let low : m.Dart → Bool := fun a => decide (boundarySideHeight m a = r)
  let D := daughterAt A m (t+1) slot
  let E (i : ℕ) := A.explore m (t+1+i)
  let P := daughterPeels m (t+1) slot
  have he (i : ℕ) {c : List m.Dart} (hc : D i = some c) {a : m.Dart} (ha : a ∈ c) :
      exploredHeight (E i) (m.edge a) = (boundarySideHeight m a : WithTop ℕ) := by
    let F := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m (t+1+i))
    exact exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m hm (t+1+i) _
      (F.right_side c (daughterAt_mem A m (t+1) slot i hc) a ha))
  have hlo : LayerSettled r (E 0) := by
    intro c hc a ha
    have H := (peel_daughter_height_band hm hd hc a ha).1
    let F := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m (t+1))
    rw [exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m hm (t+1) _
      (F.right_side c hc a ha))]
    exact WithTop.coe_le_coe.mpr H
  have H (i : ℕ) (hi : i ≤ k) (v : List m.Dart) (hv : D i = some v) :
      P i + v.countP low ≤ b.countP low := by
    induction i generalizing v with
    | zero =>
      have he := Option.some.inj (hv.symm.trans hb)
      subst v
      change 0 + b.countP low ≤ b.countP low
      simp
    | succ i ih =>
      obtain ⟨w,a,hw,ha,hl⟩ := hprev i (by omega)
      have hi' := ih (by omega) w hw
      have hwl := daughterAt_mem A m (t+1) slot i hw
      rw [he i hw ha] at hl
      have hl' : boundarySideHeight m a ≤ r := WithTop.coe_le_coe.mp hl
      have hv' := hv
      change daughterAt A m (t+1) slot (i+1) = some v at hv'
      simp only [daughterAt, show daughterAt A m (t+1) slot i = some w from hw, Option.bind_some] at hv'
      cases hn : A.next m (E i) with
      | none =>
        have hnone : ¬ ∃ b d, D i = some b ∧ A.next m (E i) = some d ∧ d ∈ b := by simp [hn]
        simp only [show A.next m (A.explore m (t+1+i)) = none from hn] at hv'
        have hvw := Option.some.inj hv'
        subst v
        change (P i + (if _ then 1 else 0)) + w.countP low ≤ b.countP low
        rw [ite_eq_right hnone, Nat.add_zero]
        exact hi'
      | some z =>
        have hn' : A.next m (A.explore m (t+1+i)) = some z := hn
        simp only [hn'] at hv'
        by_cases hzw : z ∈ w
        · rw [ite_eq_left hzw] at hv'
          obtain ⟨s,hs,hzs⟩ := A.mem_hole m _ z hn
          have hg := layerSettled_mono_time hm (show t+1+0 ≤ t+1+i by omega) hlo s hs z hzs
          let F := valid_of_edgeReachable (perimeter_pos m) (explore_reachable A m (t+1+i))
          rw [exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m hm (t+1+i) _
            (F.right_side s hs z hzs))] at hg
          have hz : boundarySideHeight m z = r := le_antisymm
            ((layerAlgorithm_next_min_height_of_approximants m hm _ hn' w hwl a ha).trans hl')
            (WithTop.coe_le_coe.mp hg)
          have hh := daughter_countP_lt hm hn' hzw (List.mem_of_find?_eq_some hv')
          simp only [hz] at hh
          change v.countP low < w.countP low at hh
          have hhit : ∃ b d, D i = some b ∧ A.next m (E i) = some d ∧ d ∈ b :=
            ⟨w,z,hw,hn,hzw⟩
          change (P i + (if _ then 1 else 0)) + v.countP low ≤ b.countP low
          rw [ite_eq_left hhit]
          omega
        · rw [ite_eq_right hzw, Option.some.injEq] at hv'
          subst v
          have hnone : ¬ ∃ b d, D i = some b ∧ A.next m (E i) = some d ∧ d ∈ b := by
            rintro ⟨b,d,hb,hd,hdb⟩
            exact hzw ((Option.some.inj (hn.symm.trans hd)).symm ▸
              ((Option.some.inj (hb.symm.trans hw)) ▸ hdb))
          change (P i + (if _ then 1 else 0)) + w.countP low ≤ b.countP low
          rw [ite_eq_right hnone, Nat.add_zero]
          exact hi'
  exact H k le_rfl c hc

/-- A daughter with positive perimeter throughout the first twice-birth-perimeter
own peels reaches a live uniform continuation. -/
theorem exists_daughterLayerStop_of_ownWindow_pos {m : BMap} [Finite m.Dart]
    {t slot : ℕ} {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    {b : List m.Dart} (hb : daughterAt layerAlgorithm m (t + 1) slot 0 = some b)
    (hwin : ∀ i ≤ 2 * daughterHalfPerim m (t + 1) slot 0, 0 < daughterPerim m (t + 1) slot i) :
    ∃ k j, DaughterLayerStop (t + 1) slot (boundarySideHeight m d) m k j := by
  let r := boundarySideHeight m d
  let E (i : ℕ) := layerAlgorithm.explore m (t + 1 + i)
  let D := daughterAt layerAlgorithm m (t + 1) slot
  let low : m.Dart → Bool := fun a => decide (boundarySideHeight m a = r)
  have he (i : ℕ) {c : List m.Dart} (hc : D i = some c) {a : m.Dart} (ha : a ∈ c) :
      exploredHeight (E i) (m.edge a) = (boundarySideHeight m a : WithTop ℕ) := by
    let V := valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m (t + 1 + i))
    exact exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m (finite_hasFiniteApproximants m)
      (t + 1 + i) _ (V.right_side c (daughterAt_mem _ _ _ _ _ hc) a ha))
  have hlo : LayerSettled r (E 0) := by
    intro c hc a ha
    have H := (peel_daughter_height_band (finite_hasFiniteApproximants m) hd hc a ha).1
    let V := valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m (t + 1))
    rw [exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m (finite_hasFiniteApproximants m) (t + 1)
      _ (V.right_side c hc a ha))]
    exact WithTop.coe_le_coe.mpr H
  let P (k : ℕ) := D k = none ∨ ∃ c, D k = some c ∧
    ∀ a ∈ c, (r : WithTop ℕ) < exploredHeight (E k) (m.edge a)
  have hex : ∃ k, P k := by
    obtain ⟨n, hn⟩ := exists_firstSettled m (finite_hasFiniteApproximants m) (r + 1)
    let k := n - (t + 1)
    have hnk : n ≤ t + 1 + k := by dsimp [k]; omega
    have hs := layerSettled_mono_time (finite_hasFiniteApproximants m) hnk hn.1
    refine ⟨k, ?_⟩
    cases hD : D k with
    | none => exact Or.inl hD
    | some c =>
      exact Or.inr ⟨c, hD, fun a ha =>
        (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self r)).trans_le
          (hs c (daughterAt_mem _ _ _ _ _ hD) a ha)⟩
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  have hprev (i : ℕ) (hi : i < k) : ∃ c a, D i = some c ∧ a ∈ c ∧
      exploredHeight (E i) (m.edge a) ≤ (r : WithTop ℕ) := by
    have hn := Nat.find_min hex hi
    cases hD : D i with
    | none => exact (hn (Or.inl hD)).elim
    | some c =>
      have hn' : ¬ ∀ a ∈ c, (r : WithTop ℕ) < exploredHeight (E i) (m.edge a) :=
        fun h => hn (Or.inr ⟨c, hD, h⟩)
      push Not at hn'
      obtain ⟨a, ha, hlo⟩ := hn'
      exact ⟨c, a, rfl, ha, hlo⟩
  have hDk : D k ≠ none := by
    intro hnone
    have hkpos : 0 < k := by
      by_contra! hle
      have hk0 := le_antisymm hle zero_le
      rw [hk0, show D 0 = some b from hb] at hnone
      contradiction
    let i := k - 1
    have hik : i < k := by dsimp [i]; omega
    have hik' : i + 1 = k := by dsimp [i]; omega
    obtain ⟨c, a, hc, ha, hlow⟩ := hprev i hik
    have hbase := daughterPeels_add_lowSides_le_initial (finite_hasFiniteApproximants m) hd
      (fun z hz => hprev z (hz.trans hik)) hb hc
    have hhi := layerSettled_mono_time (finite_hasFiniteApproximants m) (show t + 1 + 0 ≤ t + 1 + i by omega)
      hlo c (daughterAt_mem _ _ _ _ _ hc) a ha
    rw [he i hc ha] at hlow hhi
    have hr : boundarySideHeight m a = r :=
      WithTop.coe_injective (le_antisymm hlow hhi)
    have hcount : 0 < c.countP low := List.countP_pos_iff.mpr ⟨a, ha, decide_eq_true hr⟩
    have hstep : daughterPeels m (t + 1) slot k ≤ daughterPeels m (t + 1) slot i + 1 := by
      rw [← hik', daughterPeels]
      split <;> omega
    have heven := cutRootedMap_even_perimeter
      (frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m (t + 1 + 0)))
      (daughterAt_mem _ _ _ _ _ hb)
    rw [cutRootedMap_perimeter] at heven
    obtain ⟨z, hz⟩ := heven
    have hlen : b.countP low ≤ b.length := List.countP_le_length
    have hbudget : daughterPeels m (t + 1) slot k ≤ 2 * daughterHalfPerim m (t + 1) slot 0 := by
      rw [daughterHalfPerim, hb, Option.map_some, Option.getD_some]
      change daughterPeels m (t + 1) slot i + c.countP low ≤ b.countP low at hbase
      omega
    have hp := hwin _ hbudget
    rw [daughterPerim_eq_at_count (finite_hasFiniteApproximants m), daughterHalfPerim,
      show daughterAt layerAlgorithm m (t + 1) slot k = none from hnone] at hp
    simp at hp
  obtain ⟨c, hc, hstop⟩ := hk.resolve_left hDk
  obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem (daughterAt_mem _ _ _ _ _ hc)
  exact ⟨k, j, c, hc, by rw [List.getElem?_eq_getElem hj, hjc], hstop, hprev⟩

/-- The good own-peel window bounds both the size change and the
side births before a live uniform continuation. -/
theorem not_daughterSkippedBad_of_not_windowBad {m : BMap} [Finite m.Dart] {t slot : ℕ} {s : ℝ}
    (h : ¬ DaughterWindowBad m (t + 1) slot s) :
    ¬ DaughterSkippedBad m t slot s := by
  rintro ⟨d, k, j, hd, hs, hbad⟩
  let p := daughterHalfPerim m (t + 1) slot 0
  have H (i : ℕ) (hi : i ≤ k) := daughter_prefix_ownPeels_le hd hs hi
  rcases hbad with ⟨i, hi, hsize⟩ | ⟨i, hi, c, v, w, a, hc, ha, hac, hv, hw, hne, hsize⟩
  · apply h
    exact Or.inl ⟨_, H i hi, (daughterPerim_eq_at_count (finite_hasFiniteApproximants m) _ _ _).symm ▸ hsize⟩
  · have hstep : daughterPeels m (t + 1) slot (i + 1) = daughterPeels m (t + 1) slot i + 1 := by
      rw [daughterPeels, ite_eq_left ⟨c, a, hc, ha, hac⟩]
    have hlt : daughterPeels m (t + 1) slot i < 2 * p := by
      have hh := H (i + 1) (Nat.succ_le_of_lt hi)
      rw [hstep] at hh
      exact hh
    have H' := daughter_sideBirth_le_drop hc ha hac hv hw hne
    apply h
    refine Or.inr ⟨_, hlt, ?_⟩
    let l := daughterPeels m (t + 1) slot i
    change s ≤ (daughterPerim m (t + 1) slot l : ℝ) - daughterPerim m (t + 1) slot (l + 1)
    have he : (w.length / 2 : ℕ) + daughterPerim m (t + 1) slot (l + 1) ≤
        daughterPerim m (t + 1) slot l := H'
    have her : ((w.length / 2 : ℕ) : ℝ) + daughterPerim m (t + 1) slot (l + 1) ≤
        (daughterPerim m (t + 1) slot l : ℝ) := by exact_mod_cast he
    exact le_sub_iff_add_le.mpr (by linarith)

/-- Under a good own-peel window, a daughter with birth mass larger
than the error threshold has a live branch-local continuation. -/
theorem exists_daughterLayerStop_of_not_windowBad {m : BMap} [Finite m.Dart] {t slot : ℕ} {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    {b : List m.Dart} (hb : daughterAt layerAlgorithm m (t + 1) slot 0 = some b)
    {s : ℝ} (hwin : ¬ DaughterWindowBad m (t + 1) slot s)
    (hs : s ≤ daughterHalfPerim m (t + 1) slot 0) :
    ∃ k j, DaughterLayerStop (t + 1) slot (boundarySideHeight m d) m k j := by
  apply exists_daughterLayerStop_of_ownWindow_pos hd hb
  intro i hi
  by_contra! hle
  have hz : daughterPerim m (t + 1) slot i = 0 := Nat.eq_zero_of_le_zero hle
  apply hwin
  refine Or.inl ⟨i, hi, ?_⟩
  simpa only [hz, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (daughterHalfPerim m (t + 1) slot 0))] using hs

/-- At the first common settled layer, the siblings with good
own-peel windows have a seeded joint law for all their ambient
descendant observations. The condition includes the possibility
that either daughter would otherwise die during the incomplete layer. -/
theorem measurePreserving_seeded_siblings_of_good_windows
    {q : ℕ → NNReal} {c₀ γ θ : ℝ} (hq : IsWeightClass q c₀ γ θ)
    {m : BMap} [Finite m.Dart] {ℓ t n cutoff : ℕ} (hp : m.perimeter = 2 * ℓ)
    {d : m.Dart} (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    (hn : FirstSettled m (boundarySideHeight m d + 1) n)
    {a : List Bool} (slot : Bool → ℕ)
    (ha : ∀ b, RetainedSplitSlot layerAlgorithm cutoff a b m (t + 1) (slot b))
    {s : ℝ} (hs : s ≤ (cutoff : ℝ) + 1)
    (hgap : ∀ b, (cutoff : ℝ) + s ≤ daughterHalfPerim m (t + 1) (slot b) 0)
    (hgood : ∀ b, ¬ DaughterWindowBad m (t + 1) (slot b) s)
    (hmass : boltzmannLaw q ℓ {u | (layerAlgorithm.explore m n).Same
      (layerAlgorithm.explore u n)} ≠ 0)
    {V : Type*} [MeasurableSpace V] {σ : Measure V} [IsProbabilityMeasure σ]
    {X : ℕ → V → BMap} (hX : ∀ p > 0, MeasurePreserving (X p) σ (boltzmannLaw q p)) :
    ∃ i : Bool ↪ Fin (layerAlgorithm.explore m n).holes.length,
      (∀ b, retainedSlotAddress layerAlgorithm m cutoff n (i b).val = some (a ++ [b])) ∧
      let p (b : Bool) := (layerAlgorithm.explore m n).holes[(i b).val].length / 2
      MeasurePreserving (fun w : Bool → V => fun b =>
        ambientizeMarkedReadout (boundarySideHeight m d + 1)
          (finiteRetainedMarkedReadout ℓ cutoff (X (p b) (w b))))
        (Measure.pi (fun _ : Bool => σ))
        ((daughterConditionalLaw q ℓ m n).map
          (fun u b => finiteRetainedMarkedReadoutAt ℓ cutoff 0 0 (a ++ [b]) u)) := by
  have hstop (b : Bool) : ∃ k j, DaughterLayerStop (t + 1) (slot b) (boundarySideHeight m d) m k j := by
    obtain ⟨hj, _⟩ := retainedSlotAddress_spec (ha b).2
    have hlen : (retainedAddresses layerAlgorithm m cutoff (t + 1)).length =
        (layerAlgorithm.explore m (t + 1)).holes.length := by
      rw [← retainedAddresses_map_fst layerAlgorithm m cutoff (t + 1), List.length_map]
    have hj' : slot b < (layerAlgorithm.explore m (t + 1)).holes.length := hlen ▸ hj
    have hb : daughterAt layerAlgorithm m (t + 1) (slot b) 0 =
        some (layerAlgorithm.explore m (t + 1)).holes[slot b] := List.getElem?_eq_getElem hj'
    exact exists_daughterLayerStop_of_not_windowBad hd hb (hgood b)
      ((le_add_of_nonneg_left (Nat.cast_nonneg cutoff)).trans (hgap b))
  choose k j hk using hstop
  exact measurePreserving_seeded_full_sibling_observations hq hp hd hn slot k j hk ha hs hgap
    (fun b => not_daughterSkippedBad_of_not_windowBad (hgood b)) hmass hX

/-- The window estimate gives a retained common-layer slot and bounds
its half-perimeter change in the original map units. -/
theorem exists_continuationSlot_of_good_window {m : BMap} [Finite m.Dart]
    {t slot n cutoff : ℕ} {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    (hn : FirstSettled m (boundarySideHeight m d + 1) n)
    {a : List Bool} (ha : retainedSlotAddress layerAlgorithm m cutoff (t + 1) slot = some a)
    {s : ℝ} (hs : s ≤ (cutoff : ℝ) + 1)
    (hgap : (cutoff : ℝ) + s ≤ daughterHalfPerim m (t + 1) slot 0)
    (hwin : ¬ DaughterWindowBad m (t + 1) slot s) :
    ∃ i : Fin (layerAlgorithm.explore m n).holes.length,
      retainedSlotAddress layerAlgorithm m cutoff n i.val = some a ∧
      (∀ d' ∈ (layerAlgorithm.explore m n).holes[i.val], boundarySideHeight m d' = boundarySideHeight m d + 1) ∧
      |(((layerAlgorithm.explore m n).holes[i.val].length / 2 : ℕ) : ℝ) -
        daughterHalfPerim m (t + 1) slot 0| < s := by
  obtain ⟨hj, _⟩ := retainedSlotAddress_spec ha
  have hlen : (retainedAddresses layerAlgorithm m cutoff (t + 1)).length =
      (layerAlgorithm.explore m (t + 1)).holes.length := by
    rw [← retainedAddresses_map_fst layerAlgorithm m cutoff (t + 1), List.length_map]
  have hj' : slot < (layerAlgorithm.explore m (t + 1)).holes.length := hlen ▸ hj
  have hb : daughterAt layerAlgorithm m (t + 1) slot 0 =
      some (layerAlgorithm.explore m (t + 1)).holes[slot] := List.getElem?_eq_getElem hj'
  obtain ⟨k, j, hk⟩ := exists_daughterLayerStop_of_not_windowBad hd hb hwin
    ((le_add_of_nonneg_left (Nat.cast_nonneg cutoff)).trans hgap)
  obtain ⟨i, hlabel, hheight, hcycle⟩ :=
    exists_retainedSlotAddress_firstSettled_daughter_with_cycle hd hk hn ha hs hgap
      (not_daughterSkippedBad_of_not_windowBad hwin)
  refine ⟨i, hlabel, hheight, ?_⟩
  have hbound := lt_of_not_ge (fun h => hwin (Or.inl ⟨_, daughter_prefix_ownPeels_le hd hk le_rfl, h⟩))
  rw [daughterPerim_eq_at_count (finite_hasFiniteApproximants m), daughterHalfPerim, hcycle,
    Option.map_some, Option.getD_some] at hbound
  exact hbound

end GrowthFragmentationMartingales.T68R
