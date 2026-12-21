/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.FreezeTime

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open K4InverseSampling
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68R

/-- The peeling watch readout after retirement of the current address. -/
@[expose] noncomputable def stoppedMeshValues (d b : ℝ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  if (∀ j ≤ i, b < u j) ∧ (∀ j < i, u j - u (j + 1) ≤ d) then u i else 0

theorem mesh_prefix_iff {a t : ℝ≥0} (ha : 0 < a) {u : ℕ → ℝ} {b : ℝ} :
    (∀ s ≤ t, b < meshPath a u s) ↔ ∀ i ≤ ⌊a * t⌋₊, b < u i := by
  constructor
  · intro h i hi
    have hia : (i : ℝ≥0) / a ≤ t :=
      (div_le_iff₀ ha).mpr (by rw [mul_comm]; exact (Nat.le_floor_iff zero_le).mp hi)
    have hval : meshPath a u ((i : ℝ≥0) / a) = u i := by
      rw [meshPath, mul_div_cancel₀ _ ha.ne', Nat.floor_natCast]
    rw [← hval]
    exact h _ hia
  · exact fun h s hs => h _ (Nat.floor_mono (mul_le_mul_of_nonneg_left hs zero_le))

theorem exists_mesh_jump_iff {a t : ℝ≥0} (ha : 0 < a) {u : ℕ → ℝ} {d : ℝ} (hd : 0 < d) :
    (∃ s ≤ t, d < drop (meshPath a u) s) ↔ ∃ j < ⌊a * t⌋₊, d < u j - u (j + 1) := by
  constructor
  · rintro ⟨s, hs, hdrop⟩
    have hpos : 0 < s := by
      by_contra! h
      rw [le_antisymm h zero_le, drop, leftLim_eq_of_isBot isBot_zero, sub_self] at hdrop
      exact hd.not_gt hdrop
    have hleft := leftLim_meshPath ha hpos u
    rw [drop, hleft, meshPath] at hdrop
    have hfloor : ⌊a * s⌋₊ ≤ ⌈a * s⌉₊ := Nat.floor_le_ceil _
    have hceil : ⌈a * s⌉₊ ≤ ⌊a * s⌋₊ + 1 :=
      Nat.ceil_le.mpr (by simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (a * s)).le)
    have hne : ⌈a * s⌉₊ - 1 ≠ ⌊a * s⌋₊ := by
      intro he
      rw [he, sub_self] at hdrop
      exact hd.not_gt hdrop
    have hj : ⌈a * s⌉₊ - 1 + 1 = ⌊a * s⌋₊ := by omega
    have hjt : ⌈a * s⌉₊ - 1 + 1 ≤ ⌊a * t⌋₊ := by
      rw [hj]
      exact Nat.floor_mono (mul_le_mul_of_nonneg_left hs zero_le)
    exact ⟨⌈a * s⌉₊ - 1, hjt, by rwa [hj]⟩
  · rintro ⟨j, hj, hj'⟩
    let s : ℝ≥0 := ((j + 1 : ℕ) : ℝ≥0) / a
    have hs : s ≤ t :=
      (div_le_iff₀ ha).mpr (by rw [mul_comm]; exact (Nat.le_floor_iff zero_le).mp (Nat.succ_le_of_lt hj))
    have hpos : 0 < s := div_pos (by positivity) ha
    have hgrid : a * s = ((j + 1 : ℕ) : ℝ≥0) := mul_div_cancel₀ _ ha.ne'
    refine ⟨s, hs, ?_⟩
    rw [drop, leftLim_meshPath ha hpos, meshPath, hgrid, Nat.ceil_natCast,
      Nat.floor_natCast, Nat.add_sub_cancel]
    exact hj'

/-- For step watches the stopped continuous-time expression is exactly
the mesh path of the stopped peeling observations. -/
theorem meshPath_stoppedMeshValues {a : ℝ≥0} (ha : 0 < a)
    {d b : ℝ} (hd : 0 < d) (u : ℕ → ℝ) :
    meshPath a (stoppedMeshValues d b u) =
      fun t : ℝ≥0 => if (t : ℝ≥0∞) < watchRetainedStop d b (meshPath a u) then meshPath a u t else 0 := by
  funext t
  have hc := K4Clocks.isCadlag_natFloorPath (a : ℝ) a.2 u
  have H := lt_watchRetainedStop_iff hc hd (b := b) t
  have H' : (t : ℝ≥0∞) < watchRetainedStop d b (meshPath a u) ↔
      (∀ j ≤ ⌊a * t⌋₊, b < u j) ∧ (∀ j < ⌊a * t⌋₊, u j - u (j + 1) ≤ d) := by
    refine H.trans ⟨?_, ?_⟩
    · rintro ⟨hvalue, hnosplit⟩
      refine ⟨(mesh_prefix_iff ha).mp hvalue, fun j hj => le_of_not_gt fun h => ?_⟩
      obtain ⟨s, hs, hd⟩ := (exists_mesh_jump_iff ha hd).mpr ⟨j, hj, h⟩
      exact hnosplit s hs ⟨hd, fun r hr => hvalue r (hr.trans hs)⟩
    · rintro ⟨hvalue, hnosplit⟩
      refine ⟨(mesh_prefix_iff ha).mpr hvalue, fun s hs h => ?_⟩
      obtain ⟨j, hj, hd⟩ := (exists_mesh_jump_iff ha hd).mp ⟨s, hs, h.1⟩
      exact hd.not_ge (hnosplit j hj)
  change stoppedMeshValues d b u ⌊a * t⌋₊ = _
  unfold stoppedMeshValues
  by_cases h : (t : ℝ≥0∞) < watchRetainedStop d b (meshPath a u)
  · rw [ite_eq_left (H'.mp h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (fun hs => h (H'.mpr hs)), ite_eq_right h]

/-- After a positive cutoff, a stopped mesh has a gap below every
nonzero coordinate and stays zero once stopped. Its inverse sampling
therefore needs no absorption-tail estimate on the original mesh. -/
theorem smallAfterEntrance_stoppedMeshValues_of_pos
    {u : ℕ → ℕ → ℝ} (d : ℕ → ℝ) {v : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hv : Tendsto v atTop (𝓝 b)) :
    SmallAfterEntrance (fun n => stoppedMeshValues (d n) (v n) (u n)) := by
  intro δ hδ
  refine ⟨b / 2, half_pos hb, ?_⟩
  filter_upwards [hv.eventually_const_lt (half_lt_self hb)] with n hn i j hij hi
  simp only [stoppedMeshValues] at hi ⊢
  split
  · rename_i hkeep
    have H : (∀ k ≤ i, v n < u n k) ∧ (∀ k < i, u n k - u n (k + 1) ≤ d n) :=
      ⟨fun k hk => hkeep.1 k (hk.trans hij), fun k hk => hkeep.2 k (hk.trans_le hij)⟩
    rw [ite_eq_left H] at hi
    exact ((hn.trans (H.1 i le_rfl)).not_ge hi).elim
  · simpa only [abs_zero] using hδ.le

/-- Inverse sampling of a stopped mesh with a possibly varying positive
cutoff. The tail condition is on the continuous watch alone. -/
theorem j1Tendsto_sampledPath_stoppedMeshValues_of_positive_cutoff {a c : ℕ → ℝ≥0}
    (ha : Tendsto a atTop atTop) (hc : Tendsto c atTop atTop) (ha₀ : ∀ n, 0 < a n)
    {h : ℕ → ℕ → ℕ} (hm : ∀ n, Monotone (h n))
    {u : ℕ → ℕ → ℝ} {g : ℝ≥0 → ℝ} (hg : IsCadlag g)
    (hu : J1Tendsto (fun n => meshPath (a n) (u n)) g)
    {ζ B : ℝ≥0∞} {clock : ℝ≥0 → ℝ≥0}
    (hclock : ∀ T ∈ beforeAbsorption ζ, TendstoUniformlyOn
      (fun n => meshPath (a n) (fun j => (h n j : ℝ≥0) / c n)) clock atTop (Iic T))
    (hcc : ContinuousOn clock (beforeAbsorption ζ)) (hc₀ : clock 0 = 0)
    (hcm : StrictMonoOn clock (beforeAbsorption ζ)) (hB : IsClockEndpoint ζ B clock)
    (hEnd : B < ⊤ → SmallBeforeAbsorption ζ g)
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g) (hstart : b < g 0)
    {d v : ℕ → ℝ} (hd₀ : ∀ n, 0 < d n) (hd : Tendsto d atTop (𝓝 b)) (hv : Tendsto v atTop (𝓝 b)) :
    J1Tendsto (fun n => sampledPath (c n) (h n) (stoppedMeshValues (d n) (v n) (u n)))
      (inverseClockPath ζ clock (fun t =>
        if (t : ℝ≥0∞) < watchRetainedStop b b g then g t else 0)) := by
  let G (t : ℝ≥0) := if (t : ℝ≥0∞) < watchRetainedStop b b g then g t else 0
  have H := j1Tendsto_erased_at_watchRetainedStop (f := fun n => meshPath (a n) (u n))
    (fun n => K4Clocks.isCadlag_natFloorPath (a n : ℝ) (a n).2 (u n)) hg hu hb hreg hstart hd hv
  have hG : J1Tendsto (fun n => meshPath (a n) (stoppedMeshValues (d n) (v n) (u n))) G := by
    simpa only [meshPath_stoppedMeshValues, ha₀, hd₀] using H
  refine j1Tendsto_inverseSampling ha hc hm (isCadlag_eraseAt hg _) hG hclock hcc hc₀ hcm hB
    (smallAfterEntrance_stoppedMeshValues_of_pos d hb hv) fun hB' ε hε => ?_
  obtain ⟨T, hT, hT₀, htail⟩ := hEnd hB' ε hε
  refine ⟨T, hT, hT₀, fun t ht => ?_⟩
  change |G t| < ε
  unfold G
  split
  · exact htail t ht
  · simpa only [abs_zero] using hε

/-- Apply the inverse sampling limit after stopping on the peeling mesh.
The original watch supplies the same reciprocal clock and absorption bounds. -/
theorem j1Tendsto_sampledPath_stoppedMeshValues {a c : ℕ → ℝ≥0}
    (ha : Tendsto a atTop atTop) (hc : Tendsto c atTop atTop) (ha₀ : ∀ n, 0 < a n)
    {h : ℕ → ℕ → ℕ} (hm : ∀ n, Monotone (h n))
    {u : ℕ → ℕ → ℝ} {g : ℝ≥0 → ℝ} (hg : IsCadlag g)
    (hu : J1Tendsto (fun n => meshPath (a n) (u n)) g)
    {ζ B : ℝ≥0∞} {clock : ℝ≥0 → ℝ≥0}
    (hclock : ∀ T ∈ beforeAbsorption ζ, TendstoUniformlyOn
      (fun n => meshPath (a n) (fun j => (h n j : ℝ≥0) / c n)) clock atTop (Iic T))
    (hcc : ContinuousOn clock (beforeAbsorption ζ)) (hc₀ : clock 0 = 0)
    (hcm : StrictMonoOn clock (beforeAbsorption ζ)) (hB : IsClockEndpoint ζ B clock)
    (_hsmall : SmallAfterEntrance u) (hEnd : B < ⊤ → SmallBeforeAbsorption ζ g)
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g) (hstart : b < g 0)
    {d v : ℕ → ℝ} (hd₀ : ∀ n, 0 < d n) (hd : Tendsto d atTop (𝓝 b)) (hv : Tendsto v atTop (𝓝 b)) :
    J1Tendsto (fun n => sampledPath (c n) (h n) (stoppedMeshValues (d n) (v n) (u n)))
      (inverseClockPath ζ clock (fun t =>
        if (t : ℝ≥0∞) < watchRetainedStop b b g then g t else 0)) :=
  j1Tendsto_sampledPath_stoppedMeshValues_of_positive_cutoff ha hc ha₀ hm hg hu hclock
    hcc hc₀ hcm hB hEnd hb hreg hstart hd₀ hd hv

/-- A matched first retained split on the peeling clock carries its
continued and daughter-size tests to the activation on the height clock. -/
theorem tendsto_first_retainedSplit_drop_and_activation {a c : ℕ → ℝ≥0}
    (ha : Tendsto a atTop atTop) (hc : Tendsto c atTop atTop)
    {h : ℕ → ℕ → ℕ} {u : ℕ → ℕ → ℝ} {g : ℝ≥0 → ℝ} (hg : IsCadlag g)
    {align : ℕ → ℝ≥0 ≃o ℝ≥0} (halign : TendstoUniformly (fun n t => align n t) id atTop)
    (hu : ∀ T, TendstoUniformlyOn (fun n t => meshPath (a n) (u n) (align n t)) g atTop (Iic T))
    {ζ : ℝ≥0∞} {clock : ℝ≥0 → ℝ≥0}
    (hclock : ∀ T ∈ beforeAbsorption ζ, TendstoUniformlyOn
      (fun n => meshPath (a n) (fun j => (h n j : ℝ≥0) / c n)) clock atTop (Iic T))
    (hcc : ContinuousOn clock (beforeAbsorption ζ))
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g)
    {d v : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 b)) (hv : Tendsto v atTop (𝓝 b))
    {s : ℝ≥0} (hs : 0 < s) (hζ : s ∈ beforeAbsorption ζ)
    (hsplit : WatchRetainedSplit b b g s) (hfirst : ∀ t < s, ¬ WatchRetainedSplit b b g t) :
    let i (n : ℕ) := ⌈a n * align n s⌉₊
    (∀ᶠ n in atTop,
      WatchRetainedSplit (d n) (v n) (meshPath (a n) (u n)) (align n s) ∧
        ∀ t < align n s, ¬ WatchRetainedSplit (d n) (v n) (meshPath (a n) (u n)) t) ∧
      Tendsto (fun n => (u n (i n - 1) - u n (i n), activationLevel (c n) (h n) (i n)))
        atTop (𝓝 (drop g s, clock s)) := by
  refine ⟨eventually_aligned_first_watchRetainedSplit
    (fun n => K4Clocks.isCadlag_natFloorPath (a n : ℝ) (a n).2 (u n)) hg (hu s)
    hb hreg hsplit hfirst hd hv, ?_⟩
  exact tendsto_peelDrop_and_activationLevel ha hc hg halign hu hclock hcc hs hζ (hb.trans hsplit.1)

/-- A positive drop of the peeling mesh occurs at a grid point. -/
theorem floor_eq_ceil_of_pos_mesh_drop {a t : ℝ≥0} (ha : 0 < a) {u : ℕ → ℝ}
    (hd : 0 < drop (meshPath a u) t) :
    ⌊a * t⌋₊ = ⌈a * t⌉₊ := by
  have ht : 0 < t := by
    by_contra! h
    rw [le_antisymm h bot_le, drop, leftLim_eq_of_isBot isBot_zero, sub_self] at hd
    exact (lt_irrefl _) hd
  rw [drop, leftLim_meshPath ha ht, meshPath] at hd
  have hfloor : ⌊a * t⌋₊ ≤ ⌈a * t⌉₊ := Nat.floor_le_ceil _
  have hceil : ⌈a * t⌉₊ ≤ ⌊a * t⌋₊ + 1 :=
    Nat.ceil_le.mpr (by simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (a * t)).le)
  by_contra hn
  have he : ⌈a * t⌉₊ - 1 = ⌊a * t⌋₊ := by omega
  rw [he, sub_self] at hd
  exact (lt_irrefl _) hd

/-- The first qualifying mesh split preserves the root address up to
the preceding own peel, and the qualifying drop has its exact step
index. -/
theorem first_mesh_retainedSplit_prefix {a t : ℝ≥0} (ha : 0 < a) {u : ℕ → ℝ}
    {d b : ℝ} (hd : 0 < d)
    (ht : WatchRetainedSplit d b (meshPath a u) t)
    (hfirst : ∀ s < t, ¬ WatchRetainedSplit d b (meshPath a u) s) :
    let i := ⌈a * t⌉₊ - 1
    (∀ j ≤ i + 1, b < u j) ∧ (∀ j < i, u j - u (j + 1) ≤ d) ∧ d < u i - u (i + 1) := by
  intro i
  have ht0 : 0 < t := by
    by_contra! h
    have H := ht.1
    rw [le_antisymm h bot_le, drop, leftLim_eq_of_isBot isBot_zero, sub_self] at H
    exact hd.not_gt H
  have hceil : 0 < ⌈a * t⌉₊ := Nat.ceil_pos.mpr (mul_pos ha ht0)
  have he : i + 1 = ⌊a * t⌋₊ := by
    rw [floor_eq_ceil_of_pos_mesh_drop ha (hd.trans ht.1)]
    dsimp [i]
    omega
  have hv := (mesh_prefix_iff ha).mp ht.2
  refine ⟨fun j hj => hv j (he ▸ hj), fun j hj => le_of_not_gt fun H => ?_, ?_⟩
  · let r : ℝ≥0 := (j + 1 : ℕ) / a
    have hr : r < t := by
      apply (div_lt_iff₀ ha).2
      rw [mul_comm t a]
      exact lt_of_lt_of_le (by exact_mod_cast (show j + 1 < ⌊a * t⌋₊ by omega))
        (Nat.floor_le (zero_le : 0 ≤ a * t))
    have hrpos : 0 < r := div_pos (by positivity) ha
    have hgrid : a * r = (j + 1 : ℕ) := mul_div_cancel₀ _ ha.ne'
    apply hfirst r hr
    refine ⟨?_, fun s hs => ht.2 s (hs.trans hr.le)⟩
    rw [drop, leftLim_meshPath ha hrpos, meshPath, hgrid, Nat.ceil_natCast,
      Nat.floor_natCast, Nat.add_sub_cancel]
    exact H
  · have H := ht.1
    rwa [drop, leftLim_meshPath ha ht0, meshPath, ← he] at H

/-- On the common peeling/height coupling, both masses at a matched
split and its activation converge jointly. The second mass subtracts
the rescaled cost of the edge glued at the split. -/
theorem tendsto_first_retainedSplit_masses_and_activation {a c : ℕ → ℝ≥0}
    (ha : Tendsto a atTop atTop) (hc : Tendsto c atTop atTop) (ha₀ : ∀ n, 0 < a n)
    {h : ℕ → ℕ → ℕ} {u : ℕ → ℕ → ℝ} {g : ℝ≥0 → ℝ} (hg : IsCadlag g)
    {align : ℕ → ℝ≥0 ≃o ℝ≥0} (halign : TendstoUniformly (fun n t => align n t) id atTop)
    (hu : ∀ T, TendstoUniformlyOn (fun n t => meshPath (a n) (u n) (align n t)) g atTop (Iic T))
    {ζ : ℝ≥0∞} {clock : ℝ≥0 → ℝ≥0}
    (hclock : ∀ T ∈ beforeAbsorption ζ, TendstoUniformlyOn
      (fun n => meshPath (a n) (fun j => (h n j : ℝ≥0) / c n)) clock atTop (Iic T))
    (hcc : ContinuousOn clock (beforeAbsorption ζ))
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g)
    {d v cost : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 b)) (hv : Tendsto v atTop (𝓝 b))
    (hcost : Tendsto cost atTop (𝓝 0))
    {s : ℝ≥0} (hs : 0 < s) (hζ : s ∈ beforeAbsorption ζ)
    (hsplit : WatchRetainedSplit b b g s) (hfirst : ∀ t < s, ¬ WatchRetainedSplit b b g t) :
    let i (n : ℕ) := ⌈a n * align n s⌉₊
    Tendsto (fun n => (u n (i n), u n (i n - 1) - u n (i n) - cost n, activationLevel (c n) (h n) (i n)))
      atTop (𝓝 (g s, drop g s, clock s)) := by
  intro i
  obtain ⟨hmatch, hlim⟩ :=
    tendsto_first_retainedSplit_drop_and_activation ha hc hg halign hu hclock hcc hb hreg hd hv hs hζ hsplit hfirst
  have hval : Tendsto (fun n => u n (i n)) atTop (𝓝 (g s)) := by
    refine ((hu s).tendsto_at (show s ∈ Iic s from le_rfl)).congr' ?_
    filter_upwards [hmatch, hd.eventually (Ioi_mem_nhds hb)] with n hn hnpos
    have H := floor_eq_ceil_of_pos_mesh_drop (ha₀ n) (hnpos.trans hn.1.1)
    rw [meshPath, H]
  exact hval.prodMk_nhds (by simpa only [sub_zero] using
    (hlim.fst_nhds.sub hcost).prodMk_nhds hlim.snd_nhds)

/-- If the root retires while the clock is live, inverse sampling
moves the retirement to the clock value at that peel time. -/
theorem inverseClockPath_eraseAt_of_live {ζ : ℝ≥0∞}
    {clock : ℝ≥0 → ℝ≥0} (hm : StrictMonoOn clock (beforeAbsorption ζ))
    {g : ℝ≥0 → ℝ} {s : ℝ≥0} (hs : s ∈ beforeAbsorption ζ) :
    inverseClockPath ζ clock (fun t => if (t : ℝ≥0∞) < s then g t else 0) =
      fun t => if t < clock s then inverseClockPath ζ clock g t else 0 := by
  funext t
  unfold inverseClockPath
  split
  · rename_i h
    have hlt : h.choose < s ↔ t < clock s := by
      have H := (hm.lt_iff_lt h.choose_spec.1 hs).symm
      rwa [h.choose_spec.2] at H
    dsimp only
    by_cases H : h.choose < s
    · rw [ite_eq_left (ENNReal.coe_lt_coe.mpr H), ite_eq_left (hlt.mp H)]
    · rw [ite_eq_right (fun ht => H (ENNReal.coe_lt_coe.mp ht)), ite_eq_right (fun ht => H (hlt.mpr ht))]
  · split <;> rfl

/-- A live change of clock preserves the retained split test and its
drop. The history before the split is carried onto the entire physical
prefix by continuity of the clock. -/
theorem inverseClockPath_watchRetainedSplit_of_live {ζ : ℝ≥0∞}
    {clock : ℝ≥0 → ℝ≥0} (hm : StrictMonoOn clock (beforeAbsorption ζ))
    (hc : ContinuousOn clock (beforeAbsorption ζ)) (h₀ : clock 0 = 0)
    {g : ℝ≥0 → ℝ} (hg : IsCadlag g) (hZ : IsCadlag (inverseClockPath ζ clock g))
    (b : ℝ) :
    let Z := inverseClockPath ζ clock g
    ∀ t ∈ beforeAbsorption ζ,
      drop Z (clock t) = drop g t ∧
      (∀ r ≤ clock t, b < Z r) = (∀ r ≤ t, b < g r) := by
  intro Z
  have hlive {s t : ℝ≥0} (ht : t ∈ beforeAbsorption ζ) (hs : s ≤ t) :
      s ∈ beforeAbsorption ζ := (ENNReal.coe_le_coe.mpr hs).trans_lt ht
  have hval {t : ℝ≥0} (ht : t ∈ beforeAbsorption ζ) : Z (clock t) = g t :=
    inverseClockPath_apply hm ht
  have hdrop {s : ℝ≥0} (hs : s ∈ beforeAbsorption ζ) : drop Z (clock s) = drop g s := by
    rcases eq_or_ne s 0 with rfl | hs₀
    · simp [h₀, drop, leftLim_eq_of_isBot isBot_zero]
    · have hlt : Tendsto clock (𝓝[<] s) (𝓝[<] clock s) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · exact (hc s hs).tendsto.mono_left (nhdsWithin_mono _ fun t ht => hlive hs ht.le)
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact hm (hlive hs ht.le) hs ht
      have hlim := (hZ.tendsto_nhdsLT_leftLim (clock s)).comp hlt
      have he : (Z ∘ clock) =ᶠ[𝓝[<] s] g := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hval (hlive hs (mem_Iio.mp ht).le)
      let : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_of_ne_zero hs₀⟩
      have H := tendsto_nhds_unique (hlim.congr' he) (hg.tendsto_nhdsLT_leftLim s)
      rw [drop, hval hs, H, drop]
  have hpre {t : ℝ≥0} (ht : t ∈ beforeAbsorption ζ) (r : ℝ≥0) (hr : r ≤ clock t) :
      ∃ s ≤ t, clock s = r := by
    have H := intermediate_value_Icc (zero_le : 0 ≤ t) (hc.mono fun s hs => hlive ht hs.2)
      (show r ∈ Icc (clock 0) (clock t) from ⟨h₀.symm ▸ zero_le, hr⟩)
    obtain ⟨s, hs, he⟩ := H
    exact ⟨s, hs.2, he⟩
  have hsurvive {t : ℝ≥0} (ht : t ∈ beforeAbsorption ζ) :
      (∀ r ≤ clock t, b < Z r) ↔ ∀ s ≤ t, b < g s := by
    constructor
    · intro H s hs
      rw [← hval (hlive ht hs)]
      exact H _ (hm.monotoneOn (hlive ht hs) ht hs)
    · intro H r hr
      obtain ⟨s, hs, rfl⟩ := hpre ht r hr
      rw [hval (hlive ht hs)]
      exact H s hs
  exact fun t ht => ⟨hdrop ht, propext (hsurvive ht)⟩

/-- A continuous strictly increasing live clock commutes with the
first freeze or retained split of a watch. -/
theorem inverseClockPath_watchRetainedStop {ζ : ℝ≥0∞}
    {clock : ℝ≥0 → ℝ≥0} (hm : StrictMonoOn clock (beforeAbsorption ζ))
    (hc : ContinuousOn clock (beforeAbsorption ζ)) (h₀ : clock 0 = 0)
    {g : ℝ≥0 → ℝ} (hg : IsCadlag g) (hZ : IsCadlag (inverseClockPath ζ clock g))
    {b : ℝ} (hb : 0 < b) :
    let Z := inverseClockPath ζ clock g
    inverseClockPath ζ clock (fun t => if (t : ℝ≥0∞) < watchRetainedStop b b g then g t else 0) =
      fun t : ℝ≥0 => if (t : ℝ≥0∞) < watchRetainedStop b b Z then Z t else 0 := by
  intro Z
  have hlive {s t : ℝ≥0} (ht : t ∈ beforeAbsorption ζ) (hs : s ≤ t) :
      s ∈ beforeAbsorption ζ := (ENNReal.coe_le_coe.mpr hs).trans_lt ht
  have hval {t : ℝ≥0} (ht : t ∈ beforeAbsorption ζ) : Z (clock t) = g t :=
    inverseClockPath_apply hm ht
  have hpre {t : ℝ≥0} (ht : t ∈ beforeAbsorption ζ) (r : ℝ≥0) (hr : r ≤ clock t) :
      ∃ s ≤ t, clock s = r := by
    have H := intermediate_value_Icc (zero_le : 0 ≤ t) (hc.mono fun s hs => hlive ht hs.2)
      (show r ∈ Icc (clock 0) (clock t) from ⟨h₀.symm ▸ zero_le, hr⟩)
    obtain ⟨s, hs, he⟩ := H
    exact ⟨s, hs.2, he⟩
  have H := inverseClockPath_watchRetainedSplit_of_live hm hc h₀ hg hZ b
  have hsurvive {t : ℝ≥0} (ht : t ∈ beforeAbsorption ζ) :
      (∀ r ≤ clock t, b < Z r) ↔ ∀ s ≤ t, b < g s := Iff.of_eq (H t ht).2
  have hsplit {t : ℝ≥0} (ht : t ∈ beforeAbsorption ζ) :
      WatchRetainedSplit b b Z (clock t) ↔ WatchRetainedSplit b b g t :=
    and_congr (by rw [(H t ht).1]) (hsurvive ht)
  funext r
  by_cases h : ∃ t ∈ beforeAbsorption ζ, clock t = r
  · obtain ⟨t, ht, rfl⟩ := h
    rw [inverseClockPath_apply hm ht, hval ht]
    have H : ((clock t : ℝ≥0) : ℝ≥0∞) < watchRetainedStop b b Z ↔
        (t : ℝ≥0∞) < watchRetainedStop b b g := by
      rw [lt_watchRetainedStop_iff hZ hb (b := b), lt_watchRetainedStop_iff hg hb (b := b)]
      refine and_congr (hsurvive ht) ⟨?_, ?_⟩
      · intro H s hs hsplit'
        exact H _ (hm.monotoneOn (hlive ht hs) ht hs) ((hsplit (hlive ht hs)).mpr hsplit')
      · intro H r hr hsplit'
        obtain ⟨s, hs, rfl⟩ := hpre ht r hr
        exact H s hs ((hsplit (hlive ht hs)).mp hsplit')
    by_cases hlt : (t : ℝ≥0∞) < watchRetainedStop b b g
    · rw [ite_eq_left hlt, ite_eq_left (H.mpr hlt)]
    · rw [ite_eq_right hlt, ite_eq_right (fun he => hlt (H.mp he))]
  · have he : Z r = 0 := by rw [show Z = inverseClockPath ζ clock g from rfl, inverseClockPath, dite_eq_right h]
    rw [inverseClockPath, dite_eq_right h, he]
    split <;> rfl

end GrowthFragmentationMartingales.T68R
