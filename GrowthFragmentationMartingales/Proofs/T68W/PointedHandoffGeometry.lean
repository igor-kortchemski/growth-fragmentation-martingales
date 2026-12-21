/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.PointedHandoff
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedMeshReadout
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedFreezeMatching

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open PlanarMapsGrowthFragmentations.K4InverseSampling
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68W

open T68 T68R P66

/-- Match a terminal tagged jump and the whole live prefix with the
moving discrete cutoff tests. -/
theorem eventually_first_mesh_terminal_jump_prefix
    {a : ℕ → ℝ≥0} (ha : ∀ᶠ n in atTop, 0 < a n) {u : ℕ → ℕ → ℝ}
    {g : Path} (hg : IsCadlag g) {align : ℕ → ℝ≥0 ≃o ℝ≥0} {t : ℝ≥0} (ht : 0 < t)
    (hu : TendstoUniformlyOn (fun n s => meshPath (a n) (u n) (align n s)) g atTop (Iic t))
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g)
    {d c : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 b)) (hc : Tendsto c atTop (𝓝 b))
    {δ : ℝ} (hδ : 0 < δ) (hbefore : ∀ s < t, b + δ ≤ g s)
    (htag : 0 < g t) (htag_ne : g t ≠ b) (hjump : 0 < drop g t) (hfirst : ∀ s < t, drop g s ≤ b) :
    let k (n : ℕ) := ⌈a n * align n t⌉₊ - 1
    ∀ᶠ n in atTop, (∀ j ≤ k n, c n < u n j) ∧ (∀ j < k n, u n j - u n (j+1) ≤ d n) ∧
      0 < u n (k n+1) ∧ (c n < u n (k n+1) ↔ b < g t) ∧ (u n (k n+1) < c n ↔ g t < b) ∧
        (d n < u n (k n) - u n (k n+1) ↔ b < drop g t) := by
  intro k
  have hg' (s : ℝ≥0) (_ : s ≤ t) : drop g s ≠ b := by
    intro he
    have H : g s ≠ Function.leftLim g s := by
      intro hz
      have hh := he
      simp only [drop, ← hz, sub_self] at hh
      exact hb.ne' hh.symm
    exact (hreg.2.2 s H).2.2 he.symm
  have hmatch := eventually_aligned_drop_above_iff
    (fun n => K4Clocks.isCadlag_natFloorPath (a n : ℝ) (a n).2 (u n))
    hg hu hb hg' hd
  obtain ⟨hgrid, hpairs⟩ := tendsto_tagged_mesh_jump_pair ha hg ht hjump hu
  have htag' : Tendsto (fun n => u n ⌈a n * align n t⌉₊) atTop (𝓝 (g t)) := (continuous_fst.tendsto (g t, drop g t)).comp hpairs
  have hside' : Tendsto (fun n => u n (k n) - u n ⌈a n * align n t⌉₊) atTop (𝓝 (drop g t)) :=
    (continuous_snd.tendsto (g t, drop g t)).comp hpairs
  have hv : ∀ᶠ n in atTop, (c n < u n ⌈a n * align n t⌉₊ ↔ b < g t) ∧
      (u n ⌈a n * align n t⌉₊ < c n ↔ g t < b) := by
    rcases htag_ne.lt_or_gt with h | h
    · exact (htag'.eventually_lt hc h).mono fun _ hn =>
        ⟨iff_of_false hn.not_gt h.not_gt,iff_of_true hn h⟩
    · exact (hc.eventually_lt htag' h).mono fun _ hn =>
        ⟨iff_of_true hn h,iff_of_false hn.not_gt h.not_gt⟩
  have hd' : ∀ᶠ n in atTop, d n < u n (k n) - u n ⌈a n * align n t⌉₊ ↔ b < drop g t := by
    rcases (hg' t le_rfl).lt_or_gt with h | h
    · exact (hside'.eventually_lt hd h).mono fun _ hn => iff_of_false hn.not_gt h.not_gt
    · exact (hd.eventually_lt hside' h).mono fun _ hn => iff_of_true hn h
  filter_upwards [ha, hgrid, hmatch, htag'.eventually_const_lt htag, hv, hd',
    Metric.tendstoUniformlyOn_iff.mp hu (δ/3) (by positivity),
    Metric.tendsto_nhds.mp hc (δ/3) (by positivity)] with n han hf hm hp hsmall hbig hpath hc'
  have ht' : 0 < align n t := zero_le.trans_lt ((align n).strictMono ht)
  have hk : k n + 1 = ⌈a n * align n t⌉₊ := by
    have H := Nat.ceil_pos.mpr (mul_pos han ht')
    dsimp [k]
    omega
  have hgrid' (j : ℕ) (hj : j ≤ k n) : (j : ℝ≥0) / a n < align n t := by
    rw [div_lt_iff₀ han, mul_comm (align n t)]
    exact lt_of_lt_of_le (by exact_mod_cast (show j < ⌊a n * align n t⌋₊ by omega))
      (Nat.floor_le zero_le)
  refine ⟨?_, ?_, hk.symm ▸ hp, hk.symm ▸ hsmall.1, hk.symm ▸ hsmall.2, ?_⟩
  · intro j hj
    let s := (align n).symm ((j : ℝ≥0) / a n)
    have hst : s < t := (align n).lt_iff_lt.mp (by simpa only [s, OrderIso.apply_symm_apply] using hgrid' j hj)
    have H := hpath s hst.le
    rw [show align n s = (j : ℝ≥0) / a n from (align n).apply_symm_apply _,
      meshPath, mul_div_cancel₀ _ han.ne', Nat.floor_natCast, Real.dist_eq, abs_lt] at H
    rw [Real.dist_eq, abs_lt] at hc'
    linarith [hbefore s hst]
  · intro j hj
    let s := (align n).symm (((j + 1 : ℕ) : ℝ≥0) / a n)
    have hst : s < t := (align n).lt_iff_lt.mp (by
      simpa only [s, OrderIso.apply_symm_apply] using hgrid' (j+1) hj)
    have H := (hm s hst.le).not.mpr (not_lt.mpr (hfirst s hst))
    let z : ℝ≥0 := ((j + 1 : ℕ) : ℝ≥0) / a n
    have hz : 0 < z := div_pos (by positivity) han
    have hmul : a n * z = ((j + 1 : ℕ) : ℝ≥0) := mul_div_cancel₀ _ han.ne'
    change ¬ d n < drop (meshPath (a n) (u n)) (align n s) at H
    rw [show align n s = z from (align n).apply_symm_apply _, drop,
      leftLim_meshPath han hz, meshPath, hmul, Nat.floor_natCast, Nat.ceil_natCast,
      Nat.add_sub_cancel] at H
    exact le_of_not_gt H
  · rwa [hk]

/-- The first live cutoff handoff is matched on the peeling mesh.
Before its grid point the pointed perimeter passes both root tests. -/
theorem eventually_first_mesh_handoff_prefix
    {a : ℕ → ℝ≥0} (ha : ∀ᶠ n in atTop, 0 < a n) {u : ℕ → ℕ → ℝ}
    {g : Path} (hg : IsCadlag g) {align : ℕ → ℝ≥0 ≃o ℝ≥0} {t : ℝ≥0} (ht : 0 < t)
    (hu : TendstoUniformlyOn (fun n s => meshPath (a n) (u n) (align n s)) g atTop (Iic t))
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g)
    {d c : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 b)) (hc : Tendsto c atTop (𝓝 b))
    (hfreeze : watchFreezeTime b g = (t : ℝ≥0∞))
    (htag : 0 < g t) (hside : b < drop g t) (hfirst : ∀ s < t, drop g s ≤ b) :
    let k (n : ℕ) := ⌈a n * align n t⌉₊ - 1
    ∀ᶠ n in atTop, (∀ j ≤ k n, c n < u n j) ∧ (∀ j < k n, u n j - u n (j+1) ≤ d n) ∧
      0 < u n (k n+1) ∧ u n (k n+1) < c n ∧ d n < u n (k n) - u n (k n+1) := by
  intro k
  obtain ⟨δ,hδ,hbefore,hcross⟩ := gap_at_jump_watchFreezeTime hg hreg hfreeze (hb.trans hside).ne'
  have hsmall : g t < b := hcross.trans_le (sub_le_self _ hδ.le)
  filter_upwards [eventually_first_mesh_terminal_jump_prefix ha hg ht hu hb hreg hd hc
    hδ hbefore htag hsmall.ne (hb.trans hside) hfirst] with n hn
  exact ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.2.1.mpr hsmall,hn.2.2.2.2.2.mpr hside⟩

/-- The matched pointed mesh handoff is an actual peel of the root.
The ordinary daughter occupies its root slot immediately after the peel. -/
theorem eventually_pointed_root_handoff_at_mesh
    {m : ℕ → PMap} [∀ n, Finite (m n).map.Dart] {cutoff ℓ : ℕ → ℕ}
    {a : ℕ → ℝ≥0} (ha : ∀ᶠ n in atTop, 0 < a n) (hℓ : ∀ n, 0 < ℓ n)
    (hℓInf : Tendsto ℓ atTop atTop) {g : Path} (hg : IsCadlag g)
    {align : ℕ → ℝ≥0 ≃o ℝ≥0} {t : ℝ≥0} (ht : 0 < t)
    (hu : TendstoUniformlyOn
      (fun n s => meshPath (a n) (fun k => (layerAlgorithm.perimPointed (m n) k : ℝ) / ℓ n) (align n s))
      g atTop (Iic t))
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g)
    (hcut : Tendsto (fun n => (cutoff n : ℝ) / ℓ n) atTop (𝓝 b))
    (hfreeze : watchFreezeTime b g = (t : ℝ≥0∞))
    (htag : 0 < g t) (hside : b < drop g t) (hfirst : ∀ s < t, drop g s ≤ b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ (j : ℕ)
      (T : FrontierMark layerAlgorithm (m n).map (fun c => (m n).pt ∈ fillingVertices c) (j + 1))
      (d : (m n).map.Dart) (slot : ℕ) (B : List (m n).map.Dart),
      layerAlgorithm.next (m n).map (layerAlgorithm.explore (m n).map j) = some d ∧ d ∈ T.hole j ∧
      T.peels j = ⌈a n * align n t⌉₊ - 1 ∧
      (∀ k ≤ j, retainedRootAtPeel layerAlgorithm (m n).map (cutoff n) k = some (T.hole k)) ∧
      ((layerAlgorithm.explore (m n).map (j + 1)).holes[slot]? = some B) ∧
      (B, some []) ∈ retainedAddresses layerAlgorithm (m n).map (cutoff n) (j + 1) ∧
      (T.hole (j + 1), none) ∈ retainedAddresses layerAlgorithm (m n).map (cutoff n) (j + 1) ∧
      |(B.length : ℝ) / 2 / ℓ n - drop g t| < ε := by
  let v (n : ℕ) (i : ℕ) := (layerAlgorithm.perimPointed (m n) i : ℝ) / ℓ n
  let dcut (n : ℕ) := ((cutoff n : ℝ) + 1) / ℓ n
  let k (n : ℕ) := ⌈a n * align n t⌉₊ - 1
  have hd : Tendsto dcut atTop (𝓝 b) := by
    simpa only [dcut, add_div, add_zero, Function.comp_def] using
      hcut.add (tendsto_one_div_atTop_nhds_zero_nat.comp hℓInf)
  have hprefix := eventually_first_mesh_handoff_prefix ha hg ht hu hb hreg hd hcut hfreeze htag hside hfirst
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ha.and hprefix)
  let p (n : ℕ) := n + N
  have hp : Tendsto p atTop atTop := tendsto_add_atTop_nat N
  have hpos (n : ℕ) : 0 < layerAlgorithm.perimPointed (m (p n)) (k (p n) + 1) := by
    have H := (hN (p n) (Nat.le_add_left _ _)).2.2.2.1
    change 0 < (layerAlgorithm.perimPointed (m (p n)) (k (p n) + 1) : ℝ) / ℓ (p n) at H
    exact_mod_cast ((div_pos_iff_of_pos_right (Nat.cast_pos.mpr (hℓ _))).mp H)
  choose j T d hpre hpost hdmem hnext using fun n =>
    exists_pointed_tagged_trace_at_peel layerAlgorithm_exhaustive (m (p n)) (hpos n)
  have hm (n : ℕ) := finite_hasFiniteApproximants (m (p n)).map
  obtain ⟨_, hpairs⟩ := tendsto_tagged_mesh_jump_pair ha hg ht (hb.trans hside) hu
  have hk (n : ℕ) : k (p n) + 1 = ⌈a (p n) * align (p n) t⌉₊ :=
    Nat.sub_add_cancel (Nat.ceil_pos.mpr (mul_pos (hN (p n) (Nat.le_add_left _ _)).1
      (zero_le.trans_lt ((align (p n)).strictMono ht))))
  have hmass₀ (n : ℕ) : v (p n) (k (p n)) = (((T n).hole (j n)).length : ℝ) / 2 / ℓ (p n) := by
    rw [← hpre n]
    exact congrArg (fun x : ℝ => x / ℓ (p n)) (perimPointed_eq_of_tagged_trace (hm n) (T n) (Nat.le_succ _))
  have hmass₁ (n : ℕ) : v (p n) ⌈a (p n) * align (p n) t⌉₊ =
      (((T n).hole (j n + 1)).length : ℝ) / 2 / ℓ (p n) := by
    rw [← hk n, ← hpost n]
    exact congrArg (fun x : ℝ => x / ℓ (p n)) (perimPointed_eq_of_tagged_trace (hm n) (T n) le_rfl)
  have htagmass : Tendsto (fun n => (((T n).hole (j n + 1)).length : ℝ) / 2 / ℓ (p n))
      atTop (𝓝 (g t)) := by
    apply ((continuous_fst.tendsto (g t, drop g t)).comp (hpairs.comp hp)).congr'
    exact Eventually.of_forall hmass₁
  have hdropmass : Tendsto (fun n => (((T n).hole (j n)).length : ℝ) / 2 / ℓ (p n) -
      (((T n).hole (j n + 1)).length : ℝ) / 2 / ℓ (p n)) atTop (𝓝 (drop g t)) := by
    apply ((continuous_snd.tendsto (g t, drop g t)).comp (hpairs.comp hp)).congr'
    exact Eventually.of_forall fun n => congrArg₂ (· - ·) (hmass₀ n) (hmass₁ n)
  obtain ⟨δ, hδ, _, hcross⟩ := gap_at_jump_watchFreezeTime hg hreg hfreeze (hb.trans hside).ne'
  have hlt : g t < b := hcross.trans_le (sub_le_self _ hδ.le)
  obtain ⟨B, hmass, hB⟩ := eventually_tagged_freeze_switch_of_mass_limits (A := layerAlgorithm)
    hm T (fun n => hℓ (p n)) (hℓInf.comp hp) hnext hdmem htag hlt hside (hcut.comp hp)
    htagmass hdropmass
  let E (n : ℕ) : Prop := ∃ (j : ℕ)
      (T : FrontierMark layerAlgorithm (m n).map (fun c => (m n).pt ∈ fillingVertices c) (j + 1))
      (d : (m n).map.Dart) (slot : ℕ) (B : List (m n).map.Dart),
      layerAlgorithm.next (m n).map (layerAlgorithm.explore (m n).map j) = some d ∧ d ∈ T.hole j ∧
      T.peels j = k n ∧
      (∀ k ≤ j, retainedRootAtPeel layerAlgorithm (m n).map (cutoff n) k = some (T.hole k)) ∧
      ((layerAlgorithm.explore (m n).map (j + 1)).holes[slot]? = some B) ∧
      (B, some []) ∈ retainedAddresses layerAlgorithm (m n).map (cutoff n) (j + 1) ∧
      (T.hole (j + 1), none) ∈ retainedAddresses layerAlgorithm (m n).map (cutoff n) (j + 1) ∧
      |(B.length : ℝ) / 2 / ℓ n - drop g t| < ε
  have hE : ∀ᶠ n in atTop, E (p n) := by
    filter_upwards [hB, Metric.tendsto_nhds.mp hmass ε hε] with n hB hnear
    have hs := (hN (p n) (Nat.le_add_left _ _)).2
    have hcount : Monotone (T n).peels := monotone_nat_of_le_succ (fun i => by
      rw [FrontierMark.peels]
      exact Nat.le_add_right ..)
    have hkeep (i : ℕ) (hi : i ≤ (T n).peels (j n)) :
        cutoff (p n) < layerAlgorithm.perimPointed (m (p n)) i := by
      rw [hpre n] at hi
      exact_mod_cast ((div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr (hℓ (p n)))).mp (hs.1 i hi))
    have hdrop (i : ℕ) (hi : i < (T n).peels (j n)) :
        layerAlgorithm.perimPointed (m (p n)) i ≤
          layerAlgorithm.perimPointed (m (p n)) (i+1) + cutoff (p n) + 1 := by
      rw [hpre n] at hi
      have h := hs.2.1 i hi
      dsimp only [v, dcut] at h
      rw [← sub_div, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (hℓ (p n))), sub_le_iff_le_add] at h
      exact_mod_cast (show (layerAlgorithm.perimPointed (m (p n)) i : ℝ) ≤
        layerAlgorithm.perimPointed (m (p n)) (i+1) + cutoff (p n) + 1 by linarith)
    have hroot (i : ℕ) (hi : i ≤ j n) :=
      retainedRootAtPeel_eq_pointed_of_mesh_prefix (hm n) (T n) (hi.trans (Nat.le_succ _))
        (fun l hl => hkeep l (hl.trans (hcount hi))) (fun l hl => hdrop l (hl.trans_le (hcount hi)))
    obtain ⟨hsideAddr, htagAddr⟩ := hB.2.2 [] ((mem_retainedAddresses_root_iff
      layerAlgorithm (m (p n)).map (cutoff (p n)) (j n) _).mpr (hroot _ le_rfl))
    have hslot : B n ∈ (layerAlgorithm.explore (m (p n)).map (j n + 1)).holes := by
      rw [← retainedAddresses_map_fst layerAlgorithm (m (p n)).map (cutoff (p n)) (j n + 1)]
      exact List.mem_map_of_mem hsideAddr
    obtain ⟨slot, hslot⟩ := List.getElem?_of_mem hslot
    exact ⟨j n, T n, d n, slot, B n, hnext n, hdmem n, hpre n, hroot, hslot, hsideAddr, htagAddr,
      Real.dist_eq .. ▸ hnear⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp hE
  exact eventually_atTop.mpr ⟨M + N, fun n hn =>
    (show p (n - N) = n from Nat.sub_add_cancel (by omega)) ▸ hM (n - N) (by omega)⟩

private theorem labelCutoffDaughters_none {m : BMap} (cutoff : ℕ) (C : List (List m.Dart)) :
    labelCutoffDaughters cutoff none C = C.map (fun d => (d, none)) := by
  rcases C with _ | ⟨d, _ | ⟨e, _ | ⟨f, C⟩⟩⟩
  · rfl
  · simp [labelCutoffDaughters]
  · simp [labelCutoffDaughters]
  · simp [labelCutoffDaughters]

/-- A live pointed trace in a discarded hole remains discarded
through every later state of that trace. -/
theorem tagged_retainedAddress_none_of_le {A : EdgePeelingAlgorithm} {m : BMap}
    {mark : List m.Dart → Prop} {N : ℕ} (T : FrontierMark A m mark N)
    {cutoff s n : ℕ} (hsn : s ≤ n) (hn : n ≤ N)
    (hs : (T.hole s, none) ∈ retainedAddresses A m cutoff s) :
    (T.hole n, none) ∈ retainedAddresses A m cutoff n := by
  induction n, hsn using Nat.le_induction with
  | base => exact hs
  | succ k hsk ih =>
    have hk := (Nat.le_succ k).trans hn
    have H := ih hk
    have hpersist (h : ∀ d ∈ T.hole k, A.next m (A.explore m k) ≠ some d) :
        T.hole k = T.hole (k + 1) :=
      T.unique _ hn _ (mem_holes_of_unpeeled A m (Nat.le_succ k) (T.mem k hk)
        (fun j hj hj' d hd => (show j = k by omega) ▸ h d hd)) (T.marked k hk)
    cases he : A.next m (A.explore m k) with
    | none =>
      have ht := hpersist (fun d _ => by simp [he])
      simpa only [retainedAddresses, he, ht] using H
    | some d =>
      rw [retainedAddresses, he]
      apply List.mem_flatMap.mpr
      refine ⟨(T.hole k, none), H, ?_⟩
      by_cases h : d ∈ T.hole k
      · simp only [ite_eq_left h, labelCutoffDaughters_none]
        exact List.mem_map_of_mem (T.child_after_hit hn h he)
      · have ht := hpersist (fun a ha hea => h (Option.some.inj (hea.symm.trans he) ▸ ha))
        simp only [ite_eq_right h, List.mem_singleton]
        exact congrArg (fun c => (c, none)) ht.symm

theorem retainedSlotAddress_of_hole_mem {m : BMap} [Finite m.Dart] {cutoff n i : ℕ}
    {b : List m.Dart} {a : Option (List Bool)}
    (hi : (layerAlgorithm.explore m n).holes[i]? = some b)
    (hb : (b, a) ∈ retainedAddresses layerAlgorithm m cutoff n) :
    retainedSlotAddress layerAlgorithm m cutoff n i = a := by
  have F := frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m n)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hb
  have hd : (layerAlgorithm.explore m n).holes[j]? = some b := by
    rw [← retainedAddresses_map_fst layerAlgorithm m cutoff n, List.getElem?_map, hj, Option.map_some]
  obtain rfl : i = j := frontier_slot_eq F hi hd
  rw [retainedSlotAddress, hj]
  rfl

/-- A live handoff with a good ordinary own-peel window selects the
actual first settled handoff cylinder. Its restart mass is within
the window tolerance of the ordinary daughter's birth mass. -/
theorem exists_pointedRootHandoffStop_of_live_window {u : PMap} [Finite u.map.Dart]
    {t n cutoff slot : ℕ} {d : u.map.Dart}
    (T : FrontierMark layerAlgorithm u.map (fun b => u.pt ∈ fillingVertices b) n)
    (hd : layerAlgorithm.next u.map (layerAlgorithm.explore u.map t) = some d)
    (hn : FirstSettled u.map (boundarySideHeight u.map d + 1) n)
    (hbefore : ∀ k ≤ t, retainedRootAtPeel layerAlgorithm u.map cutoff k = some (T.hole k))
    (hfrozen : (T.hole (t + 1), none) ∈ retainedAddresses layerAlgorithm u.map cutoff (t + 1))
    (hside : retainedSlotAddress layerAlgorithm u.map cutoff (t + 1) slot = some [])
    {ε : ℝ} (hε : ε ≤ (cutoff : ℝ) + 1)
    (hgap : (cutoff : ℝ) + ε ≤ daughterHalfPerim u.map (t + 1) slot 0)
    (hwin : ¬ DaughterWindowBad u.map (t + 1) slot ε) :
    ∃ (j : ℕ) (i : Fin (layerAlgorithm.explore u.map n).holes.length),
      (Finite u.map.Dart ∧ pointedSlot layerAlgorithm u n j) ∧ PointedRootHandoffStop cutoff u n j ∧
      retainedSlotAddress layerAlgorithm u.map cutoff n i.val = some [] ∧
      (∀ e ∈ (layerAlgorithm.explore u.map n).holes[i.val],
        exploredHeight (layerAlgorithm.explore u.map n) (u.map.edge e) =
          ((boundarySideHeight u.map d + 1 : ℕ) : WithTop ℕ)) ∧
      |(((layerAlgorithm.explore u.map n).holes[i.val].length / 2 : ℕ) : ℝ) -
        daughterHalfPerim u.map (t + 1) slot 0| < ε := by
  let r := boundarySideHeight u.map d
  let m := u.map
  have hm := finite_hasFiniteApproximants m
  have htn : t + 1 ≤ n := Nat.succ_le_of_lt ((peel_before_firstSettled_iff hm hn hd).mpr (Nat.lt_succ_self _))
  have hsettled : LayerSettled r (layerAlgorithm.explore m t) := by
    intro b hb e he
    have F := valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m t)
    rw [exploredHeight_eq (layerAlgorithm_exploredPath m t _ (F.right_side b hb e he))]
    exact WithTop.coe_le_coe.mpr (layerAlgorithm_next_min_height m t hd b hb e he)
  obtain ⟨i, hi, hlev, hmass⟩ := exists_continuationSlot_of_good_window hd hn hside hε hgap hwin
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (T.mem n le_rfl)
  have hjS : pointedSlot layerAlgorithm u n j :=
    ⟨(List.getElem?_eq_some_iff.mp hj).1,
      (pointedInHole_univ_iff layerAlgorithm hj).mpr (T.marked n le_rfl)⟩
  have hjL := retainedSlotAddress_of_hole_mem hj (tagged_retainedAddress_none_of_le T htn le_rfl hfrozen)
  have hij : i.val ≠ j := by
    intro he
    rw [← he] at hjL
    exact Option.some_ne_none _ (hi.symm.trans hjL)
  have hlevel (e : m.Dart) (he : e ∈ (layerAlgorithm.explore m n).holes[i.val]) :
      exploredHeight (layerAlgorithm.explore m n) (m.edge e) = ((r+1 : ℕ) : WithTop ℕ) := by
    have F := valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m n)
    rw [exploredHeight_eq (layerAlgorithm_exploredPath m n _
      (F.right_side _ (List.getElem_mem i.isLt) e he))]
    exact congrArg (fun h : ℕ => (h : WithTop ℕ)) (hlev e he)
  refine ⟨j, i, ⟨inferInstance, hjS⟩, ⟨⟨r, i.val, hn, hij, hi, _, List.getElem?_eq_getElem i.isLt, hlevel⟩,
    ?_⟩, hi, hlevel, hmass⟩
  intro k hk j' hj' ⟨r', i', hr', hne, hi', b, hb, _⟩
  by_cases hkt : k ≤ t
  · let c := (layerAlgorithm.explore m k).holes[j']'hj'.1
    have hc : (layerAlgorithm.explore m k).holes[j']? = some c := List.getElem?_eq_getElem hj'.1
    have he := T.unique k hk.le c (List.mem_of_getElem? hc) (hj'.2 c hc).1
    have hret := (mem_retainedAddresses_root_iff layerAlgorithm m cutoff k (T.hole k)).mpr (hbefore k hkt)
    have hroot := retainedSlotAddress_of_hole_mem (he ▸ hc) hret
    obtain ⟨h₁, hh₁⟩ := retainedSlotAddress_spec hi'
    obtain ⟨h₂, hh₂⟩ := retainedSlotAddress_spec hroot
    exact hne (congrArg (fun i : Fin (retainedAddresses layerAlgorithm m cutoff k).length => i.val)
      (retainedAddresses_index_unique layerAlgorithm m cutoff k ⟨i', h₁⟩ ⟨j', h₂⟩ [] hh₁ hh₂))
  · by_cases h : r' + 1 ≤ r
    · exact hr'.2 t (lt_of_not_ge hkt) (fun b hb e he =>
        (WithTop.coe_le_coe.mpr h).trans (hsettled b hb e he))
    · have h' : r + 1 ≤ r' + 1 := by omega
      exact hn.2 k hk (fun b hb e he => (WithTop.coe_le_coe.mpr h').trans (hr'.1 b hb e he))

end GrowthFragmentationMartingales.T68W
