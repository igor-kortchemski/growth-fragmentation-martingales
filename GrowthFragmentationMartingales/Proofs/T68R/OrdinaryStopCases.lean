/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.MapStop
public import GrowthFragmentationMartingales.Proofs.T68R.CellStop
public import GrowthFragmentationMartingales.Proofs.T68R.BranchActivation
public import GrowthFragmentationMartingales.Proofs.T68R.CutHeightReadout

public section

open Set Filter PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

open T68 K4InverseSampling

/-- Absence of retained splits up to a compact horizon carries over to
the aligned watches at the varying cutoffs. -/
theorem eventually_aligned_no_retainedSplit_on_compact
    {f : ℕ → Path} {g : Path} (hf : ∀ n, IsCadlag (f n)) (hg : IsCadlag g)
    {c : ℕ → ℝ≥0 ≃o ℝ≥0} {T : ℝ≥0}
    (hpath : TendstoUniformlyOn (fun n t => f n (c n t)) g atTop (Iic T))
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g)
    {d v : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 b)) (hv : Tendsto v atTop (𝓝 b))
    (hno : ∀ t ≤ T, ¬ WatchRetainedSplit b b g t) :
    ∀ᶠ n in atTop, ∀ t ≤ c n T, ¬ WatchRetainedSplit (d n) (v n) (f n) t := by
  filter_upwards [eventually_aligned_watchRetainedSplit_iff hf hg hpath hb hreg hd hv] with n hn t ht h
  have hpre : (c n).symm t ≤ T := (c n).symm_apply_le.mpr ht
  exact hno _ hpre ((hn _ hpre).mp (by rwa [OrderIso.apply_symm_apply]))

/-- An undershoot certifies that a split-free prefix cannot produce any
later retained split. This yields eventual global absence of a retained
split on the discrete watches, even after their calibrated live interval. -/
theorem eventually_no_retainedSplit_of_aligned_undershoot
    {f : ℕ → Path} {g : Path} (hf : ∀ n, IsCadlag (f n)) (hg : IsCadlag g)
    {c : ℕ → ℝ≥0 ≃o ℝ≥0} {T s : ℝ≥0} (hs : s ≤ T)
    (hpath : TendstoUniformlyOn (fun n t => f n (c n t)) g atTop (Iic T))
    {b : ℝ} (hb : 0 < b) (hreg : RegularWatchCutoff b g)
    {d v : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 b)) (hv : Tendsto v atTop (𝓝 b))
    (hno : ∀ t ≤ T, ¬ WatchRetainedSplit b b g t) (hsmall : g s < b) :
    ∀ᶠ n in atTop, ∀ t, ¬ WatchRetainedSplit (d n) (v n) (f n) t := by
  filter_upwards [eventually_aligned_no_retainedSplit_on_compact hf hg hpath hb hreg hd hv hno,
    (hpath.tendsto_at hs).eventually_lt hv hsmall] with n hn hl t h
  rcases le_or_gt t (c n T) with ht | ht
  · exact hn t ht h
  · exact hl.not_gt (h.2 _ (((c n).monotone hs).trans ht.le))

/-- If the largest watch has no retained split, the ambient binary
readout has no proper descendants. -/
theorem retainedLabelPathAt_eq_zero_off_root_of_no_watchRetainedSplit
    {m : BMap} [Finite m.Dart] {θ : ℝ} {cutoff ℓ : ℕ}
    (hℓ : 0 < ℓ) {v : ℝ≥0} (hv : 0 < v)
    (hno : ∀ t, ¬ WatchRetainedSplit (((cutoff : ℝ) + 1) / ℓ) ((cutoff : ℝ) / ℓ)
      (meshPath v (fun k => (layerAlgorithm.perimLargest m k : ℝ) / ℓ)) t)
    (t : ℝ≥0) {a : List Bool} (ha : a ≠ []) :
    retainedLabelPathAt θ cutoff ℓ m t a = 0 := by
  let r := ⌊(ℓ : ℝ) ^ (θ - 1) * (t : ℝ)⌋₊
  obtain ⟨n, hn⟩ := exists_firstSettled m (finite_hasFiniteApproximants m) r
  change retainedLabelAt ℓ cutoff r m a = 0
  apply retainedLabelAt_of_not_mem hn
  rintro ⟨cy, hc⟩
  obtain ⟨i, _, hi⟩ := exists_watchRetainedSplit_of_retained_nonroot layerAlgorithm layerAlgorithm_exhaustive ha hc hℓ hv
  exact hno _ hi

/-- If the root coupling converges and every proper coordinate is
absent on compact intervals along its clock, the same clock couples
the complete finite-depth observations. -/
theorem j1Tendsto_cutoffAddresses_of_no_split_on_compacts
    (D : ℕ) {Y : ℕ → ℝ≥0 → cutoffAddresses D → ℝ} {Z : ℝ≥0 → cutoffAddresses D → ℝ}
    {P : ℕ → Path} {Q : Path} {c : ℕ → ℝ≥0 ≃o ℝ≥0}
    (hc : TendstoUniformly (fun n t => c n t) id atTop)
    (hroot : ∀ T, TendstoUniformlyOn (fun n t => P n (c n t)) Q atTop (Iic T))
    (hY : ∀ n t a, a.val = [] → Y n t a = P n t)
    (hZ : ∀ t a, a.val = [] → Z t a = Q t)
    (hY0 : ∀ T : ℝ≥0, ∀ᶠ n in atTop, ∀ t ≤ c n T, ∀ a, a.val ≠ [] → Y n t a = 0)
    (hZ0 : ∀ t a, a.val ≠ [] → Z t a = 0) :
    J1Tendsto Y Z := by
  refine ⟨c, hc, fun T => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hY0 T, Metric.tendstoUniformlyOn_iff.mp (hroot T) ε hε] with n hn hr t ht
  apply (dist_pi_lt_iff hε).2
  intro a
  by_cases ha : a.val = []
  · rw [hY _ _ _ ha, hZ _ _ ha]
    exact hr t ht
  · rw [hn _ ((c n).monotone ht) _ ha, hZ0 _ _ ha, dist_self]
    exact hε

/-- A positive settled root coordinate excludes all proper addresses
in the same ambient readout. -/
theorem retainedLabelPathAt_eq_zero_off_root_of_root_pos
    {m : BMap} [Finite m.Dart] {θ : ℝ} {cutoff ℓ : ℕ}
    (hℓ : 0 < ℓ) {t : ℝ≥0} (hp : 0 < retainedLabelPathAt θ cutoff ℓ m t [])
    {a : List Bool} (ha : a ≠ []) : retainedLabelPathAt θ cutoff ℓ m t a = 0 := by
  let r := ⌊(ℓ : ℝ) ^ (θ - 1) * (t : ℝ)⌋₊
  obtain ⟨n, hn⟩ := exists_firstSettled m (finite_hasFiniteApproximants m) r
  change 0 < retainedLabelAt ℓ cutoff r m [] at hp
  change retainedLabelAt ℓ cutoff r m a = 0
  apply retainedLabelAt_of_not_mem hn
  rintro ⟨cy, hc⟩
  have H := (exists_watchRetainedSplit_and_root_retired_of_retained_nonroot
    layerAlgorithm layerAlgorithm_exhaustive ha hc hℓ (v := 1) zero_lt_one).1
  rw [retainedLabelAt_root_of_firstSettled hn, H] at hp
  exact (lt_irrefl 0 hp)

/-- On a compact horizon where the limit root has a positive margin
and has not split, root convergence is already convergence of all
actual depth-`D` coordinates on that horizon. -/
theorem tendstoUniformlyOn_ordinary_before_first_split
    (D : ℕ) {m : ℕ → BMap} (hm : ∀ n, Finite (m n).Dart)
    {θ α x : ℝ} {ell K : ℕ → ℕ} (hℓ : ∀ n, 0 < ell n)
    {b p : ℝ} (hb : 0 < b) (hp : 0 ≤ p) {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    (hpow : jumpPowerSum (cell α x y ζ []) p ⊤ ≠ ⊤)
    (hy : ∀ j : ℕ, IsCadlag (y [j])) (hy0 : ∀ j : ℕ, y [j] 0 = 0)
    (hζ : ∀ j : ℕ, 0 < ζ [j])
    {d : ℝ≥0 → ℝ≥0} {c : ℕ → ℝ≥0 ≃o ℝ≥0} {T : ℝ≥0}
    (hno : ∀ t ≤ T, ∀ s ≤ d t, ¬ WatchRetainedSplit b b (cell α x y ζ []) s)
    (hlive : ∀ t ≤ T, b ≤ cellBinaryReadout α x b y ζ (d t) [])
    (hroot : TendstoUniformlyOn (fun n t => retainedLabelPathAt θ (K n) (ell n) (m n) (c n t) [])
      (fun t => cellBinaryReadout α x b y ζ (d t) []) atTop (Iic T)) :
    TendstoUniformlyOn
      (fun n t (a : cutoffAddresses D) => retainedLabelPathAt θ (K n) (ell n) (m n) (c n t) a.val)
      (fun t (a : cutoffAddresses D) => cellBinaryReadout α x b y ζ (d t) a.val) atTop (Iic T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hroot ε hε,
    Metric.tendstoUniformlyOn_iff.mp hroot b hb] with n hn hm' t ht
  apply (dist_pi_lt_iff hε).2
  intro a
  by_cases ha : a.val = []
  · simpa only [ha] using hn t ht
  · have H := hm' t ht
    rw [Real.dist_eq, abs_lt] at H
    have hu := hlive t ht
    have hpos : 0 < retainedLabelPathAt θ (K n) (ell n) (m n) (c n t) [] := by linarith [H.1]
    let : Finite (m n).Dart := hm n
    rw [retainedLabelPathAt_eq_zero_off_root_of_root_pos (hℓ n) hpos ha,
      cellBinaryReadout_eq_zero_off_root_of_no_watchRetainedSplit hb hp hpow hy hy0 hζ (hno t ht) ha,
      dist_self]
    exact hε

/-- A root that freezes strictly below the cutoff before any split has
convergent ambient observations at every binary depth. The comparison can
use different clocks for the peeling watch and the stopped height path. -/
theorem j1Tendsto_ordinary_frozen_root_at_cutoffs
    (D : ℕ) {m : ℕ → BMap} (hm : ∀ n, Finite (m n).Dart)
    {θ α x : ℝ} {ell K : ℕ → ℕ} (hℓ : ∀ n, 0 < ell n)
    {v : ℕ → ℝ≥0} (hv : ∀ n, 0 < v n)
    {b p : ℝ} (hb : 0 < b) (hp : 0 ≤ p) {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    (hpow : jumpPowerSum (cell α x y ζ []) p ⊤ ≠ ⊤)
    (hy : ∀ j : ℕ, IsCadlag (y [j])) (hy0 : ∀ j : ℕ, y [j] 0 = 0)
    (hζ : ∀ j : ℕ, 0 < ζ [j])
    {d : ℝ≥0 → ℝ≥0}
    {c : ℕ → ℝ≥0 ≃o ℝ≥0} {T s : ℝ≥0} (hs : s ≤ T)
    (hcad : IsCadlag (cell α x y ζ []))
    (hreg : RegularWatchCutoff b (cell α x y ζ []))
    (hd : Tendsto (fun n => ((K n : ℝ) + 1) / ell n) atTop (𝓝 b))
    (hk : Tendsto (fun n => (K n : ℝ) / ell n) atTop (𝓝 b))
    (hmesh : TendstoUniformlyOn (fun n t =>
      meshPath (v n) (fun k => (layerAlgorithm.perimLargest (m n) k : ℝ) / ell n) (c n t))
      (cell α x y ζ []) atTop (Iic T))
    (hno : ∀ t ≤ T, ¬ WatchRetainedSplit b b (cell α x y ζ []) t)
    (hsmall : cell α x y ζ [] s < b)
    (hroot : J1Tendsto (fun n t => retainedLabelPathAt θ (K n) (ell n) (m n) t [])
      (fun t => cellBinaryReadout α x b y ζ (d t) [])) :
    J1Tendsto
      (fun n t (a : cutoffAddresses D) => retainedLabelPathAt θ (K n) (ell n) (m n) t a.val)
      (fun t (a : cutoffAddresses D) => cellBinaryReadout α x b y ζ (d t) a.val) := by
  let f (n : ℕ) := meshPath (v n) (fun k => (layerAlgorithm.perimLargest (m n) k : ℝ) / ell n)
  have hf (n : ℕ) : IsCadlag (f n) :=
    K4Clocks.isCadlag_natFloorPath (v n : ℝ) (v n).2
      (fun k => (layerAlgorithm.perimLargest (m n) k : ℝ) / ell n)
  have hn := eventually_no_retainedSplit_of_aligned_undershoot hf hcad hs hmesh hb hreg hd hk hno hsmall
  have hno' (t : ℝ≥0) : ¬ WatchRetainedSplit b b (cell α x y ζ []) t := by
    intro ht
    rcases le_or_gt t T with htT | htT
    · exact hno _ htT ht
    · exact hsmall.not_gt (ht.2 _ (hs.trans htT.le))
  obtain ⟨clock, hclock, hlim⟩ := hroot
  refine j1Tendsto_cutoffAddresses_of_no_split_on_compacts D
    (P := fun n t => retainedLabelPathAt θ (K n) (ell n) (m n) t [])
    (Q := fun t => cellBinaryReadout α x b y ζ (d t) []) hclock hlim
    (fun n t a ha => ?_) (fun t a ha => ?_) (fun T => ?_) (fun t a ha => ?_)
  · rw [ha]
  · rw [ha]
  · filter_upwards [hn] with n hn t _ a ha
    let : Finite (m n).Dart := hm n
    exact retainedLabelPathAt_eq_zero_off_root_of_no_watchRetainedSplit (hℓ n) (hv n) hn t ha
  · exact cellBinaryReadout_eq_zero_off_root_of_no_watchRetainedSplit hb hp hpow hy hy0 hζ
      (fun s _ => hno' s) ha

/-- Changing any finite initial segment of the sampled rows preserves
the convergence on the same clocks. -/
theorem j1Tendsto_of_eventually_eq_rows
    {E : Type*} [PseudoMetricSpace E] {Y Y' : ℕ → ℝ≥0 → E} {Z : ℝ≥0 → E}
    (h : J1Tendsto Y' Z) (heq : ∀ᶠ n in atTop, ∀ t, Y n t = Y' n t) :
    J1Tendsto Y Z := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun T => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [heq, Metric.tendstoUniformlyOn_iff.mp (h T) ε hε] with n hn nh t ht
  rw [hn]
  exact nh t ht

end GrowthFragmentationMartingales.T68R
