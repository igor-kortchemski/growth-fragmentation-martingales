/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import PlanarMapsGrowthFragmentations.Paths.InverseSamplingClock

public section

open Set Filter PlanarMapsGrowthFragmentations K4InverseSampling
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68

private theorem exists_later {ζ : ℝ≥0∞} {s : ℝ≥0} (hs : s ∈ beforeAbsorption ζ) :
    ∃ T ∈ beforeAbsorption ζ, s < T := by
  obtain ⟨t, ht, htζ⟩ := exists_between (show (s : ℝ≥0∞) < ζ from hs)
  have ht' : t ≠ ⊤ := ne_of_lt (htζ.trans_le le_top)
  exact ⟨t.toNNReal, by simpa [beforeAbsorption, ENNReal.coe_toNNReal ht'] using htζ,
    ENNReal.coe_lt_coe.mp (by simpa [ENNReal.coe_toNNReal ht'] using ht)⟩

private theorem iic_subset_alive {ζ : ℝ≥0∞} {T : ℝ≥0} (hT : T ∈ beforeAbsorption ζ) :
    Iic T ⊆ beforeAbsorption ζ :=
  fun _ hs => (ENNReal.coe_le_coe.mpr (mem_Iic.mp hs)).trans_lt hT

private theorem exists_clockTime_le {ζ : ℝ≥0∞} {b : ℝ≥0 → ℝ≥0}
    (hbc : ContinuousOn b (beforeAbsorption ζ)) (hb0 : b 0 = 0)
    {T r : ℝ≥0} (hT : T ∈ beforeAbsorption ζ) (hr : r ≤ b T) :
    ∃ t ≤ T, b t = r := by
  have hs : Icc 0 T ⊆ beforeAbsorption ζ := fun _ h => iic_subset_alive hT h.2
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (zero_le : 0 ≤ T) (hbc.mono hs)
    (show r ∈ Icc (b 0) (b T) from ⟨hb0.symm ▸ zero_le, hr⟩)
  exact ⟨t, ht.2, he⟩

/-- An unbounded limiting height clock covers each compact height interval
strictly before its endpoint. The inverse-sampling limit only uses compact
live clock convergence in this case. -/
theorem j1Tendsto_inverseSampling_unbounded {a c : ℕ → ℝ≥0}
    (ha : Tendsto a atTop atTop) (hc : Tendsto c atTop atTop)
    {h : ℕ → ℕ → ℕ} (hm : ∀ n, Monotone (h n))
    {u : ℕ → ℕ → ℝ} {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    (hu : J1Tendsto (fun n => meshPath (a n) (u n)) x)
    {ζ : ℝ≥0∞} {b : ℝ≥0 → ℝ≥0}
    (hb : ∀ T ∈ beforeAbsorption ζ,
      TendstoUniformlyOn (fun n => meshPath (a n) (fun j => (h n j : ℝ≥0) / c n))
        b atTop (Iic T))
    (hbc : ContinuousOn b (beforeAbsorption ζ)) (hb0 : b 0 = 0)
    (hbm : StrictMonoOn b (beforeAbsorption ζ)) (hB : IsClockEndpoint ζ ⊤ b) :
    J1Tendsto (fun n => sampledPath (c n) (h n) (u n)) (inverseClockPath ζ b x) := by
  classical
  obtain ⟨align, halign, hu⟩ := hu
  apply j1Tendsto_of_eventually_exists_clock
  intro ε hε R
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨s, hs, he⟩ := (exists_clockTime_iff hB hbc hbm hb0 (R + 1)).mpr ENNReal.coe_lt_top
  obtain ⟨T, hT, hsT⟩ := exists_later hs
  have hcover : R < b T := by
    have hlt := hbm hs hT hsT
    rw [he] at hlt
    exact (lt_add_of_pos_right R zero_lt_one).trans hlt
  obtain ⟨H, hH, hTH⟩ := exists_later hT
  obtain ⟨S, hS0, hST, hSTle, hosc⟩ := exists_oscillationCuts hx T hδ
  let I (n : ℕ) (s : ℝ≥0) : ℕ := ⌈a n * align n s⌉₊
  let A (n : ℕ) (s : ℝ≥0) : ℝ≥0 := activationLevel (c n) (h n) (I n s)
  have halign0 (n : ℕ) : align n 0 = 0 := (align n).map_bot
  have hI0 (n : ℕ) : I n 0 = 0 := by simp [I, halign0]
  have hA0 (n : ℕ) : A n 0 = 0 := by simp [A, activationLevel, hI0]
  have hlim (s : S) : Tendsto (fun n => A n s) atTop (𝓝 (b s)) := by
    by_cases hs : (s : ℝ≥0) = 0
    · simp [hs, hb0, hA0]
    · have hl := halign.tendsto_at s.1
      change Tendsto (fun n => align n s.1) atTop (𝓝 s.1) at hl
      exact tendsto_activationLevel ha hc hb (bot_lt_iff_ne_bot.mpr hs)
        ((hSTle s s.2).trans_lt hTH) hH (hbc.mono (iic_subset_alive hH))
        (tendsto_ceil_cut ha hl)
  have hinj : Function.Injective (fun s : S => b s) := fun s t he =>
    Subtype.ext (hbm.injOn (iic_subset_alive hT (hSTle s s.2))
      (iic_subset_alive hT (hSTle t t.2)) he)
  have hclock := eventually_exists_interpolatingClock hinj (⟨0, hS0⟩ : S) hb0 hA0 hlim hε
  have huclose := Metric.tendstoUniformlyOn_iff.mp (hu T) δ hδ
  filter_upwards [hclock, huclose, ha.eventually_gt_atTop 0,
    hc.eventually_gt_atTop 0] with n hn hclose han hcn
  obtain ⟨d, hd, hand⟩ := hn
  have hmatch (s : ℝ≥0) (hs : s ∈ S) : d (b s) = A n s := hand ⟨s, hs⟩
  refine ⟨d, hd, ?_⟩
  intro r hr
  have hrT : r < b T := hr.trans_lt hcover
  have hdT : d r < A n T := (d.strictMono hrT).trans_eq (hmatch T hST)
  have hex := attained_of_lt_activationLevel hcn hdT
  let j := firstGE (fun i => (h n i : ℝ≥0)) (⌊c n * d r⌋₊ : ℝ≥0)
  let v := (align n).symm ((j : ℝ≥0) / a n)
  have hcut (s : ℝ≥0) (hs : s ∈ S) : b s ≤ r ↔ s ≤ v := by
    rw [← (d.le_iff_le), hmatch s hs, activationLevel_le_iff hcn (hm n) hex]
    change ⌈a n * align n s⌉₊ ≤ j ↔ s ≤ v
    rw [ceil_cut_le_iff han]
    have he : align n v = (j : ℝ≥0) / a n := (align n).apply_symm_apply _
    rw [← he, (align n).le_iff_le]
  have hv : v < T := lt_of_not_ge (fun hv => hrT.not_ge ((hcut T hST).mpr hv))
  obtain ⟨s, hs, he⟩ := exists_clockTime_le hbc hb0 hT hrT.le
  have hp : dist (x s) (x v) < δ :=
    hosc s v hs hv.le (fun t ht => by rw [← hcut t ht, ← he, hbm.le_iff_le
      (iic_subset_alive hT (hSTle t ht)) (iic_subset_alive hT hs)])
  have hvclose := hclose v hv.le
  change dist (x v) (meshPath (a n) (u n) (align n v)) < _ at hvclose
  rw [show align n v = (j : ℝ≥0) / a n from (align n).apply_symm_apply _, meshPath_index han]
    at hvclose
  rw [← he, inverseClockPath_apply hbm (iic_subset_alive hT hs), he, sampledPath, ite_eq_left hex]
  change dist (x s) (u n j) < ε
  exact (dist_triangle _ (x v) _).trans_lt (by dsimp [δ] at hp hvclose; linarith)

end GrowthFragmentationMartingales.T68
