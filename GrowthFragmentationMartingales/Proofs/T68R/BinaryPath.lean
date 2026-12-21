/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68R.BirthAddresses

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Classical Topology

namespace GrowthFragmentationMartingales.T68R

/-- Read a family of sizes on binary addresses using an observed word
of births. Once the word is fixed, each binary observation selects at
most one coordinate of the family. -/
@[expose] noncomputable def readBirthWord (l : List Ulam) (x : Ulam → ℝ) (a : List Bool) : ℝ :=
  if h : ∃ u : (insert [] l.toFinset : Finset Ulam),
      l.foldl extendBirthAddress (fun _ => []) u.val = a
  then x h.choose.val else 0

theorem cellBinaryReadout_eq_readBirthWord (α x b : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)
    (t : ℝ≥0) :
    cellBinaryReadout α x b y ζ t =
      readBirthWord (retainedBirthHistory α x b y ζ t) (retainedCellAt α x b y ζ t) := by
  funext a
  unfold cellBinaryReadout readBirthWord cellBirthAddress bornLabels
  rfl

private theorem abs_readBirthWord_sub_le (l : List Ulam) (x y : Ulam → ℝ) (a : List Bool)
    {ε : ℝ} (hε : 0 < ε) (h : ∀ u ∈ insert [] l.toFinset, |x u - y u| < ε) :
    |readBirthWord l x a - readBirthWord l y a| < ε := by
  unfold readBirthWord
  split
  · rename_i h'
    exact h _ h'.choose.property
  · simpa only [sub_zero, abs_zero] using hε

/-- Joint (J_1) convergence passes through the chronological relabeling
if the histories are matched by the alignment. The required size
comparisons are only those of the finitely many labels used in the
limiting history on each compact interval. -/
theorem j1Tendsto_readBirthWord_of_aligned_history {A : Type*} [Fintype A]
    (address : A → List Bool)
    {L : ℕ → ℝ≥0 → List Ulam} {L' : ℝ≥0 → List Ulam}
    {x : ℕ → ℝ≥0 → Ulam → ℝ} {y : ℝ≥0 → Ulam → ℝ}
    {clock : ℕ → ℝ≥0 ≃o ℝ≥0} (hc : TendstoUniformly (fun n t => clock n t) id atTop)
    (hL : ∀ T, ∀ᶠ n in atTop, ∀ t ≤ T, L n (clock n t) = L' t)
    (hfin : ∀ T : ℝ≥0, ∃ F : Finset Ulam, ∀ t ≤ T, insert [] (L' t).toFinset ⊆ F)
    (hcoord : ∀ u T, TendstoUniformlyOn (fun n t => x n (clock n t) u)
      (fun t => y t u) atTop (Iic T)) :
    J1Tendsto (fun n t a => readBirthWord (L n t) (x n t) (address a))
      (fun t a => readBirthWord (L' t) (y t) (address a)) := by
  refine ⟨clock, hc, fun T => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨F, hF⟩ := hfin T
  have H : ∀ᶠ n in atTop, ∀ u ∈ F, ∀ t ≤ T, dist (y t u) (x n (clock n t) u) < ε / 2 := by
    rw [Filter.eventually_all_finset]
    exact fun u _ => Metric.tendstoUniformlyOn_iff.mp (hcoord u T) _ (half_pos hε)
  filter_upwards [hL T, H] with n hn hnear t ht
  apply lt_of_le_of_lt ?_ (half_lt_self hε)
  apply (dist_pi_le_iff (half_pos hε).le).mpr
  intro a
  rw [hn t ht, Real.dist_eq]
  exact (abs_readBirthWord_sub_le (L' t) (y t) (x n (clock n t)) (address a) (half_pos hε)
    (fun u hu => by simpa only [Real.dist_eq] using hnear u (hF t ht hu) t ht)).le

private theorem isCadlag_readBirthWord (l : List Ulam) (x : ℝ≥0 → Ulam → ℝ)
    (h : ∀ u, IsCadlag (fun t => x t u)) (a : List Bool) :
    IsCadlag (fun t => readBirthWord l (x t) a) := by
  unfold readBirthWord
  split
  · rename_i h'
    exact h h'.choose.val
  · exact IsCadlag.const

/-- The continuous binary readout is càdlàg on each address. On each
side of any observation time the finite birth word is locally fixed. -/
theorem isCadlag_cellBinaryReadout {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    (hy : ∀ u, IsCadlag (y u)) (hc : ∀ u, IsCadlag (cellAt α x y ζ u))
    (hf : ∀ T : ℝ≥0, (retainedBirths α x b y ζ T).Finite) (a : List Bool) :
    IsCadlag (fun t => cellBinaryReadout α x b y ζ t a) := by
  let X := retainedCellAt α x b y ζ
  have hX (u : Ulam) : IsCadlag (fun t => X t u) := isCadlag_cellAt_retained hy u (hc u)
  constructor
  · intro t
    let l := retainedBirthHistory α x b y ζ (t + 1)
    have hstable : ∀ᶠ (s : ℝ≥0) in 𝓝[>] t, ∀ u ∈ l.toFinset,
        birthTime α x y ζ u ≤ s ↔ birthTime α x y ζ u ≤ t := by
      rw [Filter.eventually_all_finset]
      intro u _
      by_cases h : birthTime α x y ζ u ≤ t
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact iff_of_true (h.trans (ENNReal.coe_le_coe.mpr (mem_Ioi.mp hs).le)) h
      · have ho : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : ℝ≥0∞) < birthTime α x y ζ u :=
          ENNReal.continuous_coe.continuousAt.eventually (Iio_mem_nhds (not_le.mp h))
        exact (ho.filter_mono nhdsWithin_le_nhds).mono fun _ hs => iff_of_false hs.not_ge h
    have H := (isCadlag_readBirthWord (retainedBirthHistory α x b y ζ t) X hX a).isRightContinuous t
    change Tendsto (fun s => cellBinaryReadout α x b y ζ s a) (𝓝[>] t)
      (𝓝 (cellBinaryReadout α x b y ζ t a))
    rw [cellBinaryReadout_eq_readBirthWord]
    refine H.tendsto.congr' ?_
    filter_upwards [hstable, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one t))]
      with s hs hst
    rw [cellBinaryReadout_eq_readBirthWord, retainedBirthHistory_eq_filter (le_of_lt hst) (hf (t + 1)),
      retainedBirthHistory_eq_filter (le_self_add (a := t) (b := 1)) (hf (t + 1))]
    congr 1
    apply List.filter_congr
    intro u hu
    exact decide_eq_decide.mpr (hs u (List.mem_toFinset.mpr hu)).symm
  · intro t
    let l := retainedBirthHistory α x b y ζ t
    let l₀ := l.filter fun u => decide (birthTime α x y ζ u < (t : ℝ≥0∞))
    have hstable : ∀ᶠ (s : ℝ≥0) in 𝓝[<] t, ∀ u ∈ l.toFinset,
        birthTime α x y ζ u ≤ s ↔ birthTime α x y ζ u < t := by
      rw [Filter.eventually_all_finset]
      intro u _
      by_cases h : birthTime α x y ζ u < t
      · have ho : ∀ᶠ s : ℝ≥0 in 𝓝 t, birthTime α x y ζ u < (s : ℝ≥0∞) :=
          ENNReal.continuous_coe.continuousAt.eventually (Ioi_mem_nhds h)
        exact (ho.filter_mono nhdsWithin_le_nhds).mono fun _ hs => iff_of_true hs.le h
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact iff_of_false (fun hs' => h (hs'.trans_lt (ENNReal.coe_lt_coe.mpr hs))) h
    obtain ⟨r, hr⟩ := (isCadlag_readBirthWord l₀ X hX a).tendsto_nhdsLT t
    refine ⟨r, hr.congr' ?_⟩
    filter_upwards [hstable, self_mem_nhdsWithin] with s hs hst
    rw [cellBinaryReadout_eq_readBirthWord, retainedBirthHistory_eq_filter (mem_Iio.mp hst).le (hf t)]
    congr 1
    apply List.filter_congr
    intro u hu
    exact decide_eq_decide.mpr (hs u (List.mem_toFinset.mpr hu)).symm

end GrowthFragmentationMartingales.T68R
