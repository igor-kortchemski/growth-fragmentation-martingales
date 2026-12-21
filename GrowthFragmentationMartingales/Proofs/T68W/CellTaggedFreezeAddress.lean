/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.CellTaggedFreeze

public section

open Set Filter PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open scoped NNReal ENNReal Classical Topology

namespace GrowthFragmentationMartingales.T68W

open T68R N5 N6 N21 N28

/-- If there is no retained birth at an observation time, all the
binary addresses agree with their values just before that time. -/
theorem eventually_cellBirthAddress_eq_of_no_birth
    {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞} {t : ℝ≥0}
    (hfin : (retainedBirths α x b y ζ t).Finite)
    (hno : ∀ u ∈ retainedBirths α x b y ζ t, birthTime α x y ζ u ≠ (t : ℝ≥0∞)) :
    ∀ᶠ s in 𝓝[<] t, cellBirthAddress α x b y ζ s = cellBirthAddress α x b y ζ t := by
  have H (u) (hu : u ∈ retainedBirths α x b y ζ t) :
      ∀ᶠ (s : ℝ≥0) in 𝓝[<] t, birthTime α x y ζ u ≤ (s : ℝ≥0∞) := by
    have hu' := lt_of_le_of_ne hu.2.1 (hno u hu)
    have htop : birthTime α x y ζ u ≠ ⊤ := ne_of_lt (hu'.trans_le le_top)
    have ht : (birthTime α x y ζ u).toNNReal < t := by
      rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal htop]
      exact hu'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)] with s hs
    rw [← ENNReal.coe_toNNReal htop]
    exact ENNReal.coe_le_coe.mpr (mem_Ioi.mp hs).le
  filter_upwards [hfin.eventually_all.mpr H, self_mem_nhdsWithin (a := t) (s := Iio t)] with s hs hst
  have he := retainedBirthHistory_eq_filter (mem_Iio.mp hst).le hfin
  have hfilter : (retainedBirthHistory α x b y ζ t).filter
      (fun u => decide (birthTime α x y ζ u ≤ (s : ℝ≥0∞))) =
      retainedBirthHistory α x b y ζ t := List.filter_eq_self.mpr fun u hu =>
    decide_eq_true (hs u ((mem_retainedBirthHistory hfin u).mp hu))
  unfold cellBirthAddress
  rw [he, hfilter]

/-- At the live switch below the cutoff, provided no other cell is born
at the same physical time, the ordinary mother keeps its incoming
binary address. -/
theorem eventually_cellBirthAddress_eq_at_tagged_freeze
    {α x b : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞} {ℓ : ℕ → ℕ} {n r j : ℕ}
    (hy : ∀ u, IsCadlag (y u)) (hy₀ : ∀ u, y u 0 = 0)
    (hfin : ∀ k, birthTime α x y ζ (leafAncestor ℓ k) ≠ ⊤)
    (hr : labelDaughter α x y ζ ℓ n r = some j)
    (hstrict : let f := cell α x y ζ (leafAncestor ℓ n)
      let d := (negJumpTime f j).toNNReal
      negJump f d < f d) :
    let t := (labelBirthTime α x y ζ ℓ n r).toNNReal
    let g s := (taggedPath α x y ζ ℓ s).1
    g t ≤ b → b < drop g t →
    (retainedBirths α x b y ζ t).Finite →
    (∀ u ∈ retainedBirths α x b y ζ t, birthTime α x y ζ u = (t : ℝ≥0∞) →
      u = leafAncestor ℓ (n+1)) →
    ∀ᶠ s in 𝓝[<] t,
      cellBirthAddress α x b y ζ s (leafAncestor ℓ n) =
        cellBirthAddress α x b y ζ t (leafAncestor ℓ n) := by
  intro t g hf hs hfinite hsame
  have H := (cell_tagged_freeze_switch_of_label hy hy₀ hfin hr hstrict hf hs).2.2 t
  exact (eventually_cellBirthAddress_eq_of_no_birth hfinite
    (fun u hu he => H (hsame u hu he ▸ hu))).mono
      (fun _ h => congrFun h (leafAncestor ℓ n))

end GrowthFragmentationMartingales.T68W
