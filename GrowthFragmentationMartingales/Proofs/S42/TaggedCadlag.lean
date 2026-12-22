/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.SideTimeMatching
public import GrowthFragmentationMartingales.Proofs.S42.EntranceTransfer
public import GrowthFragmentationMartingales.Proofs.T42.TaggedMeasurable

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N28

open N5 N6 N21

/-- Before the leaf birth time, a tagged path with finite ancestral birth times is right-continuous
with left limits. At a switch its left limit comes from the previous mother's live prefix. -/
theorem taggedMass_cadlag_at {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} (hy : ∀ u, IsCadlag (y u))
    (hfin : ∀ k, birthTime α x y ζ (leafAncestor ℓ k) ≠ ⊤) {t : ℝ≥0}
    (hlt : (t : ℝ≥0∞) < leafBirthTime α x y ζ ℓ) :
    Tendsto (fun s => (taggedPath α x y ζ ℓ s).1) (𝓝[>] t) (𝓝 (taggedPath α x y ζ ℓ t).1) ∧
      ∃ L, Tendsto (fun s => (taggedPath α x y ζ ℓ s).1) (𝓝[<] t) (𝓝 L) := by
  let B (n : ℕ) := (birthTime α x y ζ (leafAncestor ℓ n)).toNNReal
  let F (t : ℝ≥0) := (taggedPath α x y ζ ℓ t).1
  let u (n : ℕ) := leafAncestor ℓ n
  let f (n : ℕ) := cell α x y ζ (u n)
  let d (n : ℕ) := (negJumpTime (f n) (ℓ n)).toNNReal
  let g (n : ℕ) : Path := fun s => f n (min s (d n))
  have hb (n : ℕ) : (B n : ℝ≥0∞) = birthTime α x y ζ (u n) :=
    ENNReal.coe_toNNReal (hfin n)
  have he (n : ℕ) : birthTime α x y ζ (u (n + 1)) =
      birthTime α x y ζ (u n) + negJumpTime (f n) (ℓ n) := by
    change birthTime α x y ζ (leafAncestor ℓ (n + 1)) = _
    rw [leafAncestor_succ, birthTime]
  have hτ (n : ℕ) : negJumpTime (f n) (ℓ n) ≠ ⊤ := by
    have H := hfin (n + 1)
    rw [he, ENNReal.add_ne_top] at H
    exact H.2
  have hd (n : ℕ) : negJumpTime (f n) (ℓ n) = d n :=
    (ENNReal.coe_toNNReal (hτ n)).symm
  have hstep (n : ℕ) : B (n + 1) = B n + d n := by
    apply ENNReal.coe_inj.mp
    rw [hb, ENNReal.coe_add, hb, ← hd, he]
  have hc (n : ℕ) : IsCadlag (g n) := by
    have ht := pos_at_negJumpTime (hd n)
    have heq : f n = cellProcess α (initialSize α x y ζ (u n)) (y (u n)) (ζ (u n)) :=
      cell_eq_cellProcess α x y ζ (u n)
    rw [heq] at ht
    have hx : 0 < initialSize α x y ζ (u n) := by
      by_contra hn
      simp [cellProcess, hn] at ht
    simpa only [g, heq] using isCadlag_cellProcess_stop (hy (u n)) hx ht
  have hf (n : ℕ) {s : ℝ≥0} (hs₁ : B n ≤ s) (hs₂ : s < B (n + 1)) :
      F s = g n (s - B n) := by
    have h₁ : birthTime α x y ζ (u n) ≤ s := hb n ▸ ENNReal.coe_le_coe.mpr hs₁
    have h₂ : (s : ℝ≥0∞) < birthTime α x y ζ (u (n + 1)) :=
      hb (n + 1) ▸ ENNReal.coe_lt_coe.mpr hs₂
    have ht : s - B n ≤ d n := by
      apply tsub_le_iff_right.mpr
      simpa only [hstep, add_comm] using hs₂.le
    unfold F g
    rw [taggedPath_eq_of_birthInterval h₁ h₂, min_eq_left ht]
    exact ite_eq_left h₁
  refine ⟨?_, ?_⟩
  · obtain ⟨n, hn, hn'⟩ := exists_birthInterval_of_lt_leafBirthTime hlt
    have ht₁ := ENNReal.coe_le_coe.mp (by rwa [hb n] : (B n : ℝ≥0∞) ≤ t)
    have ht₂ := ENNReal.coe_lt_coe.mp (by rwa [hb (n + 1)] : (t : ℝ≥0∞) < B (n + 1))
    change Tendsto F (𝓝[>] t) (𝓝 (F t))
    have hsub : Tendsto (fun s : ℝ≥0 => s - B n) (𝓝[>] t) (𝓝[>] (t - B n)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_sub_right _).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Ioi t)] with s hs
      change t - B n < s - B n
      apply lt_of_add_lt_add_right (a := B n)
      rwa [tsub_add_cancel_of_le ht₁, tsub_add_cancel_of_le (ht₁.trans hs.le)]
    rw [hf n ht₁ ht₂]
    have hright : Tendsto (g n) (𝓝[>] (t - B n)) (𝓝 (g n (t - B n))) :=
      (hc n).isRightContinuous (t - B n)
    refine (hright.comp hsub).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi t), nhdsWithin_le_nhds (Iio_mem_nhds ht₂)]
      with s hs hst
    exact (hf n (ht₁.trans hs.le) hst).symm
  · by_cases ht : 0 < t
    · have hN : ∃ n : ℕ, t ≤ B n := by
        obtain ⟨n, hn, hn'⟩ := exists_birthInterval_of_lt_leafBirthTime hlt
        exact ⟨n + 1, (ENNReal.coe_lt_coe.mp (by rwa [hb (n + 1)] :
          (t : ℝ≥0∞) < B (n + 1))).le⟩
      have hFirst := Nat.find_spec hN
      cases hfind : Nat.find hN with
      | zero =>
        rw [hfind, show B 0 = 0 by rfl] at hFirst
        exact (ht.not_ge hFirst).elim
      | succ n =>
        rw [hfind] at hFirst
        have hleft : B n < t := lt_of_not_ge (Nat.find_min hN (m := n)
          (by rw [hfind]; exact Nat.lt_succ_self n))
        have hsub : Tendsto (fun s : ℝ≥0 => s - B n) (𝓝[<] t) (𝓝[<] (t - B n)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_sub_right _).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds, ?_⟩
          filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hleft),
            self_mem_nhdsWithin (s := Iio t)] with s hbs hst
          change s - B n < t - B n
          apply lt_of_add_lt_add_right (a := B n)
          rwa [tsub_add_cancel_of_le hbs.le, tsub_add_cancel_of_le hleft.le]
        obtain ⟨L, hL⟩ := (hc n).tendsto_nhdsLT (t - B n)
        refine ⟨L, (hL.comp hsub).congr' ?_⟩
        filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hleft),
          self_mem_nhdsWithin (s := Iio t)] with s hbs hst
        exact (hf n hbs.le (hst.trans_le hFirst)).symm
    · rw [show t = 0 from le_antisymm (not_lt.mp ht) zero_le, show Iio (0 : ℝ≥0) = ∅ from Iio_bot,
        nhdsWithin_empty]
      exact ⟨0, tendsto_bot⟩

/-- An immortal tagged path with finite ancestral birth times is càdlàg. -/
theorem isCadlag_taggedMass {α x : ℝ} {y : Ulam → Path} {ζ : Ulam → ℝ≥0∞}
    {ℓ : ℕ → ℕ} (hy : ∀ u, IsCadlag (y u))
    (hfin : ∀ k, birthTime α x y ζ (leafAncestor ℓ k) ≠ ⊤)
    (hlife : leafBirthTime α x y ζ ℓ = ⊤) :
    IsCadlag (fun t => (taggedPath α x y ζ ℓ t).1) := by
  have h (t : ℝ≥0) := taggedMass_cadlag_at hy hfin (t := t) (by rw [hlife]; exact ENNReal.coe_lt_top)
  exact ⟨fun t => (h t).1, fun t => (h t).2⟩

end GrowthFragmentationMartingales.N28
