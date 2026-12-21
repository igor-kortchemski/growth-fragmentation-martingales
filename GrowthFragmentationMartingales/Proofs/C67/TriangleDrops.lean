/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.TrianglePerimeter
public import GrowthFragmentationMartingales.Proofs.C67.DiscreteDrops
public import GrowthFragmentationMartingales.Proofs.C67.MovingVolume

@[expose] public section

open MeasureTheory Filter Set PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.C67

/-- A positive live jump on the rescaled triangulation path comes from a
daughter born at that grid step, still frozen at any subsequent horizon. -/
theorem stoppedTrianglePerimeter_frozen_birth {m : Triangulation} {p : ℕ} (hp : 0 < p)
    {t : ℝ≥0} {N : ℕ} (hN : ⌊(p : ℝ) ^ (3 / 2 : ℝ) * (t : ℝ)⌋₊ ≤ N)
    (ht : 0 < negJump (stoppedTrianglePerimeter p m) t) :
    ∃ i : ℕ, (p : ℝ) ^ (3 / 2 : ℝ) * (t : ℝ) = (i : ℝ) + 1 ∧ i + 1 ≤ N ∧
      ∃ b ∈ triangleFrozen m (i + 1), b ∉ triangleFrozen m i ∧
        negJump (stoppedTrianglePerimeter p m) t = ((b.length : ℝ) - 1) / p := by
  let L (n : ℕ) : ℕ := trianglePerimeter m n
  let v : ℝ := (p : ℝ) ^ (3 / 2 : ℝ)
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hv : 0 < v := Real.rpow_pos_of_pos hpR _
  change 0 < negJump (fun s => (L ⌊v * (s : ℝ)⌋₊ : ℝ) / p) t at ht
  obtain ⟨i, hi, hi', hd⟩ := live_drop_on_grid (fun j => (L j : ℝ) / p) hv ht
  change negJump (stoppedTrianglePerimeter p m) t = _ at hd
  change 0 < negJump (stoppedTrianglePerimeter p m) t at ht
  rw [hd, ← sub_div, lt_div_iff₀ hpR, zero_mul] at ht
  have hLt : L (i + 1) < L i := by
    have hh := sub_pos.mp ht
    exact_mod_cast hh
  have hN' : i + 1 ≤ N := by
    change ⌊v * (t : ℝ)⌋₊ ≤ N at hN
    have hh : v * (t : ℝ) = ((i + 1 : ℕ) : ℝ) := by simpa only [Nat.cast_succ] using hi
    simpa only [hh, Nat.floor_natCast] using hN
  rcases hc : triangleActive m i with _ | c
  · have hz : L i = 0 := by simp [L, trianglePerimeter, hc]
    omega
  · rcases hb : triangleActive m (i + 1) with _ | b
    · simp [L, trianglePerimeter, hb] at hi'
    · have hdrop : b.length < c.length := by simpa [L, trianglePerimeter, hc, hb] using hLt
      obtain ⟨a, ha, hfresh, he⟩ := triangleFrozen_has_live_drop (Nat.le_refl _) hc hb hdrop
      refine ⟨i, hi, hN', a, ha, hfresh, ?_⟩
      simp only [L, trianglePerimeter, hc, hb, Option.map_some, Option.getD_some] at hd
      have hh : (a.length : ℝ) + b.length = (c.length : ℝ) + 1 := by exact_mod_cast he
      rw [hd, ← sub_div]
      congr 1
      linarith

/-- Distinct positive live drops give distinct frozen triangulation holes at
the same stopping horizon. -/
theorem stoppedTrianglePerimeter_finite_frozen_drops {m : Triangulation} {p : ℕ} (hp : 0 < p)
    {k N : ℕ} {t : Fin k → ℝ≥0} (hti : Function.Injective t)
    (hN : ∀ j, ⌊(p : ℝ) ^ (3 / 2 : ℝ) * (t j : ℝ)⌋₊ ≤ N)
    (hdrop : ∀ j, 0 < negJump (stoppedTrianglePerimeter p m) (t j)) :
    ∃ b : Fin k ↪ List m.Dart, ∀ j, b j ∈ triangleFrozen m N ∧
      negJump (stoppedTrianglePerimeter p m) (t j) = (((b j).length : ℝ) - 1) / p := by
  classical
  have he (j : Fin k) := stoppedTrianglePerimeter_frozen_birth hp (hN j) (hdrop j)
  choose i hi hN' b hb hfresh hsize using he
  have hv : 0 < (p : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hp) _
  have hii : Function.Injective i := by
    intro j l hjl
    apply hti
    apply NNReal.coe_injective
    apply mul_left_cancel₀ hv.ne'
    rw [hi j, hi l, hjl]
  have hbi : Function.Injective b := by
    intro j l hl
    have hne {j l : Fin k} (hjl : i j < i l) (heq : b j = b l) : False :=
      hfresh l (heq ▸ (triangleFrozen_sublist m hjl).subset (hb j))
    rcases lt_trichotomy (i j) (i l) with hl' | hl' | hl'
    · exact (hne hl' hl).elim
    · exact hii hl'
    · exact (hne hl' hl.symm).elim
  exact ⟨⟨b, hbi⟩, fun j => ⟨(triangleFrozen_sublist m (hN' j)).subset (hb j), hsize j⟩⟩

/-- Along a coupled stopped triangulation path, the perimeters of the
matched frozen holes converge after scaling by the initial perimeter. -/
theorem tendsto_frozen_trianglePerimeters_of_finite_live_drops (m : ℕ → Triangulation)
    (hf : ∀ n, IsCadlag (stoppedTrianglePerimeter (n + 2) (m n)))
    {g : Path} (hg : IsCadlag g)
    (h : J1Tendsto (fun n => stoppedTrianglePerimeter (n + 2) (m n)) g)
    {k : ℕ} {t : Fin k → ℝ≥0} (hti : Function.Injective t) {T : ℝ≥0}
    (ht : ∀ j, t j < T) (hdrop : ∀ j, 0 < negJump g (t j)) :
    ∃ d : ℕ → Fin k → ℕ,
      (∀ j, Tendsto (fun n => (d n j : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (negJump g (t j)))) ∧
      ∀ᶠ n in atTop, ∃ b : Fin k ↪ List (m n).Dart, ∀ j,
        b j ∈ triangleFrozen (m n) ⌊((n : ℝ) + 2) ^ (3 / 2 : ℝ) * (T : ℝ)⌋₊ ∧
          (b j).length = d n j := by
  classical
  obtain ⟨clock, hc⟩ := exists_align_live_drops hf hg h
  let J (n : ℕ) (j : Fin k) := negJump (stoppedTrianglePerimeter (n + 2) (m n)) (clock n (t j))
  let N (n : ℕ) := ⌊((n : ℝ) + 2) ^ (3 / 2 : ℝ) * (T : ℝ)⌋₊
  have hsmall : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1) using 1
    funext n
    dsimp only [Function.comp_apply]
    push_cast
    ring
  have hgap (j : Fin k) : Tendsto (fun n => J n j + 1 / ((n : ℝ) + 2)) atTop
      (𝓝 (negJump g (t j))) := by
    simpa only [add_zero] using (hc (t j) (hdrop j)).2.add hsmall
  let E (n : ℕ) : Prop := ∃ b : Fin k ↪ List (m n).Dart, ∀ j,
    b j ∈ triangleFrozen (m n) (N n) ∧
      J n j = ((((b j).length : ℕ) : ℝ) - 1) / ((n : ℝ) + 2)
  have he : ∀ᶠ n in atTop, E n := by
    have hh : ∀ᶠ n in atTop, ∀ j : Fin k, 0 < J n j ∧ clock n (t j) < T :=
      eventually_all.mpr fun j => ((hc (t j) (hdrop j)).2.eventually (Ioi_mem_nhds (hdrop j))).and
        ((hc (t j) (hdrop j)).1.eventually (Iio_mem_nhds (ht j)))
    filter_upwards [hh] with n hn
    have hN (j : Fin k) : ⌊((n + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * (clock n (t j) : ℝ)⌋₊ ≤ N n := by
      unfold N
      simp only [Nat.cast_add, Nat.cast_ofNat]
      exact Nat.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast (hn j).2.le)
        (Real.rpow_nonneg (by positivity) _))
    simpa only [E, J, Function.comp_apply, Nat.cast_add, Nat.cast_ofNat] using
      stoppedTrianglePerimeter_finite_frozen_drops (by omega : 0 < n + 2)
        ((clock n).injective.comp hti) hN (fun j => (hn j).1)
  let d (n : ℕ) (j : Fin k) := if hn : E n then ((Classical.choose hn) j).length else 0
  refine ⟨d, fun j => (hgap j).congr' ?_, ?_⟩
  · filter_upwards [he] with n hn
    dsimp only [d]
    rw [dite_eq_left hn, (Classical.choose_spec hn j).2, ← add_div, sub_add_cancel]
  · filter_upwards [he] with n hn
    refine ⟨Classical.choose hn, fun j => ⟨(Classical.choose_spec hn j).1, ?_⟩⟩
    dsimp only [d]
    rw [dite_eq_left hn]

/-- The selected frozen triangulations have the joint weighted endpoint volume
limit along the coupled perimeter paths. -/
theorem tendsto_frozen_triangle_volumeLaw {ρ : Measure ℝ} (hρ : IsPositiveStable (1 / 2) ρ)
    (m : ℕ → Triangulation)
    (hf : ∀ n, IsCadlag (stoppedTrianglePerimeter (n + 2) (m n)))
    {g : Path} (hg : IsCadlag g)
    (h : J1Tendsto (fun n => stoppedTrianglePerimeter (n + 2) (m n)) g)
    {k : ℕ} {t : Fin k → ℝ≥0} (hti : Function.Injective t) {T : ℝ≥0}
    (ht : ∀ j, t j < T) (hdrop : ∀ j, 0 < negJump g (t j)) :
    ∃ (d : ℕ → Fin k → ℕ) (P : ProbabilityMeasure ℝ),
      (P : Measure ℝ) = reciprocalBias ρ 1 ∧
      (∀ᶠ n in atTop, ∃ b : Fin k ↪ List (m n).Dart, ∀ j,
        b j ∈ triangleFrozen (m n) ⌊((n : ℝ) + 2) ^ (3 / 2 : ℝ) * (T : ℝ)⌋₊ ∧
          (b j).length = d n j) ∧
      Tendsto (fun n => weightedVolumeLaw
        (fun j => ((d n j : ℝ) / ((n : ℝ) + 2)) ^ (2 : ℝ))
        (fun j => normalizedTriangleVolume (d n j - 2))) atTop
        (𝓝 (weightedVolumeLaw (fun j => negJump g (t j) ^ (2 : ℝ)) (fun _ => P))) := by
  obtain ⟨d, hd, he⟩ :=
    tendsto_frozen_trianglePerimeters_of_finite_live_drops m hf hg h hti ht hdrop
  have hp (j : Fin k) : Tendsto (fun n => d n j) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    let a := negJump g (t j) / 2
    have ha : 0 < a := half_pos (hdrop j)
    have hlt : a < negJump g (t j) := by dsimp [a]; linarith [hdrop j]
    have hsmall : Tendsto (fun n : ℕ => (N : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, one_mul, mul_zero] using
        (show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) by
          convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1) using 1
          funext n
          dsimp only [Function.comp_apply]
          push_cast
          ring).const_mul (N : ℝ)
    filter_upwards [hsmall.eventually (Iio_mem_nhds ha), (hd j).eventually (Ioi_mem_nhds hlt)]
      with n h₁ h₂
    have hh := (div_lt_div_iff_of_pos_right (by positivity : 0 < (n : ℝ) + 2)).mp (h₁.trans h₂)
    exact le_of_lt (by exact_mod_cast hh)
  obtain ⟨P, hm, hP⟩ := tendsto_weighted_triangleVolumeLaw hρ hp
    (fun j => (hd j).rpow_const (Or.inl (hdrop j).ne'))
  exact ⟨d, P, hm, he, hP⟩

end GrowthFragmentationMartingales.C67
