/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.DiskStopped
public import GrowthFragmentationMartingales.Proofs.C67.FiniteHorizon
public import GrowthFragmentationMartingales.Proofs.C67.MovingVolume
public import GrowthFragmentationMartingales.Proofs.C67.DiscreteDrops
public import GrowthFragmentationMartingales.Proofs.P64.Volume
public import PlanarMapsGrowthFragmentations.Proofs.Theorem1Core

@[expose] public section

open MeasureTheory Filter Topology Set PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.C67

/-- The rescaled path is computed from the same stopped exploration
whose frontier contains the discarded fillings. -/
noncomputable def stoppedDiskPerimeter (θ : ℝ) (p : ℕ) (m : BMap) : Path :=
  fun t => (((diskLargestActive false m ⌊(p : ℝ) ^ θ * t⌋₊).map List.length).getD 0 / 2 : ℕ) /
    (p : ℝ)

/-- Proposition 6.6 gives the perimeter limit for the actual largest-only
stopped exploration, by replaying that path in an exhaustive algorithm. -/
theorem tendstoInLaw_stoppedDiskPerimeter (h66 : Proposition6_6)
    {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {cL cp cm : Characteristics} (hL : IsKappaThetaCell θ cL)
    (hp : cp.IsShiftOf cL (θ + 3 / 2)) (hm : cm.IsShiftOf cL (θ + 1 / 2))
    {Ω Ωp Ωm : Type} [MeasurableSpace Ω] [MeasurableSpace Ωp] [MeasurableSpace Ωm]
    {μ : Measure Ω} {μp : Measure Ωp} {μm : Measure Ωm}
    {ξ : Ω → Path} {ηp : Ωp → Path} {ηm : Ωm → Path}
    {ζ : Ω → ℝ≥0∞} {ζp : Ωp → ℝ≥0∞} {ζm : Ωm → ℝ≥0∞}
    (hξ : IsDriver cL ξ ζ μ) (hηp : IsDriver cp ηp ζp μp) (hηm : IsDriver cm ηm ζm μm) :
    TendstoInLaw atTop (boltzmannLaw q) (stoppedDiskPerimeter θ) μ
      (fun w t => cellProcess (-θ) 1 (ξ w) (ζ w) (Real.toNNReal (cq c θ * t))) := by
  obtain ⟨A, hA, htrace⟩ := exists_exhaustive_diskLargest
  have hh := (h66 q c γ θ hq cL hL cp cm hp hm A hA Ω μ ξ ζ hξ
    Ωp μp ηp ζp hηp Ωm μm ηm ζm hηm).2.1
  apply Theorem1Node.TendstoInLaw.congr_ae hh _ (Eventually.of_forall fun _ => rfl)
  intro p
  filter_upwards [P64.ae_finiteDart_boltzmannLaw q p] with m hm
  funext t
  unfold stoppedDiskPerimeter EdgePeelingAlgorithm.perimLargest EdgePeelingAlgorithm.distHalfPerim
  rw [htrace ⟨m, hm⟩]

/-- A live drop above the lattice mesh of the rescaled stopped path is a
discarded hole. At any horizon past the drop the hole is still frozen. -/
theorem stoppedDiskPerimeter_frozen_birth {m : BMap} [Finite m.Dart] {p : ℕ} (hp : 0 < p)
    {θ : ℝ} {t : ℝ≥0} {N : ℕ} (hN : ⌊(p : ℝ) ^ θ * (t : ℝ)⌋₊ ≤ N)
    (ht : 1 / (p : ℝ) < negJump (stoppedDiskPerimeter θ p m) t) :
    ∃ i : ℕ, (p : ℝ) ^ θ * (t : ℝ) = (i : ℝ) + 1 ∧ i + 1 ≤ N ∧
      ∃ b ∈ diskFrozen m (i + 1), b ∉ diskFrozen m i ∧
        negJump (stoppedDiskPerimeter θ p m) t = ((b.length / 2 : ℕ) + 1 : ℝ) / p := by
  let L (n : ℕ) : ℕ := ((diskLargestActive false m n).map List.length).getD 0 / 2
  let v : ℝ := (p : ℝ) ^ θ
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hv : 0 < v := Real.rpow_pos_of_pos hpR _
  have hpos : 0 < negJump (stoppedDiskPerimeter θ p m) t :=
    (one_div_pos.mpr hpR).trans ht
  change 0 < negJump (fun s => (L ⌊v * (s : ℝ)⌋₊ : ℝ) / p) t at hpos
  obtain ⟨i, hi, hi', hd⟩ := live_drop_on_grid (fun j => (L j : ℝ) / p) hv hpos
  change negJump (stoppedDiskPerimeter θ p m) t = _ at hd
  have hLt : L (i + 1) + 1 < L i := by
    rw [hd, ← sub_div, lt_div_iff₀ hpR, div_mul_cancel₀ _ hpR.ne'] at ht
    have hh : (L (i + 1) : ℝ) + 1 < (L i : ℝ) := by linarith
    exact_mod_cast hh
  have hN' : i + 1 ≤ N := by
    change ⌊v * (t : ℝ)⌋₊ ≤ N at hN
    have hh : v * (t : ℝ) = ((i + 1 : ℕ) : ℝ) := by simpa only [Nat.cast_succ] using hi
    simpa only [hh, Nat.floor_natCast] using hN
  rcases hc : diskLargestActive false m i with _ | c
  · have hz : L i = 0 := by simp [L, hc]
    omega
  · rcases hb : diskLargestActive false m (i + 1) with _ | b
    · simp [L, hb] at hi'
    · have hdrop : b.length / 2 + 1 < c.length / 2 := by simpa [L, hc, hb] using hLt
      obtain ⟨a, ha, hafresh, he⟩ := diskFrozen_has_new_live_drop hc hb hdrop
      refine ⟨i, hi, hN', a, ha, hafresh, ?_⟩
      simp only [L, hc, hb, Option.map_some, Option.getD_some] at hd
      rw [hd, he]
      push_cast
      ring

/-- Finite distinct live drops of the stopped perimeter path give distinct
frozen holes in a common closed disk frontier. -/
theorem stoppedDiskPerimeter_finite_frozen_drops {m : BMap} [Finite m.Dart] {p : ℕ} (hp : 0 < p)
    {θ : ℝ} {k N : ℕ} {t : Fin k → ℝ≥0} (hti : Function.Injective t)
    (hN : ∀ j, ⌊(p : ℝ) ^ θ * (t j : ℝ)⌋₊ ≤ N)
    (hdrop : ∀ j, 1 / (p : ℝ) < negJump (stoppedDiskPerimeter θ p m) (t j)) :
    ∃ b : Fin k ↪ List m.Dart, ∀ j, b j ∈ diskFrozen m N ∧
      negJump (stoppedDiskPerimeter θ p m) (t j) = (((b j).length / 2 : ℕ) + 1 : ℝ) / p := by
  classical
  have he (j : Fin k) := stoppedDiskPerimeter_frozen_birth hp (hN j) (hdrop j)
  choose i hi hN' b hb hfresh hsize using he
  have hv : 0 < (p : ℝ) ^ θ := Real.rpow_pos_of_pos (by exact_mod_cast hp) _
  have hii : Function.Injective i := by
    intro j l hjl
    apply hti
    apply NNReal.coe_injective
    apply mul_left_cancel₀ hv.ne'
    rw [hi j, hi l, hjl]
  have hbi : Function.Injective b := by
    intro j l hl
    have hne {j l : Fin k} (hjl : i j < i l) (heq : b j = b l) : False :=
      hfresh l (heq ▸ (diskFrozen_sublist m hjl).subset (hb j))
    rcases lt_trichotomy (i j) (i l) with hl' | hl' | hl'
    · exact (hne hl' hl).elim
    · exact hii hl'
    · exact (hne hl' hl.symm).elim
  exact ⟨⟨b, hbi⟩, fun j => ⟨(diskFrozen_sublist m (hN' j)).subset (hb j), hsize j⟩⟩

/-- On a coupled sequence, a finite family of live limit drops strictly
before the horizon is matched by distinct frozen holes of converging
scaled half-perimeters. -/
theorem tendsto_frozen_halfPerimeters_of_finite_live_drops {θ : ℝ} (m : ℕ → BMap)
    [∀ n, Finite (m n).Dart]
    (hf : ∀ n, IsCadlag (stoppedDiskPerimeter θ (n + 1) (m n)))
    {g : Path} (hg : IsCadlag g)
    (h : J1Tendsto (fun n => stoppedDiskPerimeter θ (n + 1) (m n)) g)
    {k : ℕ} {t : Fin k → ℝ≥0} (hti : Function.Injective t) {T : ℝ≥0}
    (ht : ∀ j, t j < T) (hdrop : ∀ j, 0 < negJump g (t j)) :
    ∃ d : ℕ → Fin k → ℕ,
      (∀ j, Tendsto (fun n => (d n j : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (negJump g (t j)))) ∧
      ∀ᶠ n in atTop, ∃ b : Fin k ↪ List (m n).Dart, ∀ j,
        b j ∈ diskFrozen (m n) ⌊((n : ℝ) + 1) ^ θ * (T : ℝ)⌋₊ ∧ (b j).length / 2 = d n j := by
  classical
  obtain ⟨clock, hc⟩ := exists_align_live_drops hf hg h
  let J (n : ℕ) (j : Fin k) := negJump (stoppedDiskPerimeter θ (n + 1) (m n)) (clock n (t j))
  let N (n : ℕ) := ⌊((n : ℝ) + 1) ^ θ * (T : ℝ)⌋₊
  have hsmall : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hgap (j : Fin k) : Tendsto (fun n => J n j - 1 / ((n : ℝ) + 1)) atTop
      (𝓝 (negJump g (t j))) := by
    simpa only [sub_zero] using (hc (t j) (hdrop j)).2.sub hsmall
  let E (n : ℕ) : Prop := ∃ b : Fin k ↪ List (m n).Dart, ∀ j,
    b j ∈ diskFrozen (m n) (N n) ∧
      J n j = ((((b j).length / 2 : ℕ) : ℝ) + 1) / ((n : ℝ) + 1)
  have he : ∀ᶠ n in atTop, E n := by
    have hh : ∀ᶠ n in atTop, ∀ j : Fin k, 0 < J n j - 1 / ((n : ℝ) + 1) ∧ clock n (t j) < T := by
      exact eventually_all.mpr fun j =>
        ((hgap j).eventually (Ioi_mem_nhds (hdrop j))).and
          ((hc (t j) (hdrop j)).1.eventually (Iio_mem_nhds (ht j)))
    filter_upwards [hh] with n hn
    have hN (j : Fin k) : ⌊((n + 1 : ℕ) : ℝ) ^ θ * (clock n (t j) : ℝ)⌋₊ ≤ N n := by
      unfold N
      simp only [Nat.cast_add, Nat.cast_one]
      exact Nat.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast (hn j).2.le)
        (Real.rpow_nonneg (by positivity) _))
    have hlarge (j : Fin k) : 1 / ((n + 1 : ℕ) : ℝ) < J n j := by
      simp only [Nat.cast_add, Nat.cast_one]
      exact sub_pos.mp (hn j).1
    simpa only [E, J, Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using
      stoppedDiskPerimeter_finite_frozen_drops (Nat.succ_pos n) ((clock n).injective.comp hti) hN hlarge
  let d (n : ℕ) (j : Fin k) := if hn : E n then ((Classical.choose hn) j).length / 2 else 0
  refine ⟨d, fun j => (hgap j).congr' ?_, ?_⟩
  · filter_upwards [he] with n hn
    dsimp only [d]
    rw [dite_eq_left hn]
    conv_lhs => rw [(Classical.choose_spec hn j).2, add_div, add_sub_cancel_right]
  · filter_upwards [he] with n hn
    refine ⟨Classical.choose hn, fun j => ⟨(Classical.choose_spec hn j).1, ?_⟩⟩
    dsimp only [d]
    rw [dite_eq_left hn]

/-- The independent fillings matched to a finite family of live drops
have the weighted stable volume limit along each coupled path. -/
theorem tendsto_frozen_disk_volumeLaw {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ρ : Measure ℝ} (hρ : IsPositiveStable (1 / (θ + 1 / 2)) ρ)
    (m : ℕ → BMap) [∀ n, Finite (m n).Dart]
    (hf : ∀ n, IsCadlag (stoppedDiskPerimeter θ (n + 1) (m n)))
    {g : Path} (hg : IsCadlag g)
    (h : J1Tendsto (fun n => stoppedDiskPerimeter θ (n + 1) (m n)) g)
    {k : ℕ} {t : Fin k → ℝ≥0} (hti : Function.Injective t) {T : ℝ≥0}
    (ht : ∀ j, t j < T) (hdrop : ∀ j, 0 < negJump g (t j)) :
    ∃ (d : ℕ → Fin k → ℕ) (P : ProbabilityMeasure ℝ),
      (P : Measure ℝ) = reciprocalBias ρ 1 ∧
      (∀ᶠ n in atTop, ∃ b : Fin k ↪ List (m n).Dart, ∀ j,
        b j ∈ diskFrozen (m n) ⌊((n : ℝ) + 1) ^ θ * (T : ℝ)⌋₊ ∧ (b j).length / 2 = d n j) ∧
      Tendsto (fun n => weightedVolumeLaw
        (fun j => ((d n j : ℝ) / ((n : ℝ) + 1)) ^ (θ + 1 / 2))
        (fun j => normalizedVolume hq (d n j - 1))) atTop
        (𝓝 (weightedVolumeLaw (fun j => negJump g (t j) ^ (θ + 1 / 2)) (fun _ => P))) := by
  obtain ⟨d, hd, he⟩ := tendsto_frozen_halfPerimeters_of_finite_live_drops m hf hg h hti ht hdrop
  have hp (j : Fin k) : Tendsto (fun n => d n j) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    let a := negJump g (t j) / 2
    have ha : 0 < a := half_pos (hdrop j)
    have hlt : a < negJump g (t j) := by dsimp [a]; linarith [hdrop j]
    have hsmall : Tendsto (fun n : ℕ => (N : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, one_mul, mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (N : ℝ)
    filter_upwards [hsmall.eventually (Iio_mem_nhds ha), (hd j).eventually (Ioi_mem_nhds hlt)]
      with n h₁ h₂
    have hh := (div_lt_div_iff_of_pos_right (by positivity : 0 < (n : ℝ) + 1)).mp (h₁.trans h₂)
    exact le_of_lt (by exact_mod_cast hh)
  obtain ⟨P, hm, hP⟩ := tendsto_weighted_diskVolumeLaw hq hρ hp
    (fun j => (hd j).rpow_const (Or.inl (hdrop j).ne'))
  exact ⟨d, P, hm, he, hP⟩

end GrowthFragmentationMartingales.C67
