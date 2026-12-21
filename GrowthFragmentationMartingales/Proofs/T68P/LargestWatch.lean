/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.DiskPerimeterLimit
public import GrowthFragmentationMartingales.Proofs.C67.VolumeMean
public import GrowthFragmentationMartingales.Proofs.P64.Area

/-!
Match finitely many live downward jumps of the largest watch with distinct
frozen holes. Use regular variation to convert their half-perimeters into
lower-root weights, then bound their sum by the projected disk volume.
-/

@[expose] public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68P

open C67

private theorem fDown_nonneg {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (k : ℕ) : 0 ≤ fDown q γ k := by
  have hγ := hq.2.2.1
  unfold fDown hDown
  positivity

theorem tendsto_fDown_ratio {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {d p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    {x : ℝ} (hx : 0 < x)
    (h : Tendsto (fun n => (d n : ℝ) / p n) atTop (𝓝 x)) :
    Tendsto (fun n => fDown q γ (d n) / fDown q γ (p n)) atTop (𝓝 (x ^ (θ + 1 / 2))) := by
  have hd : Tendsto d atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    have hpR : Tendsto (fun n => (p n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hp
    have hsmall : Tendsto (fun n => (N : ℝ) / p n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hpR
    filter_upwards [h.eventually (Ioi_mem_nhds (half_lt_self hx)),
      hsmall.eventually_lt_const (half_pos hx), hp.eventually_gt_atTop 0] with n hn hm hn'
    have hlt : (N : ℝ) < d n :=
      (div_lt_div_iff_of_pos_right (by exact_mod_cast hn')).mp (hm.trans hn)
    exact le_of_lt (by exact_mod_cast hlt)
  let a := θ + 1 / 2
  let scale := diskVolumeScale c γ θ
  let W (k : ℕ) := fDown q γ k / (scale * (k : ℝ) ^ a)
  have hW : Tendsto W atTop (𝓝 1) := tendsto_fDown_div_volumeScale hq
  have H : Tendsto (fun n => W (d n) / W (p n) * ((d n : ℝ) / p n) ^ a)
      atTop (𝓝 ((1 / 1 : ℝ) * x ^ a)) :=
    ((hW.comp hd).div (hW.comp hp) (one_ne_zero : (1 : ℝ) ≠ 0)).mul
      (h.rpow_const (Or.inl hx.ne'))
  rw [div_one, one_mul] at H
  refine H.congr' ?_
  filter_upwards [hp.eventually_gt_atTop 0, hd.eventually_gt_atTop 0] with n hpn hdn
  have hd' : 0 < (d n : ℝ) := by exact_mod_cast hdn
  have hp' : 0 < (p n : ℝ) := by exact_mod_cast hpn
  rw [Real.div_rpow hd'.le hp'.le]
  dsimp only [W]
  field_simp [(diskVolumeScale_pos hq).ne', (Real.rpow_pos_of_pos hd' a).ne',
    (Real.rpow_pos_of_pos hp' a).ne', (P63.fDown_pos hq hpn).ne']
  exact mul_div_cancel_right₀ _ (diskVolumeScale_pos hq).ne'

theorem sum_le_list_sum {ι : Type*} [Fintype ι] {α : Type*} (l : List α)
    (b : ι ↪ α) (hb : ∀ i, b i ∈ l) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ i, f (b i)) ≤ (l.map f).sum := by
  classical
  have hi (i : ι) : ∃ j : Fin l.length, l[j.val] = b i := by
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp (hb i)
    exact ⟨⟨j, hj⟩, he⟩
  choose e he using hi
  have hinj : Function.Injective e := by
    intro i j hij
    apply b.injective
    rw [← he i, ← he j, hij]
  have h := Finset.sum_le_sum_of_injOn (s := Finset.univ) (t := Finset.univ)
    (f := fun i => f (b i)) (g := fun j : Fin l.length => f l[j.val]) e hinj.injOn
    (Finset.subset_univ _) (fun i _ => (congrArg f (he i)).ge) (fun j _ _ => hf _)
  convert h using 1
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]

set_option maxHeartbeats 600000 in
/-- Every finite collection of live jumps contributes its lower-root power to the
liminf of the normalized projected volume at any horizon past those jumps. -/
theorem sum_live_jump_powers_le_liminf_areaMart
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm)
    (hA : ∀ (m : DiskPeelingPolicy.FiniteDisk) n,
      A.explore m.val n = ((diskLargestPolicy false).run m.val n).1)
    (m : ℕ → BMap) [∀ n, Finite (m n).Dart]
    (hf : ∀ n, IsCadlag (stoppedDiskPerimeter θ (n + 1) (m n)))
    {g : Path} (hg : IsCadlag g)
    (h : J1Tendsto (fun n => stoppedDiskPerimeter θ (n + 1) (m n)) g)
    {k : ℕ} {t : Fin k → ℝ≥0} (hti : Function.Injective t) {T : ℝ≥0}
    (ht : ∀ j, t j < T) (hdrop : ∀ j, 0 < negJump g (t j)) :
    (∑ j, ENNReal.ofReal (negJump g (t j) ^ (θ + 1 / 2))) ≤
      liminf (fun n : ℕ => ENNReal.ofReal
        (A.areaMart q γ ⌊((n : ℝ) + 1) ^ θ * (T : ℝ)⌋₊ (m n) / fDown q γ (n + 1))) atTop := by
  obtain ⟨d, hd, he⟩ := tendsto_frozen_halfPerimeters_of_finite_live_drops m hf hg h hti ht hdrop
  let p (n : ℕ) := n + 1
  let N (n : ℕ) := ⌊((n : ℝ) + 1) ^ θ * (T : ℝ)⌋₊
  let D (n : ℕ) := ENNReal.ofReal (A.areaMart q γ (N n) (m n) / fDown q γ (p n))
  let C (n : ℕ) := ENNReal.ofReal ((∑ j, fDown q γ (d n j)) / fDown q γ (p n))
  have hC : Tendsto C atTop (𝓝 (∑ j, ENNReal.ofReal (negJump g (t j) ^ (θ + 1 / 2)))) := by
    unfold C
    simp_rw [Finset.sum_div]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      Real.rpow_nonneg (hdrop j).le _)]
    refine (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_finsetSum _ fun j _ => ?_)
    exact tendsto_fDown_ratio hq (tendsto_add_atTop_nat 1) (hdrop j)
      (by simpa only [p, Nat.cast_add, Nat.cast_one] using hd j)
  rw [← hC.liminf_eq]
  refine liminf_le_liminf ?_ (hu := isCobounded_ge_of_top) (hv := isBounded_ge_of_bot)
  filter_upwards [he] with n ⟨b, hb⟩
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_
    (P63.fDown_pos hq (Nat.succ_pos n)).le)
  have hsum : (∑ j, fDown q γ (d n j)) ≤
      ((diskFrozen (m n) (N n)).map fun a => fDown q γ (a.length / 2)).sum := by
    calc
      _ = ∑ j : Fin k, fDown q γ ((b j).length / 2) :=
        Finset.sum_congr rfl fun j _ => congrArg (fDown q γ) (hb j).2.symm
      _ ≤ _ := sum_le_list_sum (diskFrozen (m n) (N n)) b (fun j => (hb j).1)
        (fun a : List (m n).Dart => fDown q γ (a.length / 2))
        (fun a => fDown_nonneg hq (a.length / 2))
  refine hsum.trans ?_
  unfold EdgePeelingAlgorithm.areaMart
  apply le_add_of_nonneg_of_le (Nat.cast_nonneg _)
  have hrun := hA ⟨m n, inferInstance⟩ (N n)
  change A.explore (m n) (N n) = ((diskLargestPolicy false).run (m n) (N n)).1 at hrun
  rw [hrun]
  unfold diskFrozen
  dsimp only
  split
  · exact le_rfl
  · apply List.Sublist.sum_le_sum ((List.eraseIdx_sublist _ _).map _)
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact fDown_nonneg hq _

/-- The area prediction at the later horizon dominates the whole power of the
live jumps through any earlier time in the limiting watch. -/
theorem jumpPowerSum_le_liminf_areaMart
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (A : EdgePeelingAlgorithm)
    (hA : ∀ (m : DiskPeelingPolicy.FiniteDisk) n,
      A.explore m.val n = ((diskLargestPolicy false).run m.val n).1)
    (m : ℕ → BMap) [∀ n, Finite (m n).Dart]
    (hf : ∀ n, IsCadlag (stoppedDiskPerimeter θ (n + 1) (m n)))
    {g : Path} (hg : IsCadlag g)
    (h : J1Tendsto (fun n => stoppedDiskPerimeter θ (n + 1) (m n)) g)
    {R T : ℝ≥0} (hRT : R < T) :
    jumpPowerSum g (θ + 1 / 2) R ≤
      liminf (fun n : ℕ => ENNReal.ofReal
        (A.areaMart q γ ⌊((n : ℝ) + 1) ^ θ * (T : ℝ)⌋₊ (m n) / fDown q γ (n + 1))) atTop := by
  classical
  unfold jumpPowerSum
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let v := s.filter (fun t : ℝ≥0 => 0 < t ∧ (t : ℝ≥0∞) ≤ R ∧ 0 < negJump g t)
  rw [← Finset.sum_filter]
  let e := (Fintype.equivFin v).symm
  have he (j : Fin (Fintype.card v)) := (Finset.mem_filter.mp (e j).2).2
  have H := sum_live_jump_powers_le_liminf_areaMart hq A hA m hf hg h
    (t := fun j => (e j).val) (Subtype.val_injective.comp e.injective)
    (fun j => (ENNReal.coe_le_coe.mp (he j).2.1).trans_lt hRT) (fun j => (he j).2.2)
  rw [← Finset.sum_coe_sort v]
  exact ((Fintype.sum_equiv e _ _ fun _ => rfl).symm.le).trans H

end GrowthFragmentationMartingales.T68P
