/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedSplitMatching
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedCutoffExit

public section

open Filter Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped NNReal ENNReal Topology Classical

namespace GrowthFragmentationMartingales.T68W

open T68 T68R P66

/-- At a matched jump across the cutoff, a positive tagged daughter below
the cutoff leaves the address to the surviving ordinary daughter. The
ordinary daughter's size converges to the tagged drop. -/
theorem eventually_tagged_freeze_switch_of_mass_limits {A : EdgePeelingAlgorithm}
    {m : ℕ → BMap} (hm : ∀ i, HasFiniteApproximants (m i))
    {mark : ∀ i, List (m i).Dart → Prop}
    {n cutoff ℓ : ℕ → ℕ} (T : ∀ i, FrontierMark A (m i) (mark i) (n i+1))
    {d : ∀ i, (m i).Dart}
    (hℓ : ∀ i, 0 < ℓ i) (hℓInf : Tendsto ℓ atTop atTop)
    (hd : ∀ i, A.next (m i) (A.explore (m i) (n i)) = some (d i))
    (hdmem : ∀ i, d i ∈ (T i).hole (n i))
    {threshold tag side : ℝ} (htagPos : 0 < tag) (htagCut : tag < threshold)
    (hsideCut : threshold < side)
    (hcut : Tendsto (fun i => (cutoff i : ℝ) / ℓ i) atTop (𝓝 threshold)) :
    let mass (i : ℕ) (h : List (m i).Dart) := (h.length : ℝ) / 2 / ℓ i
    Tendsto (fun i => mass i ((T i).hole (n i+1))) atTop (𝓝 tag) →
    Tendsto (fun i => mass i ((T i).hole (n i)) - mass i ((T i).hole (n i+1))) atTop (𝓝 side) →
    ∃ B : ∀ i, List (m i).Dart, Tendsto (fun i => mass i (B i)) atTop (𝓝 side) ∧
      ∀ᶠ i in atTop, ¬ mark i (B i) ∧ cutoff i < (B i).length / 2 ∧
        ∀ u, ((T i).hole (n i), some u) ∈ retainedAddresses A (m i) (cutoff i) (n i) →
          (B i, some u) ∈ retainedAddresses A (m i) (cutoff i) (n i+1) ∧
            ((T i).hole (n i+1), none) ∈ retainedAddresses A (m i) (cutoff i) (n i+1) := by
  intro mass htag hdrop
  have hz (x : ℝ) : Tendsto (fun i => x / ℓ i) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat x).comp hℓInf
  have hcut' : Tendsto (fun i => ((cutoff i : ℝ) + 1) / ℓ i) atTop (𝓝 threshold) := by
    simpa only [add_div, add_zero] using hcut.add (hz 1)
  have hdrop' := hdrop.sub (hz 1)
  have hsPos : 0 < side := htagPos.trans (htagCut.trans hsideCut)
  have hP : ∀ᶠ i in atTop, ∃ b c,
      peelHole (A.explore (m i) (n i)).faces (d i) (after (d i) ((T i).hole (n i))) = [b,c] := by
    filter_upwards [(hz 1).eventually_lt htag htagPos, (hz 2).eventually_lt hdrop hsPos] with i ht hs
    have hl : (0 : ℝ) < ℓ i := Nat.cast_pos.mpr (hℓ i)
    dsimp only [mass] at ht hs
    rw [← sub_div] at hs
    have ht' := (div_lt_div_iff_of_pos_right hl).mp ht
    have hs' := (div_lt_div_iff_of_pos_right hl).mp hs
    have hpost : 2 < ((T i).hole (n i+1)).length := by exact_mod_cast (show (2 : ℝ) < (((T i).hole (n i+1)).length : ℝ) by linarith)
    have hlen : ((T i).hole (n i+1)).length + 4 < ((T i).hole (n i)).length := by
      exact_mod_cast (show (((T i).hole (n i+1)).length : ℝ) + 4 < (((T i).hole (n i)).length : ℝ) by linarith)
    obtain ⟨b,c,hbc,_,_⟩ := tagged_peel_retained_split_of_drop (hm i) (T i) (hd i) (hdmem i)
      (cutoff := 0) (by omega) (by omega)
    exact ⟨b,c,hbc⟩
  let B (i : ℕ) : List (m i).Dart := if hi : ∃ b c,
      peelHole (A.explore (m i) (n i)).faces (d i) (after (d i) ((T i).hole (n i))) = [b,c]
    then if (T i).hole (n i+1) = hi.choose then hi.choose_spec.choose else hi.choose
    else []
  have hB (i) (hi : ∃ b c,
      peelHole (A.explore (m i) (n i)).faces (d i) (after (d i) ((T i).hole (n i))) = [b,c]) :
      mass i (B i) = mass i ((T i).hole (n i)) - mass i ((T i).hole (n i+1)) - (1 : ℝ) / ℓ i := by
    have H := tagged_split_side_length (T i) (hd i) (hdmem i) hi.choose_spec.choose_spec
    have HR : (((T i).hole (n i+1)).length : ℝ) + ((B i).length : ℝ) + 2 =
        (((T i).hole (n i)).length : ℝ) := by
      exact_mod_cast (show ((T i).hole (n i+1)).length + (B i).length + 2 =
        ((T i).hole (n i)).length by simpa only [B, dite_eq_left hi] using H)
    dsimp only [mass]
    field_simp [Nat.ne_of_gt (hℓ i)]
    linarith
  have hmass : Tendsto (fun i => mass i (B i)) atTop (𝓝 side) := by
    apply (show Tendsto _ atTop (𝓝 side) by simpa only [sub_zero] using hdrop').congr'
    exact hP.mono fun i hi => (hB i hi).symm
  refine ⟨B,hmass,?_⟩
  filter_upwards [hP, htag.eventually_lt hcut htagCut, hcut'.eventually_lt hmass hsideCut] with i hi ht hs
  have hl : (0 : ℝ) < ℓ i := Nat.cast_pos.mpr (hℓ i)
  dsimp only [mass] at ht hs
  have ht' := (div_lt_div_iff_of_pos_right hl).mp ht
  have hs' := (div_lt_div_iff_of_pos_right hl).mp hs
  have ht'' : ((T i).hole (n i+1)).length ≤ 2 * cutoff i := by
    exact_mod_cast (show (((T i).hole (n i+1)).length : ℝ) ≤ 2 * cutoff i by linarith)
  have hs'' : 2 * (cutoff i+1) < (B i).length := by
    exact_mod_cast (show (2 : ℝ) * ((cutoff i : ℝ)+1) < (B i).length by linarith)
  have hside : cutoff i < (B i).length / 2 := by omega
  have htag' : ((T i).hole (n i+1)).length / 2 ≤ cutoff i := by omega
  have hb : B i ∈ (A.explore (m i) (n i+1)).holes := by
    rw [EdgePeelingAlgorithm.explore, hd]
    apply List.mem_flatMap.mpr
    refine ⟨(T i).hole (n i), (T i).mem _ (Nat.le_succ _), ?_⟩
    rw [ite_eq_left (hdmem i), hi.choose_spec.choose_spec]
    by_cases h : (T i).hole (n i+1) = hi.choose <;> simp [B, hi, h]
  refine ⟨fun h => ?_, hside, fun u hu => ?_⟩
  · have he := (T i).unique _ le_rfl _ hb h
    rw [he] at hside
    omega
  · have H := retained_side_inherits_address_when_tag_is_frozen (T i) (hd i) (hdmem i) hu
      hi.choose_spec.choose_spec htag'
    simpa only [B, dite_eq_left hi] using H (by simpa only [B, dite_eq_left hi] using hside)

end GrowthFragmentationMartingales.T68W
