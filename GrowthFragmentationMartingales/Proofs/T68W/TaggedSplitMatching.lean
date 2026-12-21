/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.TaggedLawReadout
public import GrowthFragmentationMartingales.Proofs.T68W.TaggedWatchReadout
public import GrowthFragmentationMartingales.Proofs.T68R.BirthClock

public section

open Filter Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open PlanarMapsGrowthFragmentations.K4InverseSampling
open GrowthFragmentationMartingales.P63 WithHoles
open scoped NNReal ENNReal Topology Classical

namespace GrowthFragmentationMartingales.T68W

open T68 T68R P66

/-- At matched tagged splits, convergence of the post-split mass and
the tagged drop determines the actual next address. The side mass in
the map differs from the tagged drop by the cost of the glued edge. -/
theorem eventually_tagged_retained_split_address {A : EdgePeelingAlgorithm}
    {m : ℕ → BMap} {mark : ∀ i, List (m i).Dart → Prop}
    {n cutoff ℓ : ℕ → ℕ} (T : ∀ i, FrontierMark A (m i) (mark i) (n i+1))
    {d : ∀ i, (m i).Dart} {b c : ∀ i, List (m i).Dart}
    (hℓ : ∀ i, 0 < ℓ i) (hℓInf : Tendsto ℓ atTop atTop)
    (hd : ∀ i, A.next (m i) (A.explore (m i) (n i)) = some (d i))
    (hdmem : ∀ i, d i ∈ (T i).hole (n i))
    (hbc : ∀ i, peelHole (A.explore (m i) (n i)).faces (d i)
      (after (d i) ((T i).hole (n i))) = [b i,c i])
    (hret : ∀ i, cutoff i < (b i).length / 2 ∧ cutoff i < (c i).length / 2)
    {tag side : ℝ} {switched : Bool} (hgap : tag ≠ side)
    (hbit : decide (tag < side) = switched) :
    let mass (i : ℕ) (h : List (m i).Dart) := (h.length : ℝ) / 2 / ℓ i
    Tendsto (fun i => mass i ((T i).hole (n i+1))) atTop (𝓝 tag) →
    Tendsto (fun i => mass i ((T i).hole (n i)) - mass i ((T i).hole (n i+1))) atTop (𝓝 side) →
    ∀ᶠ i in atTop, ∀ u, ((T i).hole (n i),some u) ∈ retainedAddresses A (m i) (cutoff i) (n i) →
      ((T i).hole (n i+1),some (u ++ [switched])) ∈ retainedAddresses A (m i) (cutoff i) (n i+1) := by
  intro mass htag hdrop
  let other i := if (T i).hole (n i+1) = b i then c i else b i
  have he (i : ℕ) : mass i (other i) =
      mass i ((T i).hole (n i)) - mass i ((T i).hole (n i+1)) - (1 : ℝ) / ℓ i := by
    have H := tagged_split_side_length (T i) (hd i) (hdmem i) (hbc i)
    change ((T i).hole (n i+1)).length + (other i).length + 2 = ((T i).hole (n i)).length at H
    have HR : (((T i).hole (n i+1)).length : ℝ) + ((other i).length : ℝ) + 2 =
        (((T i).hole (n i)).length : ℝ) := by exact_mod_cast H
    dsimp only [mass]
    field_simp [Nat.ne_of_gt (hℓ i)]
    linarith
  have hz : Tendsto (fun i => (1 : ℝ) / ℓ i) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hℓInf
  have hother : Tendsto (fun i => mass i (other i)) atTop (𝓝 side) := by
    simpa only [he,sub_zero] using hdrop.sub hz
  have H : ∀ᶠ i in atTop,
      decide (mass i ((T i).hole (n i+1)) < mass i (other i)) = switched ∧
      mass i ((T i).hole (n i+1)) ≠ mass i (other i) := by
    rcases lt_or_gt_of_ne hgap with h | h
    · rw [decide_eq_true h] at hbit
      exact (htag.eventually_lt hother h).mono fun _ hi => ⟨(decide_eq_true hi).trans hbit,hi.ne⟩
    · rw [decide_eq_false h.not_gt] at hbit
      exact (hother.eventually_lt htag h).mono fun _ hi => ⟨(decide_eq_false hi.not_gt).trans hbit,hi.ne'⟩
  filter_upwards [H] with i ⟨hi,hneq⟩
  intro u hu
  have hcompare : mass i ((T i).hole (n i+1)) < mass i (other i) ↔
      ((T i).hole (n i+1)).length < (other i).length := by
    have hpos : (0 : ℝ) < ℓ i := Nat.cast_pos.mpr (hℓ i)
    dsimp only [mass]
    rw [div_lt_div_iff_of_pos_right hpos,div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2),
      Nat.cast_lt]
  have hchild := (T i).child_after_hit le_rfl (hdmem i) (hd i)
  rw [hbc i] at hchild
  have hchild' : (T i).hole (n i+1) = b i ∨ (T i).hole (n i+1) = c i := by simpa using hchild
  have hAddr := tagged_retained_split_bit (T i) (hd i) (hdmem i) hu (hbc i) (hret i).1 (hret i).2
  simp only [hcompare] at hi
  dsimp only at hAddr
  by_cases hb : (T i).hole (n i+1) = b i
  · have hh : decide ((b i).length < (c i).length) = switched := by
      simpa only [other,hb,ite_true] using hi
    rwa [ite_eq_left hb,hh] at hAddr
  · have hc := hchild'.resolve_left hb
    have hne : (b i).length ≠ (c i).length := by
      intro heq
      apply hneq
      dsimp only [mass,other]
      rw [ite_eq_right hb,hc,heq]
    have hlt := lt_or_gt_of_ne hne
    have hcb : c i ≠ b i := fun h => hb (hc.trans h)
    have hh : (!decide ((b i).length < (c i).length)) = switched := by
      have H' : decide ((c i).length < (b i).length) = switched := by
        simpa only [other,hc,hcb,ite_false] using hi
      rcases hlt with hm | hm
      · simpa only [decide_eq_true hm,Bool.not_true,decide_eq_false hm.not_gt] using H'
      · simpa only [decide_eq_false hm.not_gt,Bool.not_false,decide_eq_true hm] using H'
    rwa [ite_eq_right hb,hh] at hAddr

/-- Two limiting masses strictly above the cutoff force genuine
retained splits in the maps and match their tagged address extension. -/
theorem eventually_tagged_retained_split_address_of_mass_limits {A : EdgePeelingAlgorithm}
    {m : ℕ → BMap} (hm : ∀ i, HasFiniteApproximants (m i))
    {mark : ∀ i, List (m i).Dart → Prop}
    {n cutoff ℓ : ℕ → ℕ} (T : ∀ i, FrontierMark A (m i) (mark i) (n i+1))
    {d : ∀ i, (m i).Dart}
    (hℓ : ∀ i, 0 < ℓ i) (hℓInf : Tendsto ℓ atTop atTop)
    (hd : ∀ i, A.next (m i) (A.explore (m i) (n i)) = some (d i))
    (hdmem : ∀ i, d i ∈ (T i).hole (n i))
    {threshold tag side : ℝ} {switched : Bool} (hgap : tag ≠ side)
    (hbit : decide (tag < side) = switched)
    (hcut : Tendsto (fun i => (cutoff i : ℝ) / ℓ i) atTop (𝓝 threshold))
    (htagCut : threshold < tag) (hsideCut : threshold < side) :
    let mass (i : ℕ) (h : List (m i).Dart) := (h.length : ℝ) / 2 / ℓ i
    Tendsto (fun i => mass i ((T i).hole (n i+1))) atTop (𝓝 tag) →
    Tendsto (fun i => mass i ((T i).hole (n i)) - mass i ((T i).hole (n i+1))) atTop (𝓝 side) →
    ∀ᶠ i in atTop,
      (∃ b c, peelHole (A.explore (m i) (n i)).faces (d i)
        (after (d i) ((T i).hole (n i))) = [b,c] ∧
        cutoff i < b.length / 2 ∧ cutoff i < c.length / 2) ∧
      ∀ u, ((T i).hole (n i),some u) ∈ retainedAddresses A (m i) (cutoff i) (n i) →
        ((T i).hole (n i+1),some (u ++ [switched])) ∈ retainedAddresses A (m i) (cutoff i) (n i+1) := by
  intro mass htag hdrop
  have hcut' (r : ℝ) : Tendsto (fun i => ((cutoff i : ℝ) + r) / ℓ i) atTop (𝓝 threshold) := by
    have H := (tendsto_const_div_atTop_nhds_zero_nat r).comp hℓInf
    simpa only [add_div,add_zero,Function.comp_def] using hcut.add H
  have H : ∀ᶠ i in atTop, ∃ b c,
      peelHole (A.explore (m i) (n i)).faces (d i) (after (d i) ((T i).hole (n i))) = [b,c] ∧
      cutoff i < b.length / 2 ∧ cutoff i < c.length / 2 := by
    filter_upwards [(hcut' 1).eventually_lt htag htagCut,(hcut' 2).eventually_lt hdrop hsideCut]
      with i ht hs
    have hpos : (0 : ℝ) < ℓ i := Nat.cast_pos.mpr (hℓ i)
    dsimp only [mass] at ht hs
    rw [← sub_div] at hs
    have ht' := (div_lt_div_iff_of_pos_right hpos).mp ht
    have hs' := (div_lt_div_iff_of_pos_right hpos).mp hs
    have hpost : 2 * (cutoff i + 1) < ((T i).hole (n i+1)).length := by
      exact_mod_cast (show (2 : ℝ) * ((cutoff i : ℝ) + 1) < ((T i).hole (n i+1)).length by linarith)
    have hlen : ((T i).hole (n i+1)).length + 2 * cutoff i + 4 < ((T i).hole (n i)).length := by
      exact_mod_cast (show (((T i).hole (n i+1)).length : ℝ) + 2 * cutoff i + 4 <
        ((T i).hole (n i)).length by linarith)
    exact tagged_peel_retained_split_of_drop (hm i) (T i) (hd i) (hdmem i) (by omega) (by omega)
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  let k (i : ℕ) := i + N
  have hk (i : ℕ) : N ≤ k i := Nat.le_add_left _ _
  have hki : Tendsto k atTop atTop := tendsto_add_atTop_nat N
  choose b c hbc hb hc using fun i => hN (k i) (hk i)
  have hh := eventually_tagged_retained_split_address (fun i => T (k i)) (fun i => hℓ (k i))
    (hℓInf.comp hki) (fun i => hd (k i)) (fun i => hdmem (k i))
    hbc (fun i => ⟨hb i,hc i⟩) hgap hbit (htag.comp hki) (hdrop.comp hki)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hh
  refine eventually_atTop.mpr ⟨M + N,fun i hi => ⟨hN i (by omega),?_⟩⟩
  have h := hM (i-N) (by omega)
  have he : k (i-N) = i := Nat.sub_add_cancel (by omega)
  let Q (j : ℕ) : Prop := ∀ u, ((T j).hole (n j),some u) ∈
    retainedAddresses A (m j) (cutoff j) (n j) →
    ((T j).hole (n j+1),some (u ++ [switched])) ∈ retainedAddresses A (m j) (cutoff j) (n j+1)
  change Q (k (i-N)) at h
  exact he ▸ h

/-- A positive jump of the tagged limit aligns with an actual peel on the
full mesh. The post-peel mass and the drop converge at that same index. -/
theorem tendsto_tagged_mesh_jump_pair {a : ℕ → ℝ≥0}
    (ha : ∀ᶠ i in atTop, 0 < a i) {u : ℕ → ℕ → ℝ} {g : Path} (hg : IsCadlag g)
    {align : ℕ → ℝ≥0 ≃o ℝ≥0} {t : ℝ≥0} (ht : 0 < t) (hd : 0 < drop g t)
    (hu : TendstoUniformlyOn (fun i s => meshPath (a i) (u i) (align i s)) g atTop (Set.Iic t)) :
    let k i := ⌈a i * align i t⌉₊
    (∀ᶠ i in atTop, ⌊a i * align i t⌋₊ = k i) ∧
    Tendsto (fun i => (u i (k i),u i (k i-1) - u i (k i))) atTop (𝓝 (g t, drop g t)) := by
  intro k
  have hd' : Tendsto (fun i => drop (meshPath (a i) (u i)) (align i t)) atTop (𝓝 (drop g t)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (ε / 4) (by positivity)] with i hi
    rw [Real.dist_eq]
    exact (K11RankedJumps.aligned_drop_dist_le
      (K4Clocks.isCadlag_natFloorPath (a i : ℝ) (a i).2 (u i)) hg (align i) le_rfl
      (ε := ε / 4) (fun s hs => by rw [dist_comm]; exact (hi s hs).le)).trans_lt (by linarith)
  have hgrid : ∀ᶠ i in atTop, ⌊a i * align i t⌋₊ = k i := by
    filter_upwards [ha,hd'.eventually_const_lt hd] with i hai hp
    have htime : 0 < align i t := zero_le.trans_lt ((align i).strictMono ht)
    have hleft := leftLim_meshPath hai htime (u i)
    by_contra hne
    have hfloor : ⌊a i * align i t⌋₊ ≤ k i := Nat.floor_le_ceil _
    have hf := Nat.lt_floor_add_one (a i * align i t)
    have hle : k i ≤ ⌊a i * align i t⌋₊ + 1 := by
      dsimp only [k]
      exact Nat.ceil_le.mpr (by simpa only [Nat.cast_add,Nat.cast_one] using hf.le)
    have he : k i - 1 = ⌊a i * align i t⌋₊ := by omega
    change 0 < Function.leftLim (meshPath (a i) (u i)) (align i t) -
      u i ⌊a i * align i t⌋₊ at hp
    rw [hleft,show ⌈a i * align i t⌉₊ = k i from rfl,he,sub_self] at hp
    exact (lt_irrefl _ hp)
  refine ⟨hgrid,?_⟩
  apply Tendsto.prodMk_nhds
  · apply (hu.tendsto_at (show t ∈ Set.Iic t from le_rfl)).congr'
    exact hgrid.mono fun i hi => by simp only [meshPath,hi]
  · apply hd'.congr'
    filter_upwards [ha,hgrid] with i hai hi
    have htime : 0 < align i t := zero_le.trans_lt ((align i).strictMono ht)
    simp only [drop,leftLim_meshPath hai htime,meshPath,hi,k]

/-- A continuous increasing live clock preserves both the post-peel
mass and the mass relinquished at a tagged jump. -/
theorem inverseClockPath_tagged_mass_pair {ζ : ℝ≥0∞}
    {clock : ℝ≥0 → ℝ≥0} (hm : StrictMonoOn clock (beforeAbsorption ζ))
    (hc : ContinuousOn clock (beforeAbsorption ζ))
    {g : Path} (hg : IsCadlag g) (hZ : IsCadlag (inverseClockPath ζ clock g))
    {t : ℝ≥0} (ht : 0 < t) (htLive : t ∈ beforeAbsorption ζ) :
    let Z := inverseClockPath ζ clock g
    (Z (clock t),drop Z (clock t)) = (g t,drop g t) := by
  intro Z
  have hlive {s : ℝ≥0} (hs : s ≤ t) : s ∈ beforeAbsorption ζ :=
    (ENNReal.coe_le_coe.mpr hs).trans_lt htLive
  have hlt : Tendsto clock (𝓝[<] t) (𝓝[<] clock t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact (hc t htLive).tendsto.mono_left (nhdsWithin_mono _ fun _ hs => hlive hs.le)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact hm (hlive hs.le) htLive hs
  have hlim := (hZ.tendsto_nhdsLT_leftLim (clock t)).comp hlt
  have hEq : (Z ∘ clock) =ᶠ[𝓝[<] t] g := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact inverseClockPath_apply hm (hlive (mem_Iio.mp hs).le)
  let : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have H := tendsto_nhds_unique (hlim.congr' hEq) (hg.tendsto_nhdsLT_leftLim t)
  have Hv : Z (clock t) = g t := inverseClockPath_apply hm htLive
  exact Prod.ext Hv (by rw [drop,Hv,H,drop])

/-- Agreement at the calibrated label time transports the spine bit to the
peeling-time mass pair used to match the discrete tagged split. -/
theorem tagged_bit_of_inverseClockPath_scaled {ζ : ℝ≥0∞}
    {clock : ℝ≥0 → ℝ≥0} (hm : StrictMonoOn clock (beforeAbsorption ζ))
    (hc : ContinuousOn clock (beforeAbsorption ζ))
    {g f : Path} (hg : IsCadlag g) (hf : IsCadlag f) {v : ℝ≥0} (hv : 0 < v)
    (he : inverseClockPath ζ clock g = fun s => f (v*s))
    {t s : ℝ≥0} (ht : 0 < t) (htLive : t ∈ beforeAbsorption ζ) (hs : v * clock t = s)
    {bit : Bool} (hbit : f s ≠ drop f s ∧ decide (f s < drop f s) = bit) :
    g t ≠ drop g t ∧ decide (g t < drop g t) = bit := by
  let G (u : ℝ≥0) := f (v*u)
  have hG : IsCadlag G := isCadlag_comp_monotone hf (continuous_const.mul continuous_id)
    (fun p q h => mul_le_mul_of_nonneg_left h v.2)
  have H := inverseClockPath_tagged_mass_pair hm hc hg (he.symm ▸ hG) ht htLive
  change (inverseClockPath ζ clock g (clock t),drop (inverseClockPath ζ clock g) (clock t)) =
      (g t,drop g t) at H
  rw [he] at H
  have H' := K11RankedJumps.aligned_drop_dist_le hf hG (OrderIso.mulLeft₀ v hv)
    (le_rfl : clock t ≤ clock t) (ε := 0)
    (fun u _ => show dist (f (v*u)) (f (v*u)) ≤ 0 by simp)
  have hd : drop f (v * clock t) = drop G (clock t) := by
    have hIso : (OrderIso.mulLeft₀ v hv) (clock t) = v * clock t := rfl
    have H'' : |drop f (v * clock t) - drop G (clock t)| ≤ 0 := by simpa only [hIso,mul_zero] using H'
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm H'' (abs_nonneg _)))
  have hp : (f s,drop f s) = (g t,drop g t) := by
    rw [← hs,hd]
    exact H
  let B (p : ℝ × ℝ) : Prop := p.1 ≠ p.2 ∧ decide (p.1 < p.2) = bit
  change B (g t,drop g t)
  rw [← hp]
  exact hbit

end GrowthFragmentationMartingales.T68W
