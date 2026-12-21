/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.DaughterRestart
public import GrowthFragmentationMartingales.Proofs.T68R.GlobalBirth

public section

open Filter PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped Topology Classical

namespace GrowthFragmentationMartingales.T68W

open T68 T68R

private theorem frontier_height_eq {m : BMap} (hm : HasFiniteApproximants m)
    {n : ℕ} {b : List m.Dart} (hb : b ∈ (layerAlgorithm.explore m n).holes)
    {a : m.Dart} (ha : a ∈ b) :
    exploredHeight (layerAlgorithm.explore m n) (m.edge a) = (boundarySideHeight m a : WithTop ℕ) := by
  let V := valid_of_edgeReachable (perimeter_pos m) (explore_reachable layerAlgorithm m n)
  exact exploredHeight_eq (layerAlgorithm_exploredPath_of_approximants m hm n _
    (V.right_side b hb a ha))

/-- The first live frontier of a branch above the birth peel height is
exactly one layer above it. The comparison uses the preceding observed
frontier, so it also applies to a marked branch. -/
theorem daughter_height_of_partial_stop {m : BMap} (hm : HasFiniteApproximants m)
    {t k : ℕ} {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    {c : List m.Dart} (hc : c ∈ (layerAlgorithm.explore m (t+1+k)).holes)
    (hstop : ∀ a ∈ c, (boundarySideHeight m d : WithTop ℕ) <
      exploredHeight (layerAlgorithm.explore m (t+1+k)) (m.edge a))
    (hprev : ∀ i < k, ∃ b ∈ (layerAlgorithm.explore m (t+1+i)).holes, ∃ a ∈ b,
      exploredHeight (layerAlgorithm.explore m (t+1+i)) (m.edge a) ≤
        (boundarySideHeight m d : WithTop ℕ)) :
    ∀ a ∈ c, boundarySideHeight m a = boundarySideHeight m d + 1 := by
  let r := boundarySideHeight m d
  let A := layerAlgorithm
  have lower (a : m.Dart) (ha : a ∈ c) : r < boundarySideHeight m a := by
    have H := hstop a ha
    rw [frontier_height_eq hm hc ha] at H
    exact WithTop.coe_lt_coe.mp H
  cases k with
  | zero =>
    intro a ha
    have H := (peel_daughter_height_band hm hd hc a ha).2
    have := lower a ha
    omega
  | succ k =>
    obtain ⟨b,hbm,a,ha,hl⟩ := hprev k (Nat.lt_succ_self k)
    rw [frontier_height_eq hm hbm ha] at hl
    have ha' : boundarySideHeight m a ≤ r := WithTop.coe_le_coe.mp hl
    let n := t + 1 + k
    have hn' : A.next m (A.explore m n) ≠ none :=
      layerAlgorithm_exhaustive m _ (explore_reachable A m n) (List.ne_nil_of_mem hbm)
    obtain ⟨e,he⟩ := Option.ne_none_iff_exists'.mp hn'
    have hmin := layerAlgorithm_next_min_height_of_approximants m hm n he b hbm a ha
    have hsettled : LayerSettled r (A.explore m (t + 1)) := by
      intro b hb a ha
      rw [frontier_height_eq hm hb ha]
      exact WithTop.coe_le_coe.mpr (peel_daughter_height_band hm hd hb a ha).1
    have hN := layerSettled_mono_time hm (show t + 1 ≤ n by omega) hsettled
    obtain ⟨b',hb',heb'⟩ := A.mem_hole m _ e he
    have helo := hN b' hb' e heb'
    rw [frontier_height_eq hm hb' heb'] at helo
    have heq : boundarySideHeight m e = r :=
      le_antisymm (hmin.trans ha') (WithTop.coe_le_coe.mp helo)
    have hcn : c ∈ (A.explore m (n+1)).holes := hc
    intro a ha
    have H := (peel_daughter_height_band hm he hcn a ha).2
    rw [heq] at H
    have := lower a ha
    omega

theorem daughterLayerStop_height {m : BMap} (hm : HasFiniteApproximants m)
    {t slot k j : ℕ} {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    (hs : DaughterLayerStop (t + 1) slot (boundarySideHeight m d) m k j)
    {b : List m.Dart} (hb : (layerAlgorithm.explore m (t + 1 + k)).holes[j]? = some b) :
    ∀ a ∈ b, boundarySideHeight m a = boundarySideHeight m d + 1 := by
  obtain ⟨c,_,hj,hstop,hprev⟩ := hs
  have he := Option.some.inj (hj.symm.trans hb)
  subst b
  apply daughter_height_of_partial_stop hm hd (List.mem_of_getElem? hj) hstop
  intro i hi
  obtain ⟨b,a,hb,ha,hl⟩ := hprev i hi
  exact ⟨b,daughterAt_mem layerAlgorithm m (t+1) slot i hb,a,ha,hl⟩

/-- Intrinsic heights in the cut at the first stopped layer agree
with the ambient heights after adding the daughter birth height and one. -/
theorem daughterLayerStop_cut_height_shift {m : BMap} (hm : HasFiniteApproximants m)
    {t slot k j : ℕ} {d : m.Dart}
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    (hs : DaughterLayerStop (t+1) slot (boundarySideHeight m d) m k j)
    {b : List m.Dart} (hb : (layerAlgorithm.explore m (t+1+k)).holes[j]? = some b)
    (H : CutGeometry (layerAlgorithm.explore m (t+1+k))) (a : (H.filling (List.mem_of_getElem? hb)).Dart) :
    let hc := List.mem_of_getElem? hb
    faceHeight m.toRootedMap (m.leftFace (H.incl hc a)) =
      (boundarySideHeight m d + 1) +
        faceHeight (H.filling hc).toRootedMap ((H.filling hc).leftFace a) :=
  cut_height_shift H (List.mem_of_getElem? hb) (daughterLayerStop_height hm hd hs hb) a

private theorem daughterAt_none_of_le {A : EdgePeelingAlgorithm} {m : BMap}
    {birth slot i k : ℕ} (hik : i ≤ k) (h : daughterAt A m birth slot i = none) :
    daughterAt A m birth slot k = none := by
  induction k, hik using Nat.le_induction with
  | base => exact h
  | succ k _ ih => rw [daughterAt, ih]
                   rfl

/-- Every daughter still alive when the full frontier settles has an
earliest branch-local stop by that time. -/
theorem exists_daughterLayerStop_of_settled {m : BMap} {birth slot r N : ℕ}
    (hsettled : LayerSettled (r+1) (layerAlgorithm.explore m (birth+N)))
    (hlive : daughterAt layerAlgorithm m birth slot N ≠ none) :
    ∃ k ≤ N, ∃ j, DaughterLayerStop birth slot r m k j := by
  let A := layerAlgorithm
  let P (k : ℕ) := ∃ c, daughterAt A m birth slot k = some c ∧
    ∀ a ∈ c, (r : WithTop ℕ) < exploredHeight (A.explore m (birth+k)) (m.edge a)
  have hN : P N := by
    obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hlive
    refine ⟨c,hc,fun a ha => ?_⟩
    exact (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self r)).trans_le
      (hsettled c (daughterAt_mem A m birth slot N hc) a ha)
  have hex : ∃ k, P k := ⟨N,hN⟩
  let k := Nat.find hex
  have hk : k ≤ N := Nat.find_min' hex hN
  obtain ⟨c,hc,hhi⟩ := Nat.find_spec hex
  obtain ⟨j,hj,hget⟩ := List.getElem_of_mem (daughterAt_mem A m birth slot k hc)
  refine ⟨k,hk,j,c,hc,by rw [List.getElem?_eq_getElem hj,hget],hhi,?_⟩
  intro i hi
  have hne : daughterAt A m birth slot i ≠ none := fun h =>
    hlive (daughterAt_none_of_le (hi.le.trans hk) h)
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hne
  have hl : ¬ ∀ a ∈ b, (r : WithTop ℕ) <
      exploredHeight (A.explore m (birth+i)) (m.edge a) :=
    fun hu => Nat.find_min hex hi ⟨b,hb,hu⟩
  push Not at hl
  obtain ⟨a,ha,hl⟩ := hl
  exact ⟨b,a,hb,ha,hl⟩

/-- A one-layer shift vanishes on the height scale of Theorem 6.8. -/
theorem tendsto_partialDaughter_heightOffset {θ : ℝ} (hθ : 1 < θ) :
    Tendsto (fun ℓ : ℕ => 1 / (ℓ : ℝ) ^ (θ - 1)) atTop (𝓝 0) := by
  have H : Tendsto (fun ℓ : ℕ => (ℓ : ℝ) ^ (θ - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hθ)).comp tendsto_natCast_atTop_atTop
  rw [show (fun ℓ : ℕ => 1 / (ℓ : ℝ) ^ (θ - 1)) =
      (fun ℓ : ℕ => (ℓ : ℝ) ^ (θ - 1))⁻¹ by
        funext ℓ
        exact one_div _]
  exact H.inv_tendsto_atTop

end GrowthFragmentationMartingales.T68W
