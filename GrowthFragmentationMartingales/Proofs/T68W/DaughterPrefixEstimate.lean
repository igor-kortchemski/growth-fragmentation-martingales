/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.DaughterWindow
public import GrowthFragmentationMartingales.Proofs.T68W.DaughterBirthBound

public section

open Filter MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.T68W

open T68

/-- On a live branch, the other daughter at a split is bounded by the
drop of the branch perimeter in its own clock. -/
theorem daughter_sideBirth_le_drop {m : BMap} [Finite m.Dart] {birth slot i : ℕ}
    {b w v : List m.Dart} {d : m.Dart}
    (hb : daughterAt layerAlgorithm m birth slot i = some b)
    (hd : layerAlgorithm.next m (layerAlgorithm.explore m (birth+i)) = some d) (hdb : d ∈ b)
    (hv : daughterAt layerAlgorithm m birth slot (i+1) = some v)
    (hw : w ∈ peelHole (layerAlgorithm.explore m (birth+i)).faces d (after d b)) (hne : w ≠ v) :
    w.length / 2 + daughterPerim m birth slot (daughterPeels m birth slot i + 1) ≤
      daughterPerim m birth slot (daughterPeels m birth slot i) := by
  let e := layerAlgorithm.explore m (birth+i)
  let F := frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m (birth+i))
  have hs : EdgePeelingAlgorithm.pickLargest (peelHole e.faces d (after d b)) = some v := by
    simpa only [daughterAt,hb,Option.bind_some,hd,ite_eq_left hdb] using hv
  have hvm := List.mem_of_find?_eq_some hs
  have hB := daughterAt_mem _ _ _ _ _ hb
  have hf : m.leftFace d ∈ e.faces := by
    by_contra hn
    unfold peelHole at hvm hw
    rw [ite_eq_right hn,List.mem_singleton] at hvm hw
    exact hne (hw.trans hvm.symm)
  have hop : m.edge d ∈ after d b := by
    have H : m.edge d ∈ d :: after d b := by
      rw [cons_after hdb,List.mem_rotate]
      exact F.opposite_mem hB hdb hf
    exact (List.mem_cons.mp H).resolve_left (m.edge_ne _)
  have ha := congrArg List.length (cons_after hdb)
  have hh := congrArg List.length (split_arc_at hop)
  change (after d b).length = (gluingFront d b ++ m.edge d :: gluingBack d b).length at hh
  simp only [List.length_cons,List.length_rotate] at ha
  simp only [List.length_append,List.length_cons] at hh
  have hm := finite_hasFiniteApproximants m
  rw [daughterPerim_eq_at_count hm, daughterPerim_succ_of_ownHit hm
    (p := daughterHalfPerim m birth slot i) (n := i) ⟨rfl,⟨b,d,hb,hd,hdb⟩,rfl⟩]
  simp only [daughterHalfPerim,hb,hv,Option.map_some,Option.getD_some]
  rw [peelHole_eq_gluingDaughters hf] at hw hvm
  have hw := (List.mem_filter.mp hw).1
  have hvm := (List.mem_filter.mp hvm).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw hvm
  rcases hw with rfl | rfl <;> rcases hvm with rfl | rfl
  · exact (hne rfl).elim
  · omega
  · omega
  · exact (hne rfl).elim

private theorem daughterPeels_mono (m : BMap) (birth slot : ℕ) :
    Monotone (daughterPeels m birth slot) :=
  monotone_nat_of_le_succ (fun i => by rw [daughterPeels]; exact Nat.le_add_right _ _)

/-- Every branch state in the skipped prefix is among the first twice
the birth half-perimeter many own-peel values. -/
theorem daughter_prefix_ownPeels_le {m : BMap} [Finite m.Dart] {t slot k j i : ℕ}
    {d : m.Dart} (hd : layerAlgorithm.next m (layerAlgorithm.explore m t) = some d)
    (hs : DaughterLayerStop (t+1) slot (boundarySideHeight m d) m k j) (hi : i ≤ k) :
    daughterPeels m (t+1) slot i ≤ 2 * daughterHalfPerim m (t+1) slot 0 := by
  have hn : daughterAt layerAlgorithm m (t+1) slot 0 ≠ none := by
    by_contra hb
    have hz (s : ℕ) : daughterAt layerAlgorithm m (t+1) slot s = none := by
      induction s with
      | zero => exact hb
      | succ s ih => rw [daughterAt,ih]; rfl
    obtain ⟨b,hb',_,_,_⟩ := hs
    rw [hz] at hb'
    contradiction
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hn
  have F := frontier_of_reachable (perimeter_pos m) (explore_reachable layerAlgorithm m (t+1+0))
  have H := cutRootedMap_even_perimeter F (daughterAt_mem _ _ _ _ _ hb)
  rw [cutRootedMap_perimeter] at H
  obtain ⟨a,ha⟩ := H
  have h := (daughterPeels_mono m _ _ hi).trans
    ((daughterPeels_le_initialLowSides (finite_hasFiniteApproximants m) hd hs hb).trans
      List.countP_le_length)
  rw [daughterHalfPerim,hb,Option.map_some,Option.getD_some]
  omega

/-- On each bounded range of normalized birth perimeters, the conditional
error in absolute perimeter and in downward jumps is uniformly small.
The own-peel budget and the side-birth bound apply this to the skipped layer. -/
theorem eventually_ordinary_daughter_absolute_window
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {ε M δ : ℝ} (hε : 0 < ε) (hM : 0 < M) (hδ : 0 < δ)
    {ρ : ℝ≥0∞} (hρ : 0 < ρ) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ {m : BMap} [Finite m.Dart] {birth slot : ℕ}
      (_hmass : boltzmannLaw q ℓ {u | (layerAlgorithm.explore m birth).Same
        (layerAlgorithm.explore u birth)} ≠ 0),
      let p := daughterHalfPerim m birth slot 0
      ε * ℓ ≤ p → (p : ℝ) ≤ M * ℓ →
      daughterConditionalLaw q ℓ m birth {u |
        (∃ i ≤ 2*p, δ * ℓ ≤ |(daughterPerim u birth slot i : ℝ) - p|) ∨
        (∃ i < 2*p, δ * ℓ ≤
          (daughterPerim u birth slot i : ℝ) - daughterPerim u birth slot (i+1))} < ρ := by
  let e := δ / (2*M)
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨K,hK⟩ := eventually_ordinary_daughter_relative_window hq hθ he hρ
  have H := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hε).eventually_ge_atTop (K : ℝ)
  filter_upwards [H,eventually_gt_atTop (0 : ℕ)] with ℓ hℓK hℓ m _ birth slot hm p hlo hhi
  have hKp : K ≤ p := by exact_mod_cast hℓK.trans hlo
  have hp : 0 < p := by
    have hh : 0 < (p : ℝ) := (mul_pos hε (by exact_mod_cast hℓ)).trans_le hlo
    exact_mod_cast hh
  refine (measure_mono ?_).trans_lt (hK hℓ hm hKp hp)
  intro u hu
  by_contra hn
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hbound (i : ℕ) (hi : i ≤ 2*p) :
      |(daughterPerim u birth slot i : ℝ) - p| < δ*ℓ/2 := by
    have h := not_le.mp (fun h => hn ⟨i,hi,h⟩)
    have h' : |(daughterPerim u birth slot i : ℝ) - p| < e * p := by
      rwa [← div_self hp'.ne', ← sub_div, abs_div, abs_of_pos hp', div_lt_iff₀ hp'] at h
    have hb : e * (p : ℝ) ≤ δ*ℓ/2 := calc
      _ ≤ e * (M*ℓ) := mul_le_mul_of_nonneg_left hhi he.le
      _ = _ := by dsimp [e]; field_simp
    exact h'.trans_le hb
  rcases hu with ⟨i,hi,h⟩ | ⟨i,hi,h⟩
  · have H := hbound i hi
    have hδℓ : 0 ≤ δ * (ℓ : ℝ) := by positivity
    linarith
  · obtain ⟨h₁,h₂⟩ := abs_lt.mp (hbound i hi.le)
    obtain ⟨h₃,h₄⟩ := abs_lt.mp (hbound (i+1) hi)
    linarith

/-- The skipped partial layer contains either a large perimeter change
relative to birth or a large side birth. -/
@[expose] def DaughterSkippedBad (u : BMap) (t slot : ℕ) (threshold : ℝ) : Prop :=
  ∃ (d : u.Dart) (k j : ℕ),
    layerAlgorithm.next u (layerAlgorithm.explore u t) = some d ∧
    DaughterLayerStop (t+1) slot (boundarySideHeight u d) u k j ∧
    ((∃ i ≤ k, threshold ≤
      |(daughterHalfPerim u (t+1) slot i : ℝ) - daughterHalfPerim u (t+1) slot 0|) ∨
    ∃ i < k, ∃ (b v w : List u.Dart) (a : u.Dart),
      daughterAt layerAlgorithm u (t+1) slot i = some b ∧
      layerAlgorithm.next u (layerAlgorithm.explore u (t+1+i)) = some a ∧ a ∈ b ∧
      daughterAt layerAlgorithm u (t+1) slot (i+1) = some v ∧
      w ∈ peelHole (layerAlgorithm.explore u (t+1+i)).faces a (after a b) ∧ w ≠ v ∧
      threshold ≤ (w.length / 2 : ℕ))

/-- Compare the skipped branch directly with its fixed-length own-peel
perimeter window, including any discarded daughters born during the skip. -/
theorem measure_ordinary_skippedDaughter_le_window
    (q : ℕ → NNReal) (ℓ : ℕ) {m : BMap} [Finite m.Dart] (t slot : ℕ) (s : ℝ) :
    let p := daughterHalfPerim m (t+1) slot 0
    daughterConditionalLaw q ℓ m (t+1) {u | DaughterSkippedBad u t slot s} ≤
      daughterConditionalLaw q ℓ m (t+1) {u |
        (∃ i ≤ 2*p, s ≤ |(daughterPerim u (t+1) slot i : ℝ) - p|) ∨
        (∃ i < 2*p, s ≤ (daughterPerim u (t+1) slot i : ℝ) -
          daughterPerim u (t+1) slot (i+1))} := by
  let p := daughterHalfPerim m (t+1) slot 0
  apply measure_mono_ae
  let A := layerAlgorithm
  let E := {u | (A.explore m (t+1)).Same (A.explore u (t+1))}
  let μ := boltzmannLaw q ℓ
  change _ ≤ᵐ[(μ E)⁻¹ • μ.restrict E] _
  have hE : MeasurableSet E := by
    obtain ⟨r, hr⟩ := exploreEvent_ball_invariant A m (t+1)
    exact measurableSet_of_ball_invariant r hr
  filter_upwards [Measure.ae_smul_measure (ae_restrict_mem (μ := μ) hE) (μ E)⁻¹,
    Measure.ae_smul_measure (ae_mono Measure.restrict_le_self
      (P64.ae_finiteDart_boltzmannLaw q ℓ) :
      ∀ᵐ u ∂μ.restrict E, Finite u.Dart) (μ E)⁻¹] with u hu hf hbad
  let : Finite u.Dart := hf
  obtain ⟨f,hf⟩ := hu
  have hp : daughterHalfPerim u (t+1) slot 0 = p := by
    have H := daughterAt_map (birth := t+1) (slot := slot) (k := 0)
      (show t+1+0 ≤ t+1 by omega) hf
    change daughterAt layerAlgorithm u (t+1) slot 0 =
      Option.map (List.map (across f)) (daughterAt layerAlgorithm m (t+1) slot 0) at H
    simp only [p,daughterHalfPerim,H,Option.map_map,Function.comp_def,List.length_map]
  obtain ⟨d,k,j,hd,hs,h⟩ := hbad
  rcases h with ⟨i,hi,ha⟩ | ⟨i,hi,b,v,w,a,hb,ha,hab,hv,hw,hn,hsz⟩
  · left
    refine ⟨daughterPeels u (t+1) slot i,?_,?_⟩
    · simpa only [hp] using daughter_prefix_ownPeels_le hd hs hi
    · change s ≤ |(daughterPerim u (t+1) slot (daughterPeels u (t+1) slot i) : ℝ) - p|
      rwa [daughterPerim_eq_at_count (finite_hasFiniteApproximants u),← hp]
  · right
    have hh : daughterPeels u (t+1) slot (i+1) =
        daughterPeels u (t+1) slot i + 1 := by
      rw [daughterPeels,ite_eq_left ⟨b,a,hb,ha,hab⟩]
    have hcap := daughter_prefix_ownPeels_le hd hs (Nat.succ_le_of_lt hi)
    rw [hh,hp] at hcap
    refine ⟨daughterPeels u (t+1) slot i,by omega,?_⟩
    have hle := daughter_sideBirth_le_drop hb ha hab hv hw hn
    have hle' : ((w.length / 2 : ℕ) : ℝ) +
        daughterPerim u (t+1) slot (daughterPeels u (t+1) slot i + 1) ≤
          daughterPerim u (t+1) slot (daughterPeels u (t+1) slot i) := by exact_mod_cast hle
    linarith

/-- Uniform conditional control for the actual skipped layer and its
side births when the normalized birth perimeters stay in a compact
positive interval. -/
theorem eventually_ordinary_skippedDaughter_error
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {ε M δ : ℝ} (hε : 0 < ε) (hM : 0 < M) (hδ : 0 < δ)
    {ρ : ℝ≥0∞} (hρ : 0 < ρ) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ {m : BMap} [Finite m.Dart] {t slot : ℕ}
      (_hmass : boltzmannLaw q ℓ {u | (layerAlgorithm.explore m (t+1)).Same
        (layerAlgorithm.explore u (t+1))} ≠ 0),
      let p := daughterHalfPerim m (t+1) slot 0
      ε * ℓ ≤ p → (p : ℝ) ≤ M * ℓ →
      daughterConditionalLaw q ℓ m (t+1) {u | DaughterSkippedBad u t slot (δ * ℓ)} < ρ := by
  filter_upwards [eventually_ordinary_daughter_absolute_window hq hθ hε hM hδ hρ] with ℓ hℓ
  intro m _ t slot hmass p hlo hhi
  exact (measure_ordinary_skippedDaughter_le_window q ℓ t slot (δ*ℓ)).trans_lt (hℓ hmass hlo hhi)

/-- The relative skipped-layer error is uniform over all birth histories
whose half-perimeters exceed the same deterministic bound. -/
theorem eventually_ordinary_skippedDaughter_relative_error
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ) (hθ : 1 < θ)
    {δ : ℝ} (hδ : 0 < δ) {ρ : ℝ≥0∞} (hρ : 0 < ρ) :
    ∃ K : ℕ, ∀ {m : BMap} [Finite m.Dart] {ℓ t slot : ℕ} (_hℓ : 0 < ℓ)
      (_hmass : boltzmannLaw q ℓ {u | (layerAlgorithm.explore m (t+1)).Same
        (layerAlgorithm.explore u (t+1))} ≠ 0),
      let p := daughterHalfPerim m (t+1) slot 0
      K ≤ p → 0 < p →
      daughterConditionalLaw q ℓ m (t+1)
        {u | DaughterSkippedBad u t slot (δ * p)} < ρ := by
  obtain ⟨K,hK⟩ := eventually_ordinary_daughter_relative_window hq hθ
    (show 0 < δ/2 by positivity) hρ
  refine ⟨K,?_⟩
  intro m _ ℓ t slot hℓ hm p hKp hp
  refine (measure_ordinary_skippedDaughter_le_window q ℓ t slot (δ*p)).trans_lt ?_
  refine (measure_mono ?_).trans_lt (hK hℓ hm hKp hp)
  intro u hu
  by_contra hn
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hbound (i : ℕ) (hi : i ≤ 2*p) :
      |(daughterPerim u (t+1) slot i : ℝ) - p| < (δ/2)*p := by
    have H := not_le.mp (fun h => hn ⟨i,hi,h⟩)
    rwa [← div_self hp'.ne', ← sub_div, abs_div, abs_of_pos hp', div_lt_iff₀ hp'] at H
  rcases hu with ⟨i,hi,h⟩ | ⟨i,hi,h⟩
  · have H := hbound i hi
    have hδp : 0 ≤ δ * (p : ℝ) := by positivity
    linarith
  · obtain ⟨h₁,h₂⟩ := abs_lt.mp (hbound i hi.le)
    obtain ⟨h₃,h₄⟩ := abs_lt.mp (hbound (i+1) hi)
    linarith

end GrowthFragmentationMartingales.T68W
