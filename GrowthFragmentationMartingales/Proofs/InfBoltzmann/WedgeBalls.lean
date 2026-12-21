/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.WedgeAlmostSure
public import GrowthFragmentationMartingales.Proofs.InfBoltzmann.NeighborhoodHitting

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles PlanarMapsGrowthFragmentations.UIPT
open scoped Classical ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.InfBoltzmann

open P63

private theorem exists_readWord_of_side {m : BMap} {e : WithHoles m.toRootedMap} (h : Frontier e)
    {d : m.Dart} (hd : d ∈ e.sides) : ∃ w, readWord e w (m.edge m.root) = some d := by
  have hpath := h.connected d hd
  clear hd
  induction hpath with
  | refl => exact ⟨[], rfl⟩
  | @tail a b _ hab ih =>
    obtain ⟨w, hw⟩ := ih
    rcases hab with rfl | ⟨rfl, hgl⟩
    · exact ⟨w ++ [false], by rw [readWord_append, hw]; rfl⟩
    · refine ⟨w ++ [true], ?_⟩
      rw [readWord_append, hw]
      simp only [Option.bind, readWord, ite_eq_right hgl.2.2]

private theorem forall_words_closed_glues_ball {ℓ : ℕ} (x : HistoryPath wedgeAlgorithm ℓ)
    (hx : ∀ w : List Bool, ∃ n,
      ClosedPriority (wedgeAlgorithm.explore (historyMap (x.val n)) n) (Encodable.encode w)) :
    ∀ r, ∃ n, ∀ d ∈ near (historyMap (x.val n)).toRootedMap r,
      IsGlued (wedgeAlgorithm.explore (historyMap (x.val n)) n) d := by
  intro r
  induction r with
  | zero =>
    obtain ⟨n, hn⟩ := hx [true]
    let m := historyMap (x.val n)
    let e := wedgeAlgorithm.explore m n
    obtain ⟨a, ha, hc⟩ := closedPriority_readWord hn
    have ha' : a = m.root := by
      change readWord e [true] (m.edge m.root) = some a at ha
      simp only [readWord, m.edge_edge] at ha
      split at ha
      · contradiction
      · exact (Option.some.inj ha).symm
    refine ⟨n, fun d hd => (internalVertexSet_iff_glued.mp hc) d ?_⟩
    rw [ha']
    exact ((reachable_origin m.toRootedMap d).dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hd)).symm
  | succ r ih =>
    obtain ⟨n, hgl⟩ := ih
    let m := historyMap (x.val n)
    let e := wedgeAlgorithm.explore m n
    have he := explore_reachable wedgeAlgorithm m n
    have hm := frontier_of_reachable (perimeter_pos m) he
    let D := near m.toRootedMap r
    have hw (d : D) : ∃ w, readWord e w (m.edge m.root) = some (m.edge d.val) :=
      exists_readWord_of_side hm (((isGlued_edge hm d.val).mpr (hgl d.val d.property)).1)
    choose words hwords using hw
    choose times htimes using fun d : D => hx (words d)
    let : Fintype D := Fintype.ofFinite D
    let N := max n (Finset.univ.sup times)
    have hN : n ≤ N := le_max_left _ _
    let u := historyMap (x.val N)
    let s := wedgeAlgorithm.explore u N
    obtain ⟨f, hf⟩ := same_historyMap_prefix x hN
    have hball := (ballIso_data_of_glued_neighborhood he r hgl hf).1
    have hu := frontier_of_reachable (perimeter_pos u) (explore_reachable wedgeAlgorithm u n)
    have hclose (d : D) : u.origin (u.edge (f d.val)) ∈ internalVertexSet s := by
      have htime : times d ≤ N :=
        (Finset.le_sup (f := times) (Finset.mem_univ d)).trans (le_max_right _ _)
      obtain ⟨b, hb, hbc⟩ := closedPriority_readWord (closedPriority_history_mono x htime (htimes d))
      have hr := readWord_map hf hm.valid (words d) hm.valid.root_side
      rw [hf.root, hwords d, Option.map_some] at hr
      have hr' := readWord_explore_mono wedgeAlgorithm hN (words d) hu.valid.root_side hr
      have hh := Option.some.inj (hr'.symm.trans hb)
      have hedge := (sideEmbedding_of_isIso hf).edge _ (hgl d.val d.property)
      rwa [← hedge, hh]
    refine ⟨N, fun d hd => ?_⟩
    obtain ⟨a, ha, hor | hor⟩ := near_predecessor hd
    · exact explore_isGlued_mono (perimeter_pos u) wedgeAlgorithm hN d
        (glued_neighborhood_of_same he (explore_reachable wedgeAlgorithm u n) hgl ⟨f, hf⟩ d
          (near_of_origin_eq ha hor))
    · obtain ⟨b, hb, rfl⟩ := hball.surjOn ha
      exact (internalVertexSet_iff_glued.mp (hclose ⟨b, hb⟩)) d hor.symm

/-- Under the limiting history law, every fixed primal neighborhood is
almost surely glued after finitely many steps. -/
theorem ae_history_glues_ball {q : ℕ → ℝ≥0} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    {ℓ : ℕ} (ν : Measure (HistoryPath wedgeAlgorithm ℓ)) [IsProbabilityMeasure ν]
    (hlim : ∀ n e, Tendsto (fun N => boltzmannSized q ℓ N e.val) atTop (𝓝 (ν {x | x.val n = e}))) :
    ∀ r, ∀ᵐ x ∂ν, ∃ n, HistoryGluesBall r (x.val n) := by
  intro r
  filter_upwards [ae_all_words_closed hq ν hlim] with x hx
  obtain ⟨n, hn⟩ := forall_words_closed_glues_ball x hx r
  exact ⟨n, Classical.choose (x.val n).property, Classical.choose_spec (x.val n).property, hn⟩

end GrowthFragmentationMartingales.InfBoltzmann
