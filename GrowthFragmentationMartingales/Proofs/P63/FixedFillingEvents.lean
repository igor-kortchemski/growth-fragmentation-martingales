/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P63.FiniteFillingLocality
public import GrowthFragmentationMartingales.Proofs.P63.BallTransfer

@[expose] public section

open Set Function MeasureTheory Filter PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open WithHoles UIPT
open scoped ENNReal NNReal Topology Classical

namespace GrowthFragmentationMartingales.P63

/-- A fixed explored state with prescribed finite fillings at some holes. -/
def FixedFillingEvent (A : EdgePeelingAlgorithm) (m : BMap) (n : ℕ)
    (J : Set ℕ) (D : ℕ → BMap) : Set BMap :=
  {u | (A.explore m n).Same (A.explore u n) ∧
    ∀ i c, i ∉ J → (A.explore u n).holes[i]? = some c → IsFilling c (D i).toRootedMap}

/-- Once the explored state and the finite side fillings are fixed, the
joint event is determined by one ambient ball. -/
theorem fixedFillingEvent_ball_invariant (A : EdgePeelingAlgorithm) (m : BMap) [Finite m.Dart]
    (n : ℕ) (J : Set ℕ) (D : ℕ → BMap) (hD : ∀ i, Finite (D i).Dart) :
    ∃ R, ∀ u v : BMap, u.toRootedMap.AgreeUpTo R v.toRootedMap →
      (u ∈ FixedFillingEvent A m n J D ↔ v ∈ FixedFillingEvent A m n J D) := by
  let e := A.explore m n
  let h := frontier_of_reachable (perimeter_pos m) (explore_reachable A m n)
  obtain ⟨r, hr⟩ := exists_exploredSides_near h
  have H (i : ℕ) := @finiteFilling_core_near (D i) (hD i)
  choose s hs using H
  let a := (Finset.univ : Finset (Fin e.holes.length)).sup (fun i => s i)
  let b := r + 1
  let R := b + a + 1
  have move {u v : BMap} (F : BallIso R u.toRootedMap v.toRootedMap)
      (hu : u ∈ FixedFillingEvent A m n J D) : v ∈ FixedFillingEvent A m n J D := by
    obtain ⟨⟨f, hf⟩, hw⟩ := hu
    have H := sideEmbedding_of_isIso hf
    let g := F.darts ∘ f
    have hF : SideEmbedding e g := by
      apply sideEmbedding_ballIso h H
      exact fun _ hd => near_mono (by dsimp [R, b]; omega) (hr u f H hd)
    have hg : IsIso g e (A.explore v n) :=
      (replay_image A (perimeter_pos m) hF n le_rfl).symm ▸ hF.image_iso subset_rfl le_rfl h
    refine ⟨⟨g, hg⟩, ?_⟩
    intro i c hi hc
    obtain ⟨hi', hci⟩ := List.getElem?_eq_some_iff.mp hc
    have hlt : i < e.holes.length := by simpa only [hg.holes, List.length_map] using hi'
    let z := e.holes[i]
    let cu : List u.Dart := z.map (across f)
    have hcu : (A.explore u n).holes[i]? = some cu := by
      rw [hf.holes, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some]
    obtain ⟨k, hk⟩ := hw i cu hi hcu
    have hnear (d : m.Dart) (hd : d ∈ z) : f (m.edge d) ∈ near u.toRootedMap r :=
      hr u f H (h.valid.right_side z (List.getElem_mem hlt) d hd)
    have hmap : z.map (across g) = cu.map F.darts := by
      change z.map (across g) = (z.map (across f)).map F.darts
      rw [List.map_map]
      apply List.map_congr_left
      intro d hd
      change v.edge (F.darts (f (m.edge d))) = F.darts (u.edge (f (m.edge d)))
      exact (Proposition3Infinite.edge_map F (near_mono (by dsimp [R, b]; omega) (hnear d hd))
        (near_mono (by dsimp [R, b]; omega) (edge_near_succ (hnear d hd)))).symm
    have hcv : (A.explore v n).holes[i]? = some (cu.map F.darts) := by
      rw [hg.holes, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some]
      exact congrArg some hmap
    have hcc : cu.map F.darts = c := Option.some.inj (hcv.symm.trans hc)
    have hcuNear (d : u.Dart) (hd : d ∈ cu) : d ∈ near u.toRootedMap b := by
      obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hd
      exact edge_near_succ (hnear z' hz')
    have hsi : s i ≤ a := Finset.le_sup (f := fun i : Fin e.holes.length => s i)
      (Finset.mem_univ ⟨i, hlt⟩)
    have hh := hs i u.toRootedMap b k hk hcuNear
    have hf' : IsFillingVia (cu.map F.darts) (D i).toRootedMap (F.darts ∘ k) :=
      fillingVia_of_ballIso F hk (fun _ hd => near_mono (Nat.add_le_add_left hsi b) (hh hd))
    exact ⟨_, hcc ▸ hf'⟩
  refine ⟨R, fun u v huv => ?_⟩
  obtain ⟨F⟩ := BallIso.nonempty_iff.mpr huv
  exact ⟨move F, move F.symm⟩

/-- Joint events specifying some finite side fillings pass to the local
Boltzmann limit. -/
theorem tendsto_boltzmannSized_fixedFillingEvent {q : ℕ → ℝ≥0} {ℓ : ℕ} {μ : Measure BMap}
    (hμ : IsInfiniteBoltzmann q ℓ μ) (A : EdgePeelingAlgorithm) (m : BMap) [Finite m.Dart]
    (n : ℕ) (J : Set ℕ) (D : ℕ → BMap) (hD : ∀ i, Finite (D i).Dart) :
    Tendsto (fun N => boltzmannSized q ℓ N (FixedFillingEvent A m n J D)) atTop
      (𝓝 (μ (FixedFillingEvent A m n J D))) := by
  obtain ⟨R, hR⟩ := fixedFillingEvent_ball_invariant A m n J D hD
  exact tendsto_boltzmannSized_of_ball_invariant hμ R hR

end GrowthFragmentationMartingales.P63
