/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.MarkedDaughterStop
public import GrowthFragmentationMartingales.Proofs.P66.MarkedSlots
public import GrowthFragmentationMartingales.Proofs.P66.MarkedContinuation

public section

open MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68

/-- In a common history, the number of own peels since the tagged
daughter's birth is determined by the terminal mark. -/
theorem tagged_daughter_prefix_peels_eq {A : EdgePeelingAlgorithm} {m u : BMap}
    {g : m.Dart → u.Dart} {n birth : ℕ} (H : P66.PeelHistoryMap A g n)
    {M : List m.Dart → Prop} {U : List u.Dart → Prop}
    (T : P66.FrontierMark A m M n) (V : P66.FrontierMark A u U n)
    (ht : (T.hole n).map g = V.hole n) (hb : birth ≤ n) :
    T.peels n - T.peels birth = V.peels n - V.peels birth := by
  rw [T.peels_eq_of_terminal H V ht le_rfl,T.peels_eq_of_terminal H V ht hb]

/-- At a hit of the tagged branch, actual marked slots before and after
the peel determine the oriented letter on a finite history representative. -/
theorem tagged_daughter_transition_letter {A : EdgePeelingAlgorithm} {m u : BMap}
    [Finite m.Dart] {n : ℕ} {f : m.Dart → u.Dart}
    (hf : IsIso f (A.explore m (n+1)) (A.explore u (n+1)))
    {mark : List u.Dart → Prop} (T : P66.FrontierMark A u mark (n+1))
    (i : Fin (A.explore m n).holes.length) (j : Fin (A.explore m (n+1)).holes.length)
    (hi : (A.explore u n).holes[i.val]? = some (T.hole n))
    (hj : (A.explore u (n+1)).holes[j.val]? = some (T.hole (n+1)))
    {d : u.Dart} (hd : A.next u (A.explore u n) = some d) (hdi : d ∈ T.hole n) :
    ∃ s, RealizedLetter (m := m) A n ((A.explore m n).holes[i].length / 2)
      ((A.explore m (n+1)).holes[j].length / 2) s := by
  let g := across f
  let P := P66.peelHistoryMap_of_historyIso A hf
  let b := (A.explore m n).holes[i]
  let c := (A.explore m (n+1)).holes[j]
  have hbm : b ∈ (A.explore m n).holes := List.getElem_mem i.isLt
  have hcm : c ∈ (A.explore m (n+1)).holes := List.getElem_mem j.isLt
  have hb : b.map g = T.hole n := by
    have H := hi
    rw [P.holes n (Nat.le_succ n),List.getElem?_map,List.getElem?_eq_getElem i.isLt,
      Option.map_some] at H
    exact Option.some.inj H
  have hc : c.map g = T.hole (n+1) := by
    have H := hj
    rw [P.holes (n+1) le_rfl,List.getElem?_map,List.getElem?_eq_getElem j.isLt,
      Option.map_some] at H
    exact Option.some.inj H
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (show A.next m (A.explore m n) ≠ none from by
    intro hn
    rw [P.next n (Nat.le_succ n),hn] at hd
    contradiction)
  have he : g a = d := by
    rw [P.next n (Nat.le_succ n),ha, Option.map_some] at hd
    exact Option.some.inj hd
  have had : g a ∈ b.map g := by rwa [he,hb]
  have hab : a ∈ b := (P.mem_map_iff (Nat.le_succ n) ha hbm).mp had
  have hchild := T.child_after_hit le_rfl hdi hd
  rw [← hb,← hc,← he,P66.peelHole_map_of_history_iso A le_rfl hf hbm hab ha] at hchild
  obtain ⟨b',hb',heb'⟩ := List.mem_map.mp hchild
  have hb'm : b' ∈ (A.explore m (n+1)).holes := by
    rw [EdgePeelingAlgorithm.explore,ha]
    exact List.mem_flatMap.mpr ⟨b,hbm,by rwa [ite_eq_left hab]⟩
  have hbc : b' = c := by
    let F := P.sourceFrontier (n+1) le_rfl
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil b' (F.valid.nonempty _ hb'm)
    have hmap : g x ∈ c.map g := heb' ▸ List.mem_map_of_mem hx
    obtain ⟨y,hy,hey⟩ := List.mem_map.mp hmap
    have H := P.inj (n+1) le_rfl
      (List.mem_flatten.mpr ⟨c,hcm,hy⟩) (List.mem_flatten.mpr ⟨b',hb'm,hx⟩) hey
    exact P66.frontier_hole_eq_of_common_dart F hb'm hcm hx (H ▸ hy)
  subst b'
  have even (t : ℕ) {b : List m.Dart} (hb : b ∈ (A.explore m t).holes) : Even b.length := by
    have H := cutRootedMap_even_perimeter
      (frontier_of_reachable (perimeter_pos m) (explore_reachable A m t)) hb
    rwa [cutRootedMap_perimeter] at H
  obtain ⟨s,hs,_⟩ := P66.realizedLetter_of_daughter (P.sourceFrontier n (Nat.le_succ n))
    (fun b hb => even _ hb) ha hbm hab hb' (even _ hbm)
  exact ⟨s,hs⟩

/-- The two marked continuation ratios at a hit of the actual daughter,
with a common geometric letter on the finite representative. -/
theorem tagged_daughter_hit_ratios {q : ℕ → NNReal} {c γ θ : ℝ}
    (hq : IsWeightClass q c γ θ) {A : EdgePeelingAlgorithm} {m u : BMap}
    [Finite m.Dart] {n ℓ : ℕ} (hℓ : m.perimeter = 2*ℓ) {f : m.Dart → u.Dart}
    (hf : IsIso f (A.explore m (n+1)) (A.explore u (n+1)))
    {mark : List u.Dart → Prop} (T : P66.FrontierMark A u mark (n+1))
    (i : Fin (A.explore m n).holes.length) (j : Fin (A.explore m (n+1)).holes.length)
    (hi : (A.explore u n).holes[i.val]? = some (T.hole n))
    (hj : (A.explore u (n+1)).holes[j.val]? = some (T.hole (n+1)))
    {d : u.Dart} (hd : A.next u (A.explore u n) = some d) (hdi : d ∈ T.hole n) :
    let p := (A.explore m n).holes[i].length / 2
    let k := (A.explore m (n+1)).holes[j].length / 2
    ∃ s, RealizedLetter (m := m) A n p k s ∧
      (∀ {μ : Measure BMap}, IsInfiniteBoltzmann q ℓ μ →
        μ (infiniteMarkedCylinder A (n+1) j) =
          μ (infiniteMarkedCylinder A n i) * ENNReal.ofReal (s.rate q γ * (hUp k / hUp p))) ∧
      pointedBoltzmannLaw q ℓ (pointedVisibleCylinder A (n+1) j) =
        pointedBoltzmannLaw q ℓ (pointedVisibleCylinder A n i) *
          ENNReal.ofReal (s.rate q γ * (hDown k / hDown p)) := by
  obtain ⟨s,hs⟩ := tagged_daughter_transition_letter hf T i j hi hj hd hdi
  exact ⟨s,hs,fun hμ => P66.infiniteMarkedCylinder_oriented_ratio hq hℓ hs i j rfl rfl hμ,
    P66.pointedVisibleCylinder_oriented_ratio hq hℓ hs i j rfl rfl⟩

end GrowthFragmentationMartingales.T68W
