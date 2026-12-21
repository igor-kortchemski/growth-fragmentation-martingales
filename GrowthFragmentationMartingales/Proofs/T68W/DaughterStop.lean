/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68W.DaughterHeight

public section

open MeasureTheory Set PlanarMapsGrowthFragmentations PlanarMapsGrowthFragmentations.PeelingD2
open GrowthFragmentationMartingales.P63 WithHoles
open scoped ENNReal NNReal Classical

namespace GrowthFragmentationMartingales.T68W

open T68

/-- Extend the branch-local stop by finite history representatives. The
global time is the birth time plus the elapsed time on the branch clock. -/
@[expose] def DaughterHistoryStop (birth slot r : ℕ) (u : BMap) (n j : ℕ) : Prop :=
  ∃ (m : BMap) (k : ℕ), Finite m.Dart ∧ n = birth+k ∧
    DaughterLayerStop birth slot r m k j ∧
    (layerAlgorithm.explore m n).Same (layerAlgorithm.explore u n)

theorem isHistoryStop_daughterHistoryStop (birth slot r : ℕ) :
    IsHistoryStop layerAlgorithm (DaughterHistoryStop birth slot r) := by
  let A := layerAlgorithm
  have V (u : BMap) (n : ℕ) := valid_of_edgeReachable (perimeter_pos u) (explore_reachable A u n)
  constructor
  · intro m u n j h
    exact ⟨fun ⟨v,k,hv,hk,hs,hvm⟩ => ⟨v,k,hv,hk,hs,same_trans (V v n) hvm h⟩,
      fun ⟨v,k,hv,hk,hs,hvu⟩ => ⟨v,k,hv,hk,hs,same_trans (V v n) hvu
        (same_symm (V m n) (V u n) h)⟩⟩
  · intro u n j n' j' h h'
    obtain ⟨v,k,hv,rfl,H,hvU⟩ := h
    obtain ⟨w,k',hw,rfl,H',hwU⟩ := h'
    let : Finite v.Dart := hv
    let : Finite w.Dart := hw
    obtain ⟨c,hc,hj,hhi,hlo⟩ := H.transfer hvU
    obtain ⟨c',hc',hj',hhi',hlo'⟩ := H'.transfer hwU
    have hnot {i i' : ℕ} {a : List u.Dart}
        (ha : daughterAt A u birth slot i = some a)
        (hh : ∀ d ∈ a, (r : WithTop ℕ) < exploredHeight (A.explore u (birth+i)) (u.edge d))
        (hl : ∀ s < i', ∃ b d, daughterAt A u birth slot s = some b ∧ d ∈ b ∧
          exploredHeight (A.explore u (birth+s)) (u.edge d) ≤ (r : WithTop ℕ)) :
        ¬ i < i' := by
      intro hi
      obtain ⟨b,d,hb,hd,hlow⟩ := hl i hi
      exact (not_lt_of_ge hlow) (hh d ((Option.some.inj (hb.symm.trans ha)) ▸ hd))
    have he := le_antisymm (le_of_not_gt (hnot hc' hhi' hlo)) (le_of_not_gt (hnot hc hhi hlo'))
    subst k'
    have hcc := Option.some.inj (hc.symm.trans hc')
    subst c'
    obtain ⟨f,hf⟩ := hvU
    let F := frontier_of_same hf (frontier_of_reachable (perimeter_pos v) (explore_reachable A v (birth+k)))
      (V u (birth+k)) (frontier_chain_of_reachable (explore_reachable A v (birth+k)))
    exact ⟨rfl,slot_unique_of_frontier F hj hj'⟩
  · intro u n j h
    obtain ⟨m,k,hm,rfl,hs,h⟩ := h
    let : Finite m.Dart := hm
    obtain ⟨_,_,hj,_,_⟩ := hs.transfer h
    exact (List.getElem?_eq_some_iff.mp hj).1

/-- The restarted law also gives a uniform bound when summing over the
branch-local stopped histories. The test can depend on the terminal
half-perimeter. -/
theorem measure_ordinary_daughterHistoryStop_cut_le
    {q : ℕ → NNReal} {c γ θ : ℝ} (hq : IsWeightClass q c γ θ)
    (ℓ birth slot r : ℕ) (B : ℕ → Set BMap) (hB : ∀ p, MeasurableSet (B p)) {ρ : ℝ≥0∞}
    (hbound : ∀ (v : BMap) (n : ℕ) (j : Fin (layerAlgorithm.explore v n).holes.length),
      Finite v.Dart → v.perimeter = 2*ℓ → DaughterHistoryStop birth slot r v n j.val →
        boltzmannLaw q ((layerAlgorithm.explore v n).holes[j].length / 2)
          (B ((layerAlgorithm.explore v n).holes[j].length / 2)) ≤ ρ) :
    boltzmannLaw q ℓ {u | ∃ n j, DaughterHistoryStop birth slot r u n j ∧
        ∀ d, (layerAlgorithm.explore u n).holes[j]? = some d →
          ∃ (H : CutGeometry (layerAlgorithm.explore u n)) (hd : d ∈ (layerAlgorithm.explore u n).holes),
            H.filling hd ∈ B (d.length / 2)} ≤
      boltzmannLaw q ℓ {u | ∃ n j, DaughterHistoryStop birth slot r u n j} * ρ :=
  measure_ordinary_stopped_cut_le hq layerAlgorithm _ (isHistoryStop_daughterHistoryStop birth slot r)
    ℓ B hB hbound

end GrowthFragmentationMartingales.T68W
